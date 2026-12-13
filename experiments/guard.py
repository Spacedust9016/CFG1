"""Search for two-sided guarded certificates. See Guard.lean for the checker.

Stacks are tuples. Input symbols and terminals are indexed separately.
Within a proof, nodes 0..m-1 are variables and m..m+k-1 are literal tags.
"""
from dataclasses import dataclass
from branch import Basis, parity, key, shift, stacks, validate, first_difference, lean_list


@dataclass
class Proof:
    rows: list
    facts: list
    calls: list
    dimensions: list


def instance(G, alphabet, symbols, s, t):
    validate(G, alphabet, symbols, s, t)
    ids = {x: i for i, x in enumerate(symbols)}
    m = len(ids)
    idx = lambda st: tuple(ids[x] for x in st)
    rows = [parity([(ids[x],)] + [
        (m + j,) + idx(st)
        for j, a in enumerate(alphabet) for st in G.get((x, a), ())
    ]) for x in symbols]
    # The remaining literal equations are formal zeros.
    return rows, parity([idx(s), idx(t)]), range(m + len(alphabet))


def insert(basis, rows, nodes, radius, call=False, tagged=False):
    for word in stacks(nodes, radius):
        if call and not word:
            continue
        for split in range(len(word) + 1):
            l, r = word[:split], word[split:]
            for i, p in enumerate(rows):
                if p:
                    label = frozenset([(call, l, i, r)]) if tagged else frozenset()
                    basis.add(shift(p, l, r), label)


def check_proof(equations, goal, proof):
    if not proof.rows or proof.rows[0] != goal:
        raise ValueError("Missing query")
    if not (len(proof.rows) == len(proof.facts) == len(proof.calls)):
        raise ValueError("Missing plan")
    for p, facts, calls in zip(proof.rows, proof.facts, proof.calls):
        q = frozenset()
        for l, i, r in facts:
            if not 0 <= i < len(equations):
                raise ValueError("Bad equation")
            q ^= shift(equations[i], l, r)
        for l, i, r in calls:
            if not (l or r) or not 0 <= i < len(proof.rows):
                raise ValueError("Unguarded or invalid call")
            q ^= shift(proof.rows[i], l, r)
        if p != q:
            raise ValueError("Incorrect expansion")


def solve(G, alphabet, symbols, s, t, degree=2, fact_radius=2, call_radius=1,
          include_literals=True):
    """Try the one-row proof first, then compute the greatest subspace
    at the chosen bounds. Failure is inconclusive. Increasing all bounds
    with literals enabled eventually covers every finite guarded proof.
    """
    if min(degree, fact_radius, call_radius) < 0:
        raise ValueError("Bounds must be nonnegative")
    equations, goal, nodes = instance(G, alphabet, symbols, s, t)
    facts = Basis()
    insert(facts, equations, nodes, fact_radius, tagged=True)

    def extract(rows, dims):
        b = Basis()
        b.pivots = facts.pivots.copy()
        insert(b, rows, nodes, call_radius, True, True)
        order, rename = [0], {0: 0}
        fact_lists, call_lists = [], []
        for i in order:
            rest, labels = b.reduce(rows[i])
            if rest:
                return None
            f, c = [], []
            for is_call, l, j, r in sorted(labels):
                if is_call:
                    if j not in rename:
                        rename[j] = len(order)
                        order.append(j)
                    c.append((l, rename[j], r))
                else:
                    f.append((l, j, r))
            fact_lists.append(f)
            call_lists.append(c)
        proof = Proof([rows[i] for i in order], fact_lists, call_lists, dims)
        check_proof(equations, goal, proof)
        return proof

    direct = extract([goal], [])
    if direct is not None:
        return direct
    candidates = nodes if include_literals else range(len(symbols))
    rows = [frozenset([w]) for w in stacks(candidates, degree) if w]
    dims = [len(rows)]
    while True:
        b = Basis()
        # Discard fact labels when finding dependencies among row images.
        b.pivots = {lead: (row, frozenset()) for lead, (row, _) in facts.pivots.items()}
        insert(b, rows, nodes, call_radius, True)
        new = []
        for p in rows:
            rest, witness = b.add(p, p)
            if not rest:
                new.append(witness)
        dims.append(len(new))
        if len(rows) == len(new):
            break
        rows = new
    gen = Basis()
    for p in rows:
        gen.add(p)
    if gen.reduce(goal)[0]:
        return None
    independent = Basis()
    keep = [goal]
    independent.add(goal)
    for p in rows:
        if independent.add(p)[0]:
            keep.append(p)
    return extract(keep, dims)


def attempt(G, alphabet, symbols, s, t, depth=8, **bounds):
    proof = solve(G, alphabet, symbols, s, t, **bounds)
    if proof is not None:
        return "equal", proof
    w = first_difference(G, alphabet, s, t, depth)
    return ("different", w) if w is not None else ("unknown", None)


def to_lean(G, alphabet, symbols, s, t, proof, namespace):
    """Emit a parity proof and a language theorem with explicit promises."""
    eqs, goal, _ = instance(G, alphabet, symbols, s, t)
    check_proof(eqs, goal, proof)
    ids = {x: i for i, x in enumerate(symbols)}
    m = len(symbols)
    st = lambda xs: lean_list(ids[x] for x in xs)
    def typed(xs):
        return lean_list(f".inl {i}" if i < m else f".inr {i-m}" for i in xs)
    def uses(items):
        return lean_list(f"⟨{typed(l)}, {i}, {typed(r)}⟩" for l, i, r in items)
    lines = ["import Guard", "open Branch Branch.Adic", f"namespace {namespace}",
             f"abbrev N := Fin {m}", f"abbrev A := Fin {len(alphabet)}",
             "def ns : List N := " + lean_list(range(m)),
             "def abc : List A := " + lean_list(range(len(alphabet))),
             "def G : Grammar N A := fun i a => match i.val, a.val with"]
    for i, x in enumerate(symbols):
        for j, a in enumerate(alphabet):
            pushes = G.get((x, a), ())
            if pushes:
                lines.append(f"  | {i}, {j} => " + lean_list(st(v) for v in pushes))
    lines += ["  | _, _ => []", "def s : List N := " + st(s), "def t : List N := " + st(t),
              "def plans : List (Plan (N ⊕ A)) := ["]
    chunks = []
    for i, (p, f, c) in enumerate(zip(proof.rows, proof.facts, proof.calls)):
        row = "[embed s,embed t]" if i == 0 else lean_list(typed(x) for x in sorted(p, key=key))
        chunks.append(f"  ⟨{row},\n   {uses(f)},\n   {uses(c)}⟩")
    lines += [",\n".join(chunks) + "]", "set_option maxRecDepth 10000",
              "set_option maxHeartbeats 4000000",
              "theorem verified : checkGuard (equations G abc ns) [embed s,embed t] plans = true := by decide",
              "theorem parity : ∀ w, run G s w = run G t w := by",
              "  obtain ⟨g,mem⟩ := checked_guard _ _ _ verified",
              "  have h := (kernel_closure _ _ (literal G) abc (by decide) (by decide)",
              "    (names ns abc) (cover ns abc (by decide) (by decide)) [embed s,embed t]).mpr (g.deep _ mem)",
              "  intro w",
              "  have z := h w",
              "  simp only [sem,sum,run_parity,preserves,Bool.xor_false] at z",
              "  rw [run_parity,run_parity]",
              "  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ z",
              "theorem languages (a : Unique G s) (b : Unique G t) :",
              "    ∀ w, Language G s w ↔ Language G t w :=",
              "  guarded_equivalence G abc (by decide) (by decide) ns (by decide) s t a b plans verified",
              "#print axioms parity", "#print axioms languages", f"end {namespace}"]
    return "\n".join(lines) + "\n"
