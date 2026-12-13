"""Finite parity identities for GNF grammars with unrestricted branching.

Grammar mapping: (nonterminal, letter) -> list of stacks (tuples).
Each transition consumes one letter. No oracle for the right subtree.
"""
from collections import deque
from itertools import product
from dataclasses import dataclass


def parity(terms):
    result = set()
    for t in terms:
        if t in result:
            result.remove(t)
        else:
            result.add(t)
    return frozenset(result)


def key(t):
    return len(t), t


def stacks(symbols, degree):
    for k in range(degree + 1):
        yield from product(symbols, repeat=k)


def shift(p, left, right):
    return frozenset(left + s + right for s in p)


def delta(G, p, a):
    return parity(t + s[1:] for s in p if s for t in G.get((s[0], a), ()))


class Basis:
    """Rows with distinct leading terms. Tags record xor combinations."""
    def __init__(self):
        self.pivots = {}

    def reduce(self, row, tag=frozenset()):
        while row:
            lead = max(row, key=key)
            hit = self.pivots.get(lead)
            if hit is None:
                break
            row ^= hit[0]
            tag ^= hit[1]
        return row, tag

    def add(self, row, tag=frozenset()):
        v, t = self.reduce(row, tag)
        if v:
            self.pivots[max(v, key=key)] = v, t
        return v,t


def contexts(rows, symbols, radius, tags=False):
    b = Basis()
    for letters in stacks(symbols, radius):
        for i in range(len(letters)+1):
            left, right = letters[:i], letters[i:]
            for j, p in enumerate(rows):
                tag = frozenset([(left, j, right)]) if tags else frozenset()
                b.add(shift(p, left, right), tag)
    return b


def fixed_point(G, alphabet, symbols, degree, radius):
    """Greatest epsilon-zero subspace U within the degree bound satisfying
    D_a(U) contained in the span of contexts of U of total length <= radius.
    Reduce modulo the same *old* space throughout one iteration.
    """
    rows = [frozenset([s]) for s in stacks(symbols, degree) if s]
    ranks = [len(rows)]
    while True:
        old = contexts(rows, symbols, radius)
        new = rows
        for a in alphabet:
            # Compute preimage of the old context space: seed the elimination
            # with that whole space, then extract dependencies among images.
            quotient = Basis()
            quotient.pivots = old.pivots.copy()
            kernel = []
            for p in new:
                remainder, witness = quotient.add(delta(G, p, a), p)
                if not remainder:
                    kernel.append(witness)
            new = kernel
        ranks.append(len(new))
        if len(new) == len(rows):
            return new, ranks
        rows = new


@dataclass
class Cert:
    rows: list
    plans: list
    ranks: list


def certificate(G, alphabet, symbols, s, t, degree, radius):
    rows, ranks = fixed_point(G, alphabet, symbols, degree, radius)
    start = parity([s,t])
    basis = Basis()
    for p in rows:
        basis.add(p)
    if basis.reduce(start)[0]:
        return None
    # Keep the query itself as the first row. Rebuild without linear redundancy.
    gen = Basis()
    keep = [start]
    gen.add(start)
    for p in rows:
        if gen.add(p)[0]:
            keep.append(p)
    b = contexts(keep, symbols, radius, tags=True)
    # Only retain identities that the actual proof uses.
    used = [0]
    names = {0:0}
    plans = []
    for i in used:
        line = {}
        for a in alphabet:
            rem, tags = b.reduce(delta(G, keep[i], a))
            assert not rem
            use = []
            for l, j, r in sorted(tags):
                if j not in names:
                    names[j] = len(used)
                    used.append(j)
                use.append((l, names[j], r))
            line[a] = use
        plans.append(line)
    c = Cert([keep[i] for i in used], plans, ranks)
    verify(G, alphabet, s, t, c)
    return c


def verify(G, alphabet, s, t, c):
    assert c.rows[0] == parity([s,t])
    for i,p in enumerate(c.rows):
        assert () not in p
        for a in alphabet:
            rhs = frozenset()
            for l,j,r in c.plans[i][a]:
                rhs ^= shift(c.rows[j], l, r)
            assert rhs == delta(G, p, a)


def first_difference(G, alphabet, s, t, max_depth):
    """Shortest parity difference up to the requested length, if one exists."""
    queue = deque([((),parity([s,t]))])
    seen = set()
    while queue:
        w,p = queue.popleft()
        if () in p:
            return w
        if len(w) >= max_depth or not p or p in seen:
            continue
        seen.add(p)
        for a in alphabet:
            queue.append((w+(a,),delta(G, p, a)))
    return None


def attempt(G, alphabet, symbols, s, t, degree, radius, depth):
    """Language verdicts require the two unambiguity promises."""
    validate(G, alphabet, symbols, s, t)
    c = certificate(G, alphabet, symbols, s, t, degree, radius)
    if c is not None:
        return "equal", c
    w = first_difference(G, alphabet, s, t, depth)
    return ("different", w) if w is not None else ("unknown", None)


def validate(G, alphabet, symbols, s, t):
    if len(set(symbols)) != len(symbols) or len(set(alphabet)) != len(alphabet):
        raise ValueError("Duplicate symbols")
    if not set(s+t) <= set(symbols):
        raise ValueError("Unknown start symbol")
    for (x, a), opts in G.items():
        if x not in symbols or a not in alphabet:
            raise ValueError("Missing grammar symbol or terminal")
        if any(not set(y) <= set(symbols) for y in opts):
            raise ValueError("Unknown symbol on the right")


def lean_list(xs):
    return "[" + ", ".join(map(str,xs)) + "]"


def to_lean(G, alphabet, symbols, s, t, c, namespace, prediction=False):
    """Serialize an independently checkable certificate using numeric symbols."""
    validate(G, alphabet, symbols, s, t)
    verify(G, alphabet, s, t, c)
    index = {x:i for i,x in enumerate(symbols)}
    letter = {a:i for i,a in enumerate(alphabet)}
    def stack(xs):
        return lean_list(index[x] for x in xs)
    def poly(ys):
        return lean_list(stack(x) for x in sorted(ys,key=key))
    al = lean_list(f"({i} : Fin {len(alphabet)})" for i in range(len(alphabet)))
    lines = ["import Predict", "open Branch", f"namespace {namespace}",
             f"abbrev Letter := Fin {len(alphabet)}",
             f"abbrev Node := Fin {len(symbols)}",
             "def abc : List Letter := "+al,
             "def G : Grammar Node Letter := fun x a => match x.val, a.val with"]
    for (x,a), opts in sorted(G.items()):
        lines.append(f"  | {index[x]}, {letter[a]} => {poly(opts)}")
    lines += ["  | _, _ => []", "def c : Certificate Node Letter where",
              "  rows := " + lean_list(poly(p) for p in c.rows),
              "  plan := fun i a => match i, a.val with"]
    for i, plan in enumerate(c.plans):
        for a, items in plan.items():
            if items:
                uses = lean_list(f"⟨{stack(l)}, {j}, {stack(r)}⟩" for l,j,r in items)
                lines.append(f"    | {i}, {letter[a]} => {uses}")
    lines += ["    | _, _ => []", f"def source : List Node := {stack(s)}",
              f"def target : List Node := {stack(t)}",
              "set_option maxRecDepth 10000 in",
              "set_option maxHeartbeats 3000000 in",
              "theorem verified : check G abc source target c = true := by decide",
              "theorem full : ∀ a, a ∈ abc := by decide",
              "theorem all_words : ∀ w, run G source w = run G target w :=",
              "  checked_parity _ _ full _ _ _ verified",
              "theorem languages (h : Unique G source) (k : Unique G target) :",
              "    ∀ w, Language G source w ↔ Language G target w :=",
              "  checked_equivalence _ _ full _ _ _ verified h k",
              "#print axioms languages"]
    if prediction:
        lines += ["set_option maxHeartbeats 3000000 in",
                  "theorem lookahead : Predicts G := by",
                  "  intro i a b; cases b with",
                  "  | none => revert i a; decide",
                  "  | some b => revert i a b; decide",
                  "theorem equivalent : ∀ w, Language G source w ↔ Language G target w :=",
                  "  languages (predicted G lookahead source) (predicted G lookahead target)",
                  "#print axioms equivalent"]
    lines.append(f"end {namespace}")
    return "\n".join(lines)+"\n"
