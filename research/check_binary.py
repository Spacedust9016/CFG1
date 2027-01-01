"""Reproduce the two-letter cutoffs for up to three variables per grammar.

Read BINARY.md for the proof obligations. No input data files are needed.
Variable 0 is the start, terminal masks use bits 0 and 1 for a and b.
A signature (n,t,r) lists the count, terminal masks and binary rules.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product

if not __debug__:
    raise RuntimeError(
        "Proof checks require Python assertions. Remove -O or PYTHONOPTIMIZE."
    )


def canon(t, r):
    n = len(t)
    a = (n, t, tuple(sorted(r)))
    if n != 3 or t[1] < t[2]:
        return a
    flip = (0, 2, 1)
    return min(
        a,
        (
            n,
            (t[0], t[2], t[1]),
            tuple(sorted((flip[x], flip[y], flip[z]) for x, y, z in r)),
        ),
    )


def supports(t):
    """Seed the search with shortest trees and just enough rules for reachability."""
    variables = set(range(len(t)))

    def reach(r, seen):
        while True:
            new = seen | {x for a, b, c in r if a in seen for x in (b, c)}
            if new == seen:
                break
            seen = new
        if seen == variables:
            yield canon(t, r)
            return
        for a, b, c in product(seen, variables, variables):
            if b not in seen or c not in seen:
                yield from reach(r + [(a, b, c)], seen | {b, c})

    def derive(r, prod):
        if prod == variables:
            yield from reach(r, {0})
        else:
            for a, b, c in product(variables - prod, prod, prod):
                yield from derive(r + [(a, b, c)], prod | {a})

    yield from derive([], {i for i, x in enumerate(t) if x})


def slices(sig, H):
    """Exact words by length. Stop on any repeated parse at any useful variable."""
    n, t, r = sig
    rows = [None, [set(i for i in range(2) if m >> i & 1) for m in t]]
    for k in range(2, H + 1):
        cur = [set() for _ in t]
        for a, b, c in r:
            d = cur[a]
            for i in range(1, k):
                if not rows[k - i][c]:
                    continue
                for u in rows[i][b]:
                    head = u << (k - i)
                    for v in rows[k - i][c]:
                        w = head | v
                        if w in d:
                            return None
                        d.add(w)
        rows.append(cur)
    return tuple(frozenset(row[0]) for row in rows[1:])


def explore(n):
    """Add rules in every way. Ambiguity in a support persists in its extensions."""
    pool = {s for t in product(range(4), repeat=n) if any(t) for s in supports(t)}
    tested = set()
    rules = list(product(range(n), repeat=3))
    while pool:
        s = pool.pop()
        if s in tested:
            continue
        tested.add(s)
        p = slices(s, 7)
        if p is None:
            continue
        yield s, p
        _, t, r = s
        for x in rules:
            if x not in r:
                sig = canon(t, r + (x,))
                if sig not in tested:
                    pool.add(sig)
    print("variables", n, "supports/extensions checked", len(tested))


def infinite(s):
    """In a trimmed n-variable grammar a path of n edges reaches a cycle."""
    n, t, r = s
    active = set(range(n))
    for _ in range(n):
        active = {a for a, b, c in r if b in active or c in active}
    return 0 in active


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def add(p, q):
    return [
        (p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
        for i in range(max(len(p), len(q)))
    ]


def rational(s):
    """Guess from a prefix, then prove each series identity exactly by cross multiplication."""
    n, t, r = s
    counts = [[0, m.bit_count()] for m in t]
    for k in range(2, 17):
        for v in range(n):
            counts[v].append(
                sum(
                    counts[x][j] * counts[y][k - j]
                    for a, x, y in r
                    if a == v
                    for j in range(1, k)
                )
            )
    # These candidates suffice for this enumeration. No completeness assumption
    # about the list is needed: every accepted answer must pass the identities.
    denominators = [
        [1],
        [1, -1],
        [1, -2],
        [1, 0, -1],
        [1, 0, -4],
        [1, -1, -1],
        [1, -2, 1],
        [1, -3, 2],
        [1, -3, 3, -1],
    ]
    pq = []
    for coeffs in counts:
        for q in denominators:
            p = mul(coeffs, q)[: len(coeffs)]
            if not any(p[5:]):
                while p[-1] == 0:
                    p.pop()
                pq.append((p, q))
                break
        else:
            return None
    assert len(pq) == n and all(not p[0] and q[0] for p, q in pq)
    for v, (p, q) in enumerate(pq):
        a, b = [0, t[v].bit_count()], [1]
        for u, x, y in r:
            if u != v:
                continue
            f = mul(pq[x][0], pq[y][0])
            g = mul(pq[x][1], pq[y][1])
            a, b = add(mul(a, g), mul(f, b)), mul(b, g)
        if any(add(mul(a, q), [-x for x in mul(b, p)])):
            return None
    return pq[0]


def guess(s):
    """Propose a DFA by comparing responses to suffixes of length at most three."""
    n, t, r = s

    @lru_cache(None)
    def roots(w):
        if len(w) == 1:
            return {i for i, m in enumerate(t) if m >> w[0] & 1}
        return {
            a
            for k in range(1, len(w))
            for a, b, c in r
            if b in roots(w[:k]) and c in roots(w[k:])
        }

    def row(w):
        return tuple(
            0 in roots(w + v) for k in range(4) for v in product((0, 1), repeat=k)
        )

    states = {row(()): 0}
    reps = [()]
    trans = []
    for w in reps:
        assert len(reps) <= 20
        nxt = []
        for x in (0, 1):
            key = row(w + (x,))
            if key not in states:
                states[key] = len(reps)
                reps.append(w + (x,))
            nxt.append(states[key])
        trans.append(nxt)
    return trans, {i for k, i in states.items() if k[0]}


def regular(s, pq, T, final):
    """Prove inclusion by saturation, then equality of the counts at all lengths."""
    n, t, r = s
    m = len(T)
    paths = [
        {(i, T[i][x]) for i in range(m) for x in range(2) if mask >> x & 1}
        for mask in t
    ]
    while True:
        size = sum(map(len, paths))
        for a, b, c in r:
            paths[a] |= {(x, z) for x, y in paths[b] for u, z in paths[c] if y == u}
        if size == sum(map(len, paths)):
            break
    assert all(y in final for x, y in paths[0] if x == 0)
    p, q = pq
    # DFA series U/V has deg U <= m-1 and deg V <= m by the adjugate formula.
    hi = max(len(p) - 1 + m, len(q) - 1 + m - 1)
    vec = [1] + [0] * (m - 1)
    coeff = []
    for k in range(hi + 1):
        coeff.append(sum(vec[i] for i in final))
        vec = [sum(vec[i] * T[i].count(j) for i in range(m)) for j in range(m)]
    assert mul(coeff, q)[: hi + 1] == p + [0] * (hi + 1 - len(p))


def symbolic(s):
    """Collect the start equations reachable by substitution and one-sided stars."""
    n, t, r = s
    eq = {
        i: {(x,) for j, x in enumerate("ab") if t[i] >> j & 1}
        | {(b, c) for a, b, c in r if a == i}
        for i in range(n)
    }
    out = set()
    for order in permutations(range(1, n)):
        sys = eq.copy()
        for v in order:
            a = sys.pop(v)
            base = {u for u in a if v not in u}
            rest = a - base
            if rest:
                # A star may contain the retained start, never a variable to be eliminated.
                if any(
                    any(isinstance(y, int) and y not in (0, v) for y in u)
                    or u.count(v) != 1
                    for u in rest
                ):
                    break
                if all(u[0] == v for u in rest):
                    star = ("star", frozenset(u[1:] for u in rest))
                    base = {u + (star,) for u in base}
                elif all(u[-1] == v for u in rest):
                    star = ("star", frozenset(u[:-1] for u in rest))
                    base = {(star,) + u for u in base}
                else:
                    break
            sys = {
                i: {
                    sum(parts, ())
                    for u in e
                    for parts in product(*(base if x == v else {(x,)} for x in u))
                }
                for i, e in sys.items()
            }
        else:
            out.add(frozenset(sys[0]))
    return out


def certify(group):
    if all(not infinite(s) for s in group):
        return "finite"
    if len({j for _, t, _ in group for m in t for j in (0, 1) if m >> j & 1}) == 1:
        return "unary"  # Theorem U at n=3
    if set.intersection(*(symbolic(s) for s in group)):
        return "equations"
    trans, final = guess(group[0])
    for s in group:
        pq = rational(s)
        assert pq is not None, s
        regular(s, pq, trans, final)
    return "dfa"


def max_delay(left, right):
    # Each left class is also in right. Once distinct profiles agree on the
    # first k slices, some such pair must differ at k+1 for the largest k.
    assert left <= right
    for k in range(6, -1, -1):
        counts = Counter(p[:k] for p in right)
        if any(counts[p[:k]] > 1 for p in left):
            return k + 1
    return 0


def main():
    candidates = {s: p for n in (1, 2, 3) for s, p in explore(n)}
    groups = defaultdict(list)
    for s, p in sorted(candidates.items()):
        if slices(s, 12) is not None:
            groups[p].append(s)
    print(
        "Trimmed candidates:",
        len(candidates),
        "through 7,",
        sum(map(len, groups.values())),
        "through 12",
    )
    print("Nonempty positive profiles:", len(groups))
    assert sum(map(len, groups.values())) == 2005 and len(groups) == 1154
    checks = Counter(certify(g) for g in groups.values() if len(g) > 1)
    print("All-length checks:", dict(checks))
    assert sum(checks.values()) == 397
    for both in (False, True):

        def profiles(n):
            ps = {
                p
                for p, g in groups.items()
                if any(s[0] <= n and (not both or infinite(s)) for s in g)
            }
            if not both:
                ps.add((frozenset(),) * 7)
            return ps

        small, large = profiles(2), profiles(3)
        bounds = (
            max_delay(small, small),
            max_delay(small, large),
            max_delay(large, large),
        )
        print(
            "Both infinite" if both else "All pairs",
            "(2 vs 2, 2 vs 3, 3 vs 3):",
            bounds,
        )
        assert bounds == ((2, 4, 5) if both else (3, 5, 6))
    print("PASS")


if __name__ == "__main__":
    main()
