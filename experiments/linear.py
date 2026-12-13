"""Experimental GF(2) equivalence test for two unambiguous linear CFGs.

A system is a list of productions of form (lhs, left, next_state, right).
left and right are strings. If next_state is None the rule ends with
the constant left+right. Compare two designated states in a joint grammar.
Only the Lean files have been machine checked. See README.md.
"""
from __future__ import annotations
from dataclasses import dataclass
from functools import reduce
from operator import xor


def bits(v):
    while v:
        i = v.bit_length() - 1
        yield i
        v ^= 1 << i


def mul(v, rows):
    return reduce(xor, (rows[i] for i in bits(v)), 0)


def dot(x, y):
    return (x & y).bit_count() % 2


def col(rows, v):
    return sum(dot(x, v) << i for i, x in enumerate(rows))


@dataclass(frozen=True)
class R:
    """A rational series, with binary vectors encoded as integers."""
    n: int
    start: int
    matrices: dict[str, tuple[int, ...]]
    end: int

    def m(self, a):
        return self.matrices.get(a, (0,) * self.n)

    def __bool__(self):
        # Arithmetic operations always return a trimmed representation.
        return bool(self.start and self.end)

    def coeff(self, w=""):
        x = self.start
        for a in w:
            x = mul(x, self.m(a))
        return dot(x, self.end)

    def transpose(self):
        return R(self.n, self.end, {
            a: tuple(col(rows, 1 << i) for i in range(self.n))
            for a, rows in self.matrices.items()}, self.start)

    def reachable(self):
        # Incremental row basis. Coordinates returned by insert are
        # relative to the reduced vectors stored in basis.
        basis, pivots = [], {}

        def insert(v):
            code = 0
            while v:
                p = v.bit_length() - 1
                if p not in pivots:
                    pivots[p] = len(basis)
                    basis.append(v)
                j = pivots[p]
                code ^= 1 << j
                v ^= basis[j]
            return code

        start = insert(self.start)
        mats = {a: [] for a in self.matrices}
        # The list grows as new reachable directions are found.
        for v in basis:
            for a, rows in self.matrices.items():
                mats[a].append(insert(mul(v, rows)))
        return R(len(basis), start, {a: tuple(v) for a, v in mats.items()
                                     if any(v)}, col(basis, self.end))

    def trim(self):
        t = self.reachable()
        return t.transpose().reachable().transpose() if t.end else ZERO

    def __add__(self, other):
        if not self:
            return other
        if not other:
            return self
        if self == other:
            return ZERO
        n = self.n
        mat = {a: self.m(a) + tuple(r << n for r in other.m(a))
               for a in self.matrices.keys() | other.matrices.keys()}
        return R(n + other.n, self.start | other.start << n, mat,
                 self.end | other.end << n).trim()

    def __mul__(self, other):
        # Concatenation. The upper-right block changes components
        # just before consuming the first letter of the second factor.
        if not self or not other:
            return ZERO
        if self == ONE:
            return other
        if other == ONE:
            return self
        n = self.n
        mat = {}
        for a in self.matrices.keys() | other.matrices.keys():
            bridge = mul(other.start, other.m(a)) << n
            mat[a] = tuple(r | (bridge if self.end >> i & 1 else 0)
                           for i, r in enumerate(self.m(a))) + tuple(
                               r << n for r in other.m(a))
        return R(n + other.n, self.start, mat,
                 self.end * other.coeff() | other.end << n).trim()

    def inverse(self):
        if not self.coeff():
            raise ValueError("A unit must have constant coefficient 1")
        f = ONE + self  # proper
        mat = {}
        for a, rows in f.matrices.items():
            restart = mul(f.start, rows)
            mat[a] = tuple(r ^ (restart if f.end >> i & 1 else 0)
                           for i, r in enumerate(rows))
        return ONE + R(f.n, f.start, mat, f.end).trim()

    def left(self, a):
        return R(self.n, mul(self.start, self.m(a)), self.matrices, self.end).trim()

    def right(self, a):
        return R(self.n, self.start, self.matrices, col(self.m(a), self.end)).trim()


ZERO = R(0, 0, {}, 0)
ONE = R(1, 1, {}, 1)


def word(w):
    mat = {a: tuple((1 << (i+1)) if b == a else 0 for i, b in enumerate(w))
           + (0,) for a in set(w)}
    return R(len(w)+1, 1, mat, 1 << len(w))


# An affine expression is [c_0,...,c_{n-1},d], meaning sum X_i c_i + d.
def plus(x, y):
    return [a + b for a, b in zip(x, y, strict=True)]


def scale(x, r):
    return [a * r for a in x]


def substitute(x, p, rhs):
    return plus(x[:p] + x[p+1:], scale(rhs, x[p]))


def unit(n, i, one=ONE, zero=ZERO):
    return [one if j == i else zero for j in range(n+1)]


def eliminate(initial, steps, tests, trace=None, zero=ZERO):
    """Return whether all tests vanish on the unique guarded solution."""
    while True:
        active = []
        for t in tests:
            if not any(t[:-1]):
                if t[-1]:
                    return False
            elif sum(c.coeff() * x for x, c in zip(initial, t)) % 2 != t[-1].coeff():
                return False
            else:
                active.append(t)
        if not active:
            return True

        # Strip final letters until a coefficient becomes a unit.
        # Prefer a minimum-length monomial via breadth-first search.
        t = min(active, key=lambda row: sum(c.n for c in row))
        layer = [t]
        depth = 0
        while True:
            found = next(((v, i) for v in layer for i, r in enumerate(v[:-1])
                          if r.coeff()), None)
            if found is not None:
                q, p = found
                break
            layer = [u for v in layer for a in steps
                     if any((u := [c.right(a) for c in v])[:-1])]
            if not layer:
                raise ValueError("Missing alphabet symbols")
            depth += 1
        rhs = scale(q[:p] + q[p+1:], q[p].inverse())
        if trace is not None:
            trace.append((len(initial), p, depth, max(c.n for c in rhs)))
        if sum(c.coeff() * x for x, c in zip(initial, q)) % 2 != q[-1].coeff():
            return False

        # Left derivative of sum X_i q_i + d, accounting for empty X_i.
        tests = [substitute(t, p, rhs) for t in active]
        newsteps = {}
        for a, rows in steps.items():
            guard = [zero] * len(q)
            guard[-1] = q[-1].left(a)
            for i, c in enumerate(q[:-1]):
                guard = plus(guard, scale(rows[i], c))
                if initial[i]:
                    guard[-1] = guard[-1] + c.left(a)
            tests.append(substitute(guard, p, rhs))
            newsteps[a] = [substitute(r, p, rhs) for i, r in enumerate(rows) if i != p]
        initial = initial[:p] + initial[p+1:]
        steps = newsteps


def compile_rules(rules, starts, *, literal=word, zero=ZERO, one=ONE,
                  alphabet_map=lambda x: x):
    """Expand left blocks and close transitions consuming no left letter."""
    names = dict.fromkeys(starts)
    alphabet = set()
    expanded = []
    for lhs, left, state, right in rules:
        names[lhs] = None
        alphabet.update(alphabet_map(left + right))
        if state is not None:
            names[state] = None
            for a in left[:-1]:
                fresh = object()
                names[fresh] = None
                expanded.append((lhs, a, fresh, ""))
                lhs = fresh
            left = left[-1:]
        expanded.append((lhs, left, state, right))
    ids = {x: i for i, x in enumerate(names)}
    n = len(ids)
    base = [zero] * n
    silent = [[zero] * n for _ in range(n)]
    steps = {a: [[zero] * (n+1) for _ in range(n)] for a in sorted(alphabet)}
    for lhs, left, state, right in expanded:
        i = ids[lhs]
        if state is None:
            base[i] = base[i] + literal(left + right)
        else:
            j = ids[state]
            row = steps[left][i] if left else silent[i]
            row[j] = row[j] + literal(right)

    # Solve X_i = B_i + sum_j X_j silent[i][j], treating the guarded
    # parts B_j as independent unknowns. Use right multiplication throughout.
    closure = [unit(n-1, i, one, zero) for i in range(n)]
    for k in range(n):
        u = one + silent[k][k]
        if not u.coeff():
            raise ValueError("Remove unproductive states and epsilon unit cycles")
        inv = u.inverse()
        silent[k][k] = zero
        silent[k] = scale(silent[k], inv)
        closure[k] = scale(closure[k], inv)
        for i in range(n):
            if i != k and silent[i][k]:
                c = silent[i][k]
                silent[i][k] = zero
                silent[i] = plus(silent[i], scale(silent[k], c))
                closure[i] = plus(closure[i], scale(closure[k], c))
    constants = [sum((base[j] * c for j, c in enumerate(row)), zero)
                 for row in closure]
    for a, rows in steps.items():
        updated = []
        for i, row in enumerate(closure):
            result = [zero] * n + [constants[i].left(a)]
            for j, c in enumerate(row):
                if c:
                    result = plus(result, scale(rows[j], c))
            updated.append(result)
        steps[a] = updated
    return [c.coeff() for c in constants], steps, ids


def equivalent(rules, left_start, right_start, trace=None):
    """The answer concerns language equality under the unambiguity promise."""
    initial, steps, ids = compile_rules(rules, [left_start, right_start])
    n = len(initial)
    obs = plus(unit(n, ids[left_start]), unit(n, ids[right_start]))
    return eliminate(initial, steps, [obs], trace)
