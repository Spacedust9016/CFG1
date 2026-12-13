"""Experimental extension to nonlinear balanced suffixes.

The token @ denotes one primitive balanced block P. Its language has grammar
P -> ( D ) and D -> epsilon | P D. The character @ is reserved.
It can occur in a constant or to the right of the recursive variable.
"""
from dataclasses import dataclass
from functools import cached_property
import linear as lin


def product(x, y):
    return tuple(lin.mul(row, y) for row in x)


def add(x, y):
    return tuple(a ^ b for a,b in zip(x, y, strict=True))


def ident(n):
    return tuple(1 << i for i in range(n))


def basis_insert(basis, v):
    while v:
        i = v.bit_length() - 1
        if i not in basis:
            basis[i] = v
            return v
        v ^= basis[i]
    return 0


def pure_span(r):
    """Span of (matrix,1) over balanced words on '(' and ')' alone."""
    n = r.n
    mask = (1 << n) - 1
    basis = {}
    elems = []
    pending = [(ident(n), 1)]
    while pending:
        mat, c = pending.pop()
        packed = (c << (n*n)) | sum(v << (n*i) for i,v in enumerate(mat))
        v = basis_insert(basis, packed)
        if not v:
            continue
        # The extra homogeneous coordinate matters: the token transition
        # is added only once for an odd sum of balanced inputs.
        mat = tuple((v >> (n*i)) & mask for i in range(n))
        c = v >> (n*n)
        elems.append((mat,c))
        wrap = product(product(r.m("("), mat), r.m(")"))
        pending.append((add(wrap, r.m("@")) if c else wrap, c))
        for other, d in elems:
            pending.append((product(mat, other), c & d))
            pending.append((product(other, mat), c & d))
    return [mat for mat,_ in elems]


def nonzero(r):
    """Test for any nonzero word after token substitution, without a cutoff."""
    if not r:
        return False
    if "@" not in r.matrices:
        return True
    pure = pure_span(r)
    # Within each parenthesis-only segment, unmatched closes must come
    # before unmatched opens. Neutral letters start a new segment.
    seen = [{}, {}]
    pending = [(0,r.start)]
    while pending:
        phase, v = pending.pop()
        v = basis_insert(seen[phase], v)
        if not v:
            continue
        if lin.dot(v,r.end):
            return True
        for mat in pure:
            pending.append((phase,lin.mul(v,mat)))
        for a,mat in r.matrices.items():
            if a == "@" or (a == ")" and phase):
                continue
            pending.append((int(a == "("),lin.mul(v,mat)))
    return False


def summary(r, w):
    """Sum all literal and token parses. An unmatched opener stays literal."""
    out = ident(r.n)
    stack = []
    if "@" in w:
        raise ValueError("@ is a token, not an input letter")
    for a in w:
        if a == "(":
            stack.append(out)
            out = ident(r.n)
        elif a == ")" and stack:
            nested = product(product(r.m("("), out), r.m(")"))
            out = product(stack.pop(),add(nested, r.m("@")))
        else:
            while stack:
                out = product(product(stack.pop(),r.m("(")),out)
            out = product(out,r.m(a))
    while stack:
        out = product(product(stack.pop(),r.m("(")),out)
    return out


# The derivative of P on '(' is P* ')'. Its right derivative on ')' is '(' P*.
FOREST = (lin.ONE + lin.word("@")).inverse()
OPEN_TAIL = FOREST * lin.word(")")
CLOSE_HEAD = lin.word("(") * FOREST


@dataclass(frozen=True)
class Balanced:
    raw: lin.R

    @property
    def n(self):
        return self.raw.n

    @cached_property
    def live(self):
        return nonzero(self.raw)

    def __bool__(self):
        return self.live

    def coeff(self, w=""):
        if not w:
            return self.raw.coeff()
        return lin.dot(lin.mul(self.raw.start, summary(self.raw,w)), self.raw.end)

    def __add__(self, other):
        return Balanced(self.raw + other.raw)

    def __mul__(self, other):
        return Balanced(self.raw * other.raw)

    def inverse(self):
        return Balanced(self.raw.inverse())

    def left(self, a):
        if a == "@":
            raise ValueError("Derivative must consume a terminal")
        v = self.raw.left(a)
        if a == "(":
            v = v + OPEN_TAIL * self.raw.left("@")
        return Balanced(v)

    def right(self, a):
        if a == "@":
            raise ValueError("Derivative must consume a terminal")
        v = self.raw.right(a)
        if a == ")":
            v = v + self.raw.right("@") * CLOSE_HEAD
        return Balanced(v)


ZERO = Balanced(lin.ZERO)
ONE = Balanced(lin.ONE)


def literal(w):
    return Balanced(lin.word(w))


def equivalent(rules, s, t, trace=None):
    rules = list(rules)
    for _, left, j, _ in rules:
        if j is not None and "@" in left:
            raise ValueError("Only ordinary letters may precede the recursive variable")
    v, transitions, ids = lin.compile_rules(
        rules, [s,t], literal=literal, zero=ZERO, one=ONE,
        alphabet_map=lambda w: w.replace("@","()"))
    obs = lin.plus(lin.unit(len(v),ids[s],ONE,ZERO), lin.unit(len(v),ids[t],ONE,ZERO))
    return lin.eliminate(v, transitions, [obs], trace, zero=ZERO)
