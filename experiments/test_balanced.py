"""Independent checks of balanced token substitution and branching grammars."""
from functools import lru_cache
from random import Random
import balanced as b
import linear as lin
from test_linear import words


@lru_cache(None)
def spellings(w):
    """Every spelling by literal characters and nonoverlapping primitive blocks."""
    if not w:
        return ("",)
    result = [w[0]+s for s in spellings(w[1:])]
    if w.startswith("("):
        height = 0
        for k, c in enumerate(w):
            if c not in "()":
                break
            height += 1 if c == "(" else -1
            if height == 0:
                result.extend("@"+s for s in spellings(w[k+1:]))
                break
    return tuple(result)


def check(r, inputs):
    l = {a:r.left(a) for a in "()x"}
    t = {a:r.right(a) for a in "()x"}
    any_yes = False
    for w in inputs:
        target = sum(r.raw.coeff(s) for s in spellings(w)) % 2
        assert target == r.coeff(w), (w,r,target)
        if w:
            assert target == l[w[0]].coeff(w[1:])
            assert target == t[w[-1]].coeff(w[:-1])
        any_yes |= bool(target)
    if any_yes:
        assert r


def main():
    p = b.literal("@")
    forest = (b.ONE + p).inverse()
    inline = b.literal("(") * forest * b.literal(")")
    assert p and not (p+inline)
    assert not (forest + b.ONE + p * forest)
    assert not (forest + b.ONE + forest * p)
    assert not (p * forest + forest * p)
    assert b.literal("x") * p + p * b.literal("x")
    deep = "(" * 120 + ")" * 120
    assert p.coeff(deep) and not p.coeff(deep + deep)
    assert forest.coeff(deep + deep)
    assert not p.coeff("(x)")
    # P compared with an independent expansion ( D ). D has right recursion D P.
    rules = [("S","",None,"@"),("T","(","X",")"),
             ("X","",None,""),("X","","X","@")]
    assert b.equivalent(rules,"S","T")
    assert not b.equivalent(rules[:-1],"S","T")
    # Two presentations of x^n followed by exactly n primitive blocks.
    r = [("S","",None,""),("S","x","S","@"),
         ("T","",None,""),("T","x",None,"@"),("T","xx","T","@@")]
    trace = []
    assert b.equivalent(r,"S","T",trace)
    print("Even/odd decomposition of x^n P^n passed.", trace)
    assert not b.equivalent(r[:-1]+[("T","xx","T","@")],"S","T")
    # One grammar generates the full Dyck language, the other only nested towers.
    assert not b.equivalent([("S","",None,""),("S","","S","@"),
                             ("T","",None,""),("T","(","T",")")],"S","T")
    rng = Random(2137)
    inputs = list(words("()x",5))
    for r in [p, inline, forest, p+inline, b.literal("((@))")]:
        check(r, inputs)
    for _ in range(40):
        n = rng.randint(1,4)
        def vec():
            return rng.randrange(2**n)
        mat = {a:tuple(vec() for _ in range(n)) for a in "()@x"}
        r = b.Balanced(lin.R(n,vec(),mat,vec()).trim())
        check(r, inputs)
        # Exact zero identities with surrounding arbitrary contexts.
        assert not (r*(p+inline)*r)
    print(f"Balanced token checks passed for 45 series on {len(inputs)} inputs each.")


if __name__ == "__main__":
    main()
