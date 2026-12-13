"""Reproducible comparisons with finite derivation enumeration. Run python -B test_linear.py."""
import itertools
import random
from linear import ZERO, ONE, word, equivalent, compile_rules


def words(letters, bound):
    for k in range(bound+1):
        for w in itertools.product(letters, repeat=k):
            yield "".join(w)


def brute(rules, starts, bound):
    # Independent GF(2) path enumeration for rules with positive total growth.
    out = []
    for start in starts:
        work = [("", start, "")]
        support = set()
        while work:
            prefix, state, suffix = work.pop()
            for i, l, j, r in rules:
                if i != state:
                    continue
                if len(prefix + l + r + suffix) > bound:
                    continue
                if j is None:
                    support ^= {prefix + l + r + suffix}
                else:
                    assert l or r
                    work.append((prefix + l, j, r + suffix))
        out.append(support)
    return out


def check_compile(rules, bound):
    initials, steps, names = compile_rules(rules, ["S", "T"])
    # Recover coefficients directly from the affine derivatives.
    table = {}
    outputs = [set(), set()]
    for w in words("ab", bound):
        if not w:
            v = initials
        elif w[0] not in steps:
            v = [0] * len(initials)
        else:
            v = [(row[-1].coeff(w[1:]) + sum(
                table[w[1:k]][j] * c.coeff(w[k:]) for k in range(1, len(w)+1)
                for j, c in enumerate(row[:-1]) if c)) % 2
                 for row in steps[w[0]]]
        table[w] = v
        for i, name in enumerate(["S", "T"]):
            if v[names[name]]:
                outputs[i].add(w)
    assert outputs == brute(rules, ["S","T"], bound), rules


def example(label, rules, expected):
    trace = []
    got = equivalent(rules, "S", "T", trace)
    assert got == expected, (rules, trace)
    a,b = brute(rules, ["S","T"], 14)
    assert (a == b) == expected
    print(f"{label}: equal={got}, elimination trace={trace}")
    return trace


def main():
    # Rational arithmetic, including a noncommuting product.
    a, b = word("a"), word("b")
    assert a*b + b*a
    assert not (a*b + word("ab"))
    f = ONE + a*b + b + b*a*a
    g = f.inverse()
    assert not (f*g + ONE) and not (g*f + ONE)
    for w in words("ab", 6):
        assert g.coeff(w) == (int(not w) + sum(
            g.coeff(w[len(t):]) for t in ["ab", "b", "baa"] if w.startswith(t))) % 2
        for c in "ab":
            assert g.left(c).coeff(w) == g.coeff(c+w)
            assert g.right(c).coeff(w) == g.coeff(w+c)

    # Both generate a^n (bc)^n. In T, one b is moved into the base rule.
    s = [("S", "", None, ""), ("S", "a", "S", "bc")]
    t = [("T", "", None, ""), ("T", "a", "U", "c"),
         ("U", "b", None, ""), ("U", "a", "U", "cb")]
    trace = example("shifted boundary", s+t, True)
    assert any(d > 0 for _,_,d,_ in trace)
    example("same words through length 5", s+t[:-1]+[("U","a","U","bc")], False)
    example("epsilon-left recursion",
            [("S","",None,""), ("S","","S","ab"),
             ("T","",None,""), ("T","ab","T","")], True)
    example("even and odd recursion depths",
            s+[("T","",None,""),("T","a",None,"bc"),("T","aa","T","bcbc")],True)
    example("different center, unary",
            [("S","",None,""),("S","a","S","a"),
             ("T","",None,""),("T","aa","T","")], True)

    rng = random.Random(74912)
    def make():
        rules = []
        for i in "ST":
            rules.append((i, rng.choice(["","a","b"]), None, ""))
            for _ in range(rng.randint(1,3)):
                l,r = rng.choice([("a","b"),("b","a"),("","a"),("a",""),
                                  ("b",""), ("","bb"), ("ab","a")])
                rules.append((i,l,rng.choice("ST"),r))
        return rules

    for i in range(120):
        r = make()
        if i < 25:
            check_compile(r, 6)
        out = brute(r, ["S","T"], 8)
        ans = equivalent(r, "S", "T")
        if out[0] != out[1]:
            assert not ans, r
        # A renamed copy must agree even for ambiguous inputs (parity).
        renamed = [(k.lower(), l, j and j.lower(), v) for k,l,j,v in r]
        assert equivalent(r+renamed,"S","s"), r
    print("Rational operations, 25 compiler checks and 120 seeded cases passed.")


if __name__ == "__main__":
    main()
