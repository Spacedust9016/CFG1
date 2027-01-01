"""Check the displayed lower bounds with exact words and parse multiplicities."""

from check_binary import slices


def compare(left, right, expected):
    p, q = (slices(s, expected + 2) for s in (left, right))
    assert p is not None and q is not None, "ambiguous parse"
    first = next(i for i, (x, y) in enumerate(zip(p, q), 1) if x != y)
    assert first == expected, (first, expected)
    return p[first - 1], q[first - 1]


def unary(n, step):
    # Start 0 produces two maximal blocks. Variable i produces 2**(i-1) a's.
    t = (0, 1) + (0,) * (n - 2)
    rules = [(i, i - 1, i - 1) for i in range(2, n)] + [(0, n - 1, n - 1)]
    if step:
        rules.append((0, 0, step))
    return n, t, rules


def paired(n, left):
    # The last two variables are A -> b and B -> a.
    a, b = n - 2, n - 1
    t = (0,) * (n - 2) + (2, 1)
    rules = [(i, i + 1, i + 1) for i in range(n - 3)]
    return n, t, rules + [(n - 3, a, b), (b if left else a, 0, 0)]


def main():
    print("n   Theorem U   infinite unary   infinite binary example")
    for n in range(3, 9):
        m = 2 ** (n - 2)
        compare(unary(n, None), unary(n, n - 1), 3 * m)
        compare(unary(n, n - 2), unary(n, n - 1), 5 * m // 2)
        x, y = compare(paired(n, True), paired(n, False), 3 * m - 1)
        assert x.isdisjoint(y) and len(x) == len(y) == m // 2
        print(f"{n}   {3 * m:9}   {5 * m // 2:14}   {3 * m - 1:23}")
    # At n=2 both infinite unary languages have unit step.
    all_a = (2, (1, 1), [(0, 0, 1)])
    compare(all_a, unary(2, 1), 1)
    compare(unary(2, None), unary(2, 1), 3)
    prefix = (2, (1, 2), [(0, 1, 0)])
    compare(prefix, (2, (1, 2), [(0, 0, 1)]), 2)
    compare(prefix, (3, (1, 2, 0), [(0, 1, 0), (0, 2, 2), (2, 1, 1)]), 4)
    compare(all_a, (3, (1, 1, 0), [(0, 1, 1), (0, 1, 2), (0, 2, 2), (2, 1, 1)]), 5)
    print("PASS (finite checks of the examples only)")


if __name__ == "__main__":
    main()
