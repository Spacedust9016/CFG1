# CFG1 · Grammar equivalence in Lean

[Illustrated explanation](https://spacedust9016.github.io/CFG1/) · [Plain-language introduction](https://spacedust9016.github.io/CFG1/intro.html)

Two Lean theorems from Astra’s benchmark submission warrant closer comparison with earlier work.

1. **[Unmarked linear grammars](https://spacedust9016.github.io/CFG1/#results).** Given two unambiguous starts, the test decides whether they generate the same words without requiring a marked midpoint. Lean covers the [specified rule forms](docs/LINEAR.md#precise-theorem). The conversion from general linear syntax is a written argument. [Lean theorem](lean/GeneralLinear.lean#L164).
2. **[Three nonterminals](https://spacedust9016.github.io/CFG1/#proof).** In a joint grammar with three nonterminals total and rules of the form `X → a X₁ … Xₖ`, every true parity equality between two single starts has a finite guarded proof. The [two-generator argument](docs/COMPRESSION.md) supplies the finite equations behind it. Under unambiguity this gives a decision procedure for language equality. [Lean result](lean/Three.lean#L85) · [Decision procedure](lean/Three.lean).

The [general compression conjecture](docs/ESCAPE.md) remains open. The [technical notes](docs/COMPRESSION.md) cover the supporting results and earlier work.

## Verify locally

With Lean 4.19.0 and Python 3.10 or newer, run `python verify.py` from the repository root. Use `python verify.py --lean /path/to/lean` to specify the executable.
