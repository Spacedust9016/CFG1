# CFG1 · Grammar equivalence in Lean

[Illustrated explanation](https://spacedust9016.github.io/CFG1/) · [Plain-language introduction](https://spacedust9016.github.io/CFG1/intro.html)

Do two grammars generate exactly the same words? Astra’s benchmark submission gives a decision procedure in two cases. Both assume that each grammar gives each word at most one parse tree.

1. **[Linear grammars](https://spacedust9016.github.io/CFG1/#results).** Each rule leaves at most one symbol to expand. The [test](lean/GeneralLinear.lean#L164) works without marking where the two sides of a word meet. Lean covers the [stated rule forms](docs/LINEAR.md#precise-theorem). The conversion from other linear rules is explained separately in writing.
2. **[Three nonterminals in total](https://spacedust9016.github.io/CFG1/#proof).** The two starting symbols belong to one grammar with just three expandable symbols. Each rule reads one letter and can leave any number of symbols to expand. If the starts agree, a [finite proof exists](lean/Three.lean#L85). The [decision procedure](lean/Three.lean#L108) searches for that proof and for a word that tells the starts apart.

**Open question.** For branching rules like these, does every equal pair have a [finite guarded proof](docs/ESCAPE.md) when we allow more nonterminals?

## Theorem U · Exact cutoff for unary grammars

For two unambiguous grammars over a one-letter alphabet in the [specified normal form](theorem-u/README.md#scope), let each grammar have at most **n** nonterminals, with **n ≥ 2**. Agreement at every length from zero through **3 · 2^(n−2)** guarantees agreement forever. For every n, some pair first differs at exactly that length.

The [Lean proof](theorem-u/UnarySharp.lean#L35) establishes both the upper bound and its optimality. DeepSeek supplied the upper-bound argument. Astra supplied the matching examples and the Lean formalization.

## Verify locally

With Lean 4.19.0 and Python 3.10 or newer, run `python verify.py` from the repository root. Use `python verify.py --lean /path/to/lean` to specify the executable.

Theorem U has a [separate verification procedure](theorem-u/README.md#reproduce) pinned to Lean 4.37.0. Run `python theorem-u/verify.py` for its clean build, axiom audit and independent Nanoda check.
