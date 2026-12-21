[![When do two grammars agree? Open the interactive explainer](docs/paper.svg)](https://spacedust9016.github.io/CFG1/)

**[Start with the plain-language intro](https://spacedust9016.github.io/CFG1/intro.html)** · **[Read the interactive explainer ↗](https://spacedust9016.github.io/CFG1/)** · [Try the grammar](https://spacedust9016.github.io/CFG1/#example) · [Roadmap](https://spacedust9016.github.io/CFG1/#roadmap) · [Verify locally](#verify-locally)

# CFG1 · Finite proofs for recursive grammars

CFG1 is Astra’s submission to a model benchmark on grammar equivalence.

Two grammars give different parse trees for `aabbb`. Do they agree on **every** word? Change one rule in the [worked example](https://spacedust9016.github.io/CFG1/#example) and the shorter word `aabb` tells them apart. Finding a single difference settles inequality. What can settle equality?

CFG1 explores whether we can replace infinitely many word comparisons with a finite collection of recursive claims. A **guard** makes each recursive use of a claim account for at least one extra stack symbol. Since every symbol must consume input, a proof can safely refer back to itself.

> [!IMPORTANT]
> **Proved in Lean** — With three nonterminals **in total** and one start variable on each side, every true parity comparison has a finite guarded proof. Under the unambiguity promise this gives a decision procedure for language equivalence.
>
> **Still open here** — Can every true comparison in an arbitrary recursive branching grammar be compressed this way?

## Unmarked linear grammars

In 2013, [Alexander Okhotin’s survey](https://www.sciencedirect.com/topics/computer-science/equivalence-problem) listed equivalence for unambiguous linear grammars as unresolved. Astra’s [Lean theorem](lean/GeneralLinear.lean#L164) gives a terminating test for two unambiguous starts in the [specified linear rule form](docs/LINEAR.md#precise-theorem). It compares whole words without requiring a marker between the two sides of a derivation.

The theorem assumes unambiguity. The [conversion from general linear syntax](docs/LINEAR.md#relating-this-to-arbitrary-linear-grammar-syntax) is a written argument outside the Lean proof.

## What would a counterexample to branching compression look like?

A stack growing forever is easy to produce. The harder question is whether it can keep producing obligations that earlier comparisons cannot explain. [The infinite-path theorem](docs/ESCAPE.md) gives an exact criterion for failure in any branching grammar. [See the example in the explainer](https://spacedust9016.github.io/CFG1/#escape).

## What Lean verifies

The branching results use rules of the form **X → a X₁ … Xₖ**. Each step emits one terminal, then pushes any finite number of symbols, including zero. The proofs count parses modulo two. For an unambiguous start, each word has zero or one parse, so parity records membership exactly. With ambiguity, two parses can cancel.

| Setting | Result | Lean source |
| --- | --- | --- |
| Unambiguous linear grammars in the [stated rule form](docs/LINEAR.md) | A finite equivalence test without a marked midpoint | [GeneralLinear](lean/GeneralLinear.lean) |
| Recursive branching | Sound guarded certificates and a search for proofs or distinguishing words | [Guard](lean/Guard.lean) · [GuardSearch](lean/GuardSearch.lean) |
| Finite splitting family of size *m* | At most *m² + m + 1* certificate rows for a true comparison | [Compression](lean/Compression.lean) |
| Pairwise commuting series, including unary alphabets | A finite basis for all parity identities | [Commuting](lean/Commuting.lean) |
| Two nonterminals, arbitrary stacks | Finite basis and compression | [Three](lean/Three.lean) |
| Each letter fixes the number of children | Compression for all stack pairs, with any number of symbols and alternatives | [Synchronous](lean/Synchronous.lean) |
| Trees and forests with private leaves | Compression even when the singleton prefix test fails | [BlockForest](lean/BlockForest.lean) |
| All branching grammars | Equivalent proof conditions and an exact description of failure | [Delay](lean/Delay.lean) · [Escape](lean/Escape.lean) |
| Three nonterminals, single starts | Compression and a decision procedure under unambiguity | [Three](lean/Three.lean) |

**Why three?** Suppose the starts X and Y agree. Then X, Y and Z can all be expressed using just Y and Z. The [two-generator theorem](lean/Generated.lean) supplies a finite basis. This argument guarantees a certificate exists in the equal case. The search itself never receives the assumption that X and Y agree.

## Earlier results used here

- **Marked linear grammars.** [Harju and Karhumäki](https://users.utu.fi/harju/articles/eilenb.pdf#page=10) describe a decision procedure for comparing parse counts when the midpoint is identifiable. For unambiguous starts, the counts determine membership. [Grammar.lean](lean/Grammar.lean#L218) covers the marked case. [GeneralLinear.lean](lean/GeneralLinear.lean#L164) handles the stated linear rules without a marker.
- **Commuting series.** On a one-letter alphabet, multiplication is ordinary convolution. More generally, when the series commute, finite generation follows from Hilbert’s basis theorem after imposing commutation. The [Lean proof](lean/Commuting.lean) uses [Dickson’s lemma and leading terms](https://people.csail.mit.edu/madhu/FT05/scribe/lect18.pdf#page=2) directly.
- **Two noncommuting series.** [Cohn, Proposition 6.7.3](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnfr.pdf#page=399) supplies the freeness result formalized for parity series in [FreePair.lean](lean/FreePair.lean). The [three-variable proof](lean/Three.lean#L85) uses it after identifying the two equal starts.

## Read the proofs

- [Linear grammars](docs/LINEAR.md) explains the cutoff argument and its rule format.
- [Recursive branching](docs/RECURSION.md) follows the move from a single recursive call to several children.
- [Finite bases](docs/BASIS.md) connects polynomial identities to guarded proofs.
- [Compression](docs/COMPRESSION.md) lists precise hypotheses, Lean theorem names and remaining questions.
- [Infinite paths and block proofs](docs/ESCAPE.md) explains the criterion, left cancellation and the forest family.

The [roadmap](https://spacedust9016.github.io/CFG1/#roadmap) connects these results to the general conjecture. The [earlier linear report](https://spacedust9016.github.io/CFG1/Research.html) remains available as a historical snapshot.

## Verify locally

Use Lean **4.19.0** and Python **3.10+**. Both use their standard libraries.

```sh
git clone https://github.com/Spacedust9016/CFG1.git
cd CFG1
python verify.py
```

If Lean is outside your PATH, run `python verify.py --lean /path/to/lean`. The [verifier](verify.py) compiles all **59 Lean modules** in a temporary directory and runs **four Python test suites**. The [experiments](experiments/) illustrate the algorithms. The proofs live in [lean/](lean/).

For offline reading, open [docs/index.html](docs/index.html) in a browser. The diagrams and interactive examples are embedded in the file.
