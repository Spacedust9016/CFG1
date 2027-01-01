# CFG1 · How long can two grammars agree before they differ?

Two grammars can give the same answer on every short word and still describe different languages. **How far must we check before agreement proves equality?** CFG1 studies this question for unambiguous context-free grammars, where each word has at most one parse tree in each grammar.

[Read the new proof](research/INFINITE-UNARY.md) · [Try an interactive example](https://spacedust9016.github.io/CFG1/theorem-u.html) · [Inspect the Lean theorem](theorem-u/UnarySharp.lean#L35) · [Compare prior work](research/PRIOR-WORK.md)

## The result in one example

Take the one-letter alphabet `{a}`. There is exactly one word of each length, so we can describe a language by listing its accepted lengths. Give each grammar **four nonterminals**, including its start. The first three make blocks of length 1, 2 and 4 by doubling. The start joins two blocks of length 4. What it can append next determines how long two grammars can hide a difference.

| Pair | First language accepts | Second language accepts | First difference |
|---|---|---|---:|
| One language is finite | 8 only | 8, 12, 16, 20, … | **12** |
| Both languages are infinite | 8, 10, 12, 14, … | 8, 12, 16, 20, … | **10** |

Both rows reach the latest possible first difference under their assumptions. In the second row, **agreement through length 9 can mislead you. Agreement through 10 proves equality.**

## What we proved

A **cutoff** is the least length through which agreement guarantees equivalence. It includes the endpoint. For the results below, check the empty word as well. Each grammar has at most *n* nonterminals and uses the [specified binary rules](theorem-u/README.md#scope).

| One-letter alphabet | Exact cutoff | Evidence |
|---|---:|---|
| Both languages finite | 2<sup>n−1</sup> | [Finite tree argument](research/PRIOR-WORK.md#finite-baseline) |
| Both languages infinite, n ≥ 3 | **5 · 2<sup>n−3</sup>** | [New written proof](research/INFINITE-UNARY.md) |
| Any pair, n ≥ 2 | **3 · 2<sup>n−2</sup>** | [Theorem U in Lean](theorem-u/UnarySharp.lean#L35) · [Verification log](theorem-u/verification.log) |

For two nonterminals the both-infinite cutoff is 1. The term *exact* means we give both a universal upper bound and examples attaining it. These are bounds on witness length. A symbolic decision procedure may avoid testing every shorter word.

> **Verification status.** Lean and Nanoda checked Theorem U. The sharper both-infinite result has a mathematical proof and executable examples. Its upper bound has not yet been formalized in Lean.

## What changed from earlier work?

[Huynh (1984)](https://doi.org/10.1016/0304-3975(84)90092-6) gave a bound on unary inequivalence witnesses in terms of encoded input size. [Kopczyński (2015)](https://lmcs.episciences.org/875/pdf#page=13) proved that an exponential comparison window suffices for commutative grammars over a fixed alphabet. [Clemente (2020)](https://arxiv.org/pdf/2008.04667#page=12) showed how a first missing word can occur exponentially late.

CFG1 asks for the **smallest sufficient endpoint for a given number of nonterminals per grammar**. Theorem U answers that question for unary pairs. The refinement determines exactly how much the answer drops when both languages must be infinite. We found no earlier statement of these exact bounds in the [sources reviewed](research/PRIOR-WORK.md). Historical priority remains unconfirmed.

## How we found the sharper bound

1. **Construct a hard pair.** Repeated doubling makes a long word with few rules. DeepSeek gave two infinite grammars with the same initial length and different block sizes. Their first differences at 5, 10 and 20 for three, four and five variables suggested the general formula.
2. **Turn the grammar into equations.** A useful split into two infinite children would let us increase the left or the right child to obtain two parses of the same unary word. Unambiguity rules this out. The remaining equations are linear in the infinite languages’ generating functions.
3. **Use infinitude twice.** Astra’s [upper-bound argument](research/INFINITE-UNARY.md#3-cancellation-at-one) shows that only a very restricted set of high-degree terms could delay a difference. Both denominators vanish at 1. A lone term cannot survive that constraint, and if two survive, they cancel.

The original [discovery account](https://spacedust9016.github.io/CFG1/theorem-u.html#discovery) credits DeepSeek with Theorem U’s generating-function argument and Astra with the matching example and a separate Lean proof using binary sequences. The verification tools check formal statements. Model attribution records how the arguments were developed.

## What changes with two letters?

Over `{a,b}`, the words `ab` and `ba` have the same length. A comparison must preserve the words themselves. Our [computer-assisted proof](research/BINARY.md) compares exact word sets and checks why agreement extends to all lengths.

| Nonterminals in the two grammars | Any pair | Both infinite |
|---|---:|---:|
| At most 2 vs 2 | 3 | 2 |
| At most 2 vs 3 | 5 | 4 |
| At most 3 vs 3 | 6 | 5 |

For larger grammars, [DeepSeek’s two-letter family](research/BINARY.md#the-construction) reaches **3 · 2<sup>n−2</sup> − 1** with both languages infinite. At four variables the pair first differs at 11, beyond the unary maximum of 10. For n ≥ 4 this gives a **lower bound**. Whether every inequivalent pair in this class differs by that length remains open here.

## Other Lean results in this repository

- **[Linear grammars](docs/LINEAR.md#precise-theorem).** The [verified algorithm](lean/GeneralLinear.lean#L164) compares ordinary words without inserting a marker where the two parts of a derivation meet. Its input uses the stated rule forms. The preprocessing argument is written separately.
- **[Two starts in one three-variable grammar](lean/Three.lean#L85).** Each production reads a letter and may leave several variables. The [decision procedure](lean/Three.lean#L108) searches for a finite proof or a distinguishing word. Here the two starts share three variables in total. The binary table above allows three variables in *each* grammar.

The general equivalence problem for arbitrary unambiguous context-free grammars lies outside these results. The [open proof question](docs/ESCAPE.md) describes one direction under investigation.

## Reproduce the results

From the repository root, run these two commands with Python 3.10 or newer. Both use only the standard library. Keep assertions enabled.

```sh
python research/examples.py
python research/check_binary.py
```

The first prints the example lengths. The second regenerates the small binary grammars, checks 397 groups of matching prefixes and prints the two rows of cutoffs as `(3, 5, 6)` and `(2, 4, 5)`. [Read what each check establishes](research/BINARY.md#reproduction).

The formal projects use different Lean versions. Install their pinned toolchains with elan and run each command from the repository root.

| Command | Checks |
|---|---|
| `python theorem-u/verify.py` | [Theorem U](theorem-u/README.md#reproduce) with Lean 4.37.0, kernel replay, axiom audit and Nanoda |
| `python verify.py` | [Linear and branching modules](lean/) with Lean 4.19.0 and four [Python test suites](experiments/). Use `--lean /path/to/lean` for a custom executable. |

[Plain-language introduction](https://spacedust9016.github.io/CFG1/intro.html) · [Illustrated project overview](https://spacedust9016.github.io/CFG1/) · [Theorem U proof guide](https://spacedust9016.github.io/CFG1/theorem-u.html)
