# CFG1 · Grammar equivalence, from unmarked linear rules to sharp unary cutoffs

Two grammars can agree on every short word and still generate different languages. **How can we prove that they agree forever—and, when they differ, how late can the first difference appear?** CFG1 studies these questions for unambiguous context-free grammars, where each word has at most one parse tree from each start.

The project contains both **earlier equivalence procedures** and **new sharp comparison bounds**. It is not only a collection of experiments: several central results are machine-checked Lean theorems.

[Earlier: unmarked linear grammars](#earlier-1-equivalence-of-unmarked-linear-grammars) · [Earlier: three nonterminals](#earlier-2-three-nonterminal-branching-grammars) · [Theorem U](#the-sharp-unary-results) · [Interactive proof](https://spacedust9016.github.io/CFG1/theorem-u.html) · [Prior work](research/PRIOR-WORK.md)

## Research at a glance

| Question | Result | What verifies it? |
|---|---|---|
| Do two unmarked unambiguous **linear** grammars agree? | A finite decision procedure, `checkLinear`, for the formalized rule forms | Lean 4.19 proof of both directions |
| Do two starts in one **three-nonterminal branching** grammar agree? | `decideThree`, backed by a finite guarded certificate for every equal pair | Lean 4.19 proof |
| How late can arbitrary unambiguous **unary** grammars first differ? | Exactly `3 · 2^(n−2)` for `n ≥ 2` nonterminals **per grammar** | **Lean 4.37 + kernel replay + independent Nanoda check** |
| What if **both unary languages are infinite**? | Exactly `5 · 2^(n−3)` for `n ≥ 3`; cutoff 1 at `n = 2` | Complete written proof and executable examples |
| What happens over `{a,b}`? | Exact small-size cutoffs, and an infinite construction delaying a difference until `3 · 2^(n−2) − 1` | Computer-assisted small-size proof; written general construction |

**The general equivalence problem for arbitrary unambiguous context-free grammars is not solved here.** Nor does this work settle equivalence for arbitrary branching grammars with three nonterminals in each of two separate grammars. Preprocessing outside the explicitly formalized syntax, a practical implementation of every enormous theoretical cutoff, and a proof of universal guarded compression remain separate tasks.

> **Novelty and priority.** The sharp bounds and restricted decision results are research contributions whose exact formulations may be new. The literature surveyed so far does not establish worldwide priority. Earlier exponential bounds, rational-series methods and doubling constructions are known; see [what was already known](research/PRIOR-WORK.md) and the [linear history](docs/LINEAR.md#historical-context). “New” here means a contribution of this investigation, not a certified claim of being first in the world.

## Earlier 1: equivalence of unmarked linear grammars

This earlier result deserves equal billing with the newer unary theorem: it concerns **ordinary words**, with no delimiter revealing the middle of a derivation.

A marked comparison would get even this simple example wrong:

```text
S → aT       R → Ub
T → b        U → a
```

Both starts generate exactly `ab`. But if `#` marks the contribution of the terminal-only rule, the marked words are `a#b` and `#ab`. They differ even though the original languages are equal.

The theorem [`checkLinear_correct`](lean/GeneralLinear.lean#L164) does **not** insert that marker. It proves, under the stated unambiguity hypotheses,

```text
checkLinear(G, alphabet, i, j) = true
    ↔  for every word w: w ∈ Lᵢ ↔ w ∈ Lⱼ.
```

The formalized rules are `X → u`, `X → aYv`, and `X → Yv` with nonempty `v`. A step emits at least one terminal. The proof uses noncommutative Boolean series, letter derivatives, elimination of one series variable, and a finite list of residual tests to obtain an exhaustive finite search. The resulting theoretical bound is deliberately very conservative; the correctness theorem is more important than that bound's practical size.

[Read the proof and assumptions](docs/LINEAR.md#precise-theorem). Conversion from arbitrary linear syntax is explained there as a separate written preprocessing argument, not claimed as part of the Lean proof. This distinction matters when comparing the result with earlier marked-linear and formal-series work.

## Earlier 2: three-nonterminal branching grammars

The theorem [`three_compression`](lean/Three.lean#L85) addresses one joint grammar with exactly three nonterminals and two start symbols. Every rule reads one letter and leaves a stack of zero or more nonterminals, so this goes beyond linear recursion.

For example, the branching grammar

```text
X → c | aXZ
Y → c | aYZ
Z → b
```

uses three nonterminals in total. The two starts generate the same language, `{a^k c b^k | k ≥ 0}`, with two independently defined recursive spines sharing `Z`. The point is not this particular equality: it illustrates the permitted rule format—even rules that leave several variables—and the shared-variable scope of the general theorem.

Under unambiguity, [`decideThree`](lean/Three.lean#L108) decides language equivalence. It searches simultaneously for a finite guarded proof and a distinguishing word. The compression theorem ensures that a finite proof exists whenever the starts are equal; it does not require the user to know the answer beforehand.

The proof idea is substantive: if the starts agree, one can eliminate one distinguished variable in terms of the others. A two-generator parity argument then bounds the algebraic facts needed for a certificate. “Guarded” means recursive claims are reused only where consumed input justifies the recursion.

This is **three nonterminals shared by both starts**, not three per grammar. [Explore the general branching framework](docs/BRANCHING.md), including additional finite-certificate families. The later [escape theorem](docs/ESCAPE.md) characterizes failure of universal guarded compression through an escaping path; the unrestricted question remains open.

## The sharp unary results

### One concrete comparison

On the alphabet `{a}`, a language is determined by its accepted lengths. Give each grammar four nonterminals, including its start. A doubling chain makes blocks of lengths 1, 2 and 4; each start creates a base word of length 8.

| Assumptions | First language accepts | Second language accepts | First difference |
|---|---|---|---:|
| One language may be finite | 8 only | 8, 12, 16, 20, … | **12** |
| Both languages must be infinite | 8, 10, 12, 14, … | 8, 12, 16, 20, … | **10** |

These examples attain exactly the bounds below. Agreement on shorter lengths is evidence, not a proof; the theorems supply the stopping point.

### Exact cutoffs

A **cutoff** is the least length through which agreement guarantees equivalence. The endpoint is included, and the empty-word flags are compared first. Each grammar has at most `n` nonterminals and uses the [specified binary rules](theorem-u/README.md#scope).

| One-letter alphabet | Exact cutoff | Evidence |
|---|---:|---|
| Both languages finite | `2^(n−1)` | [Finite tree argument](research/PRIOR-WORK.md#finite-baseline) |
| Both infinite, `n ≥ 3` | **`5 · 2^(n−3)`** | [New written proof](research/INFINITE-UNARY.md) |
| Any pair, `n ≥ 2` — **Theorem U** | **`3 · 2^(n−2)`** | [Lean theorem](theorem-u/UnarySharp.lean#L35) · [Verification log](theorem-u/verification.log) |

For two nonterminals the both-infinite cutoff is 1. “Exact” requires both a universal upper bound and a construction attaining it. These are sufficient word lengths, not claims that an implementation must enumerate every shorter word.

**Evidence levels differ.** Lean and Nanoda checked Theorem U's definitions, upper bound and matching examples. The both-infinite refinement has a written upper-bound proof and executable examples; **its upper bound is not yet Lean-verified**. Finite examples alone cannot prove either general formula.

### How the arguments work

Theorem U's formal proof turns long parses into bounded recurrence equations for membership bits. A nonzero sequence in a finite shift-closed span cannot have its first `true` value arbitrarily late. Combining the two grammars' finite generators yields the precise `3 · 2^(n−2)` window. [Read the proof guide](theorem-u/README.md#proof-guide).

For two infinite languages, the stronger argument uses integer generating functions. Unambiguity prevents two independent infinite branches from pumping the same unary word in two ways. The finite/infinite decomposition supplies degree bounds, while both denominators must vanish at 1. Potential high-degree terms then either violate that condition or cancel. Requiring infinitude is what makes the sharper `5/4` multiplier, relative to `L = 2^(n−1)`, possible.

DeepSeek supplied Theorem U's generating-function upper bound and proposed the both-infinite formula and extremal construction. Astra supplied Theorem U's matching construction and developed the separate stream-based Lean proof, as well as the cancellation argument for the both-infinite upper bound. The formal checker verifies mathematical statements; it does not establish who first proposed an idea.

## What changes with two letters?

Over `{a,b}`, the words `ab` and `ba` have equal length but are different. Counting words by length is therefore insufficient. The [binary investigation](research/BINARY.md) compares exact word sets, language equations and automaton certificates.

| Nonterminals in the two grammars | Any pair | Both infinite |
|---|---:|---:|
| At most 2 vs 2 | 3 | 2 |
| At most 2 vs 3 | 5 | 4 |
| At most 3 vs 3 | 6 | 5 |

This small table is a **computer-assisted proof**, not a Lean formalization. The complete search covers every promised unambiguous input in its size range; finite tests alone do not establish global unambiguity of every retained candidate, so the certificates and coverage argument in the report are essential.

DeepSeek's general two-letter construction provides a **lower bound**, not a matching general upper bound:

```text
there is a pair whose shortest distinguishing word has length

    3 · 2^(n−2) − 1     (n ≥ 3, both languages infinite).
```

At four nonterminals per grammar, the pair agrees through length 10 and first differs at length 11. Its first word consists of two copies of `ba`. One recursive expansion replaces a single terminal by two copies of that word, yielding four distinguishing words of length 11. Each left-only word contains `bb`; each right-only word contains `aa`. [Inspect the rules and uniqueness argument](research/BINARY.md#the-construction).

Whether a later first difference is possible for unrestricted binary pairs of each size remains open here.

## How the research was done, and how to judge it

CFG1 is an AI-assisted research project, not a controlled model contest. Astra developed the earlier linear and branching equivalence proofs and the formal verification work described above. DeepSeek supplied major generating-function arguments and constructions for the later unary and binary work. The public definitions, proofs and tests are the evidence readers should evaluate.

A separate `pi-hunter` / Gemini investigation developed a sparse-polynomial identity for testing a weighted linear relation. That is an algebraic research direction of a different kind, not a claim established by this repository's grammar-equivalence theorems. Its exact scope and priority need a separate assessment.

The repository uses three deliberately distinct evidence labels:

- **Formal theorem:** the checked Lean statement and its hypotheses determine what is proved. Kernel replay and Nanoda add independent checking for Theorem U.
- **Written proof:** a mathematical argument supplied for human review; it is not silently upgraded to “formally verified.”
- **Computer-assisted result:** reproducible enumeration plus an argument for search completeness and certificates; a collection of successful examples by itself would not suffice.

## Reproduce the results

From the repository root, use Python 3.10 or newer with assertions enabled for the research scripts. Both use only the standard library.

```sh
python research/examples.py
python research/check_binary.py
```

The first prints the extremal examples' lengths. The second regenerates the small binary grammars, checks 397 groups of matching word-set prefixes, and prints the rows `(3, 5, 6)` and `(2, 4, 5)`. [Read what each check establishes](research/BINARY.md#reproduction).

The two formal projects intentionally use separate pinned Lean versions so that the earlier proofs remain intact:

| Command | Checks |
|---|---|
| `python verify.py --lean /path/to/lean-4.19.0` | All 59 earlier [Lean modules](lean/) and four [Python test suites](experiments/) |
| `python theorem-u/verify.py` | [Theorem U](theorem-u/README.md#reproduce) with Lean 4.37.0, clean build, kernel replay, axiom audit and Nanoda export check |

The latest recorded Theorem U run checked 2,277 exported declarations with Nanoda and no errors, using only Lean's standard `propext`, `Classical.choice` and `Quot.sound` axioms. That count includes dependencies. The earlier 59-module build and the Theorem U project are separate verification runs; neither result should be generalized beyond its stated grammar model.

## Where to read next

[Illustrated research history](https://spacedust9016.github.io/CFG1/) · [Plain-language introduction](https://spacedust9016.github.io/CFG1/intro.html) · [Interactive Theorem U guide](https://spacedust9016.github.io/CFG1/theorem-u.html) · [Infinite-unary proof](research/INFINITE-UNARY.md) · [Binary proof and code](research/BINARY.md) · [Known predecessors](research/PRIOR-WORK.md)
