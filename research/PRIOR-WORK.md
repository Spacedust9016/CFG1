# What was known, and what CFG1 adds

[Project overview](../README.md) · [Infinite unary proof](INFINITE-UNARY.md) · [Two-letter results](BINARY.md)

A **distinguishing word** belongs to exactly one of the two languages. CFG1 asks for the greatest possible length of a shortest distinguishing word, with a separate budget of n nonterminals for each grammar. The [grammar conventions](../theorem-u/README.md#scope) matter. A production that can write a long terminal string directly would change the problem. So would charging for every production instead of every nonterminal.

## Earlier results

| Source | What it supplies | Question left for this project |
|---|---|---|
| [Baron and Kuich, 1981, Theorem 1](https://doi.org/10.1016/S0019-9958(81)90634-3) | Linear systems on grammar components and rational generating functions. | How tightly can we bound the degrees using the available nonterminals? |
| [Huynh, 1984, Propositions 2.2 and 4.6](https://doi.org/10.1016/0304-3975(84)90092-6) | Doubling constructions and a unary inequivalence witness bound of two raised to a polynomial in encoded input size. | What is the least sufficient endpoint in the unambiguous subclass? |
| [Kopczyński, 2015, Theorem 3.2](https://lmcs.episciences.org/875/pdf#page=13) | An exponential comparison window for commutative grammars over a fixed alphabet. For one letter, counting letters retains all word information. | What is the sharp constant? How does requiring two infinite languages affect it? |
| [Clemente, 2020, p. 12](https://arxiv.org/pdf/2008.04667#page=12) | An unambiguous finite language with an exponentially late first missing word. | Can two infinite languages agree equally long with the same variable budget? |
| [Makarov, 2022, Definition 1](https://arxiv.org/pdf/2212.03786#page=3) and [length-slice algorithm](https://arxiv.org/pdf/2212.03861#page=1) | A first-difference formulation and a method for comparing words at a supplied length. | Which lengths suffice for every pair of a given size? |
| [Balaji et al., 2023, Proposition 19 and Corollary 20](https://arxiv.org/pdf/2304.14145#page=9) | Bounds on the first nonzero coefficient of algebraic series. | What additional restrictions does unambiguity impose on the top-degree terms? |

These results establish a history of exponential bounds, doubling constructions and series methods. Our literature search covered web and scholarly indexes, related papers and citations. We found no earlier statement of the exact cutoffs reported here under the same rules. Some older sources were available only through abstracts. Historical priority remains unconfirmed. We welcome references to earlier equivalent formulations, including results phrased as initial agreement lengths.

## Finite baseline

In a trimmed grammar generating a finite language, no productive dependency cycle is possible after acyclic unit steps are eliminated. Repeating a cycle would add a positive number of letters each time. A binary parse path therefore uses at most n nonterminals. The tree has at most 2<sup>n−1</sup> terminal leaves. This bounds the length of every word, so it bounds the shortest difference of two finite languages.

For equality in this estimate, take A₀ → a followed by Aᵢ → Aᵢ₋₁ Aᵢ₋₁ through i = n−1, using the last variable as start. Compare this singleton with the empty language. The unique word has length 2<sup>n−1</sup>. We use this elementary argument as a baseline.

## From the baseline to the two unary theorems

Write L = 2<sup>n−1</sup>. With a base word of length L and one recursive production, a grammar can append blocks of length L/2. Against the singleton, the first difference is 3L/2. DeepSeek supplied the general upper-bound argument for [Theorem U](../theorem-u/README.md). Astra supplied the example and formalized both directions using binary sequences and a shift-closed space. The [interactive proof guide](https://spacedust9016.github.io/CFG1/theorem-u.html) explains the two approaches.

What if the singleton is forbidden because **both languages must be infinite**? For n ≥ 3, DeepSeek compared two progressions starting at L with steps L/4 and L/2. They diverge at 5L/4. The central step in [Astra’s written argument](INFINITE-UNARY.md#3-cancellation-at-one) is to show why no pair can wait longer. The only possible terms above that threshold either cancel or violate a shared condition on the two denominators. A shorter upper bound is useful here precisely because it is attained.

## Why the binary result needs another argument

The languages containing just `ab` and just `ba` have identical counts at every length. A method that compares only those counts will miss their difference. [DeepSeek’s binary family](BINARY.md#the-construction) makes a similar distinction appear exponentially late using recursive alternatives at different positions. The small-grammar proof preserves the order of letters by combining exact word sets, language equations and finite automata.

## How to assess the evidence

- **Formal result.** Inspect the definitions and [audit](../theorem-u/Audit.lean) before running the proof checker. The formal verification applies to the statements in Lean.
- **Written result.** For the stronger unary cutoff check the two restrictions on high-degree terms, the cancellation step and the example. Numerical agreement alone cannot establish the formula for all n.
- **Computer-assisted result.** For the binary table check search completeness and the certificates for matching prefixes. The code assumes unambiguity only where stated. A grammar surviving a short ambiguity test has no automatic guarantee about longer words.

The model names identify contributions to the investigation. Reproducibility comes from the definitions, derivations and executable checks provided here.
