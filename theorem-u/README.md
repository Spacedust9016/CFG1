# DeepSeek Theorem U in Lean 4

For every n ≥ 2, the least uniform distinguishing length for pairs of unambiguous unary context-free grammars with at most n nonterminals **each** is **3 · 2^(n−2)**. The cutoff includes its endpoint and comparison begins at length zero.

[UnarySharp.lean](UnarySharp.lean) contains the main proof `theorem_U`, the minimality equivalence `optimal`, and the language-equivalence test `word_cutoff` on lists over a singleton alphabet. [Audit.lean](Audit.lean) restates both halves with the definitions expanded and checks boundary cases.

## Scope

The [grammar model](UnarySharp/Grammar.lean) allows rules A → a, A → B and A → BC. Productions are sets. A rank decreasing along unit edges certifies acyclicity. Unit steps are visible in parse trees. The start symbol can appear on a right-hand side. A separate start flag controls acceptance of the empty word. Unambiguity requires at most one parse tree for each length at the start. No reduction or productivity hypothesis is required. The result concerns the unary alphabet only.

## Proof guide

1. [Grammar](UnarySharp/Grammar.lean) uses repeated variables on a parse path to obtain arithmetic progressions of lengths. Two children that both contain such progressions would give two parses of a common length. For the remaining bounded trees, it proves an exponential bound by counting available variables.
2. [Recurrence](UnarySharp/Recurrence.lean) decomposes long parses using a bounded sibling. Unambiguity makes the alternatives disjoint, so their membership bits combine by XOR. This gives a finite list of streams whose span is closed under shifting.
3. [Streams](UnarySharp/Streams.lean) proves that any nonzero stream in such a span has its first true bit before the number of generators. [Upper](UnarySharp/Upper.lean) combines the two grammars. Writing B = 2^(n−2), each grammar needs a prefix of length c and d generators with c + d ≤ 2B and d ≤ B. Taking the longer prefix and both generator lists costs at most 3B.
4. [Examples](UnarySharp/Examples.lean) constructs two unambiguous grammars with exactly n variables. A doubling chain produces a block T of length B. Both have S → TT, and only the second has S → ST. The first accepts only length 2B, the second accepts every multiple of B starting at 2B. Their first difference is exactly 3B.

## Attribution and related work

DeepSeek supplied the upper-bound argument using generating functions. Astra supplied the matching family of grammars and formalized both directions in Lean using the stream recurrence above.

[Huynh, Proposition 4.6](https://doi.org/10.1016/0304-3975(84)90092-6) gives a distinguishing-length bound for unary grammars in terms of input size. [Kopczyński, Theorem 3.2](https://lmcs.episciences.org/875/pdf#page=13) gives a comparison window for commutative grammars over a fixed alphabet. Theorem U determines the least uniform cutoff for the model above, counting nonterminals per grammar.

## Reproduce

With Python 3.9+, elan and the pinned Lean 4.37.0 distribution including Nanoda installed, run from this directory

```sh
python verify.py
```

The script copies only sources and build configuration to a fresh directory and writes [verification.log](verification.log) here. It builds with no external packages, replays all six modules with Lean's kernel, runs the audit at trust level zero, then exports the three main results with their dependencies. Lean and the independent Nanoda checker both check this export. Nanoda rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. Its declaration count includes imported dependencies. The optional Lean4Lean executable could not read this build's object file headers and is not part of this verification.

For just the Lean checks, use

```sh
lake build
lake env leanchecker -v UnarySharp
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```
