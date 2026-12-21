# When does a grammar identity have a finite guarded proof?

[Infinite paths and block proofs](ESCAPE.md) gives an exact criterion for failure and further positive cases for grammars of arbitrary size.

**The universal implication is still unresolved here.** The Lean developments below prove it for several classes, including every comparison of two single start variables in a joint grammar with **three nonterminals total** and any finite alphabet. No restriction on branching, productivity or shared first letters is needed for this result.

## Scope and results

The rule format is $X\to a\,s$, where $a$ is a terminal and $s$ is any finite ordered stack of nonterminals. Both starts are in the same grammar. Disjoint unions count the nonterminals from both sides. A stack polynomial is a finite XOR of stacks. Its value on an input word is the parity of the total number of parses. Under the unambiguity promise on each queried start, equality of parity series is equivalent to equality of languages.

The definitions in [BASIS.md](BASIS.md) are unchanged. A guarded proof checks finitely many polynomial identities. Each recursive call to a claim adds at least one stack symbol on the left or the right. The goal is to prove that every difference of equal parity series has such a finite proof. For the formal question about a given pair, see `Branch.Adic.Compressible` in [GuardSearch.lean](../lean/GuardSearch.lean).

| Hypotheses | Verified conclusion | Lean theorem |
|---|---|---|
| Any two nonterminals, any alphabet and any two stacks | All polynomial identities have a finite generating basis. Every true stack comparison compresses. | [Two.binary_basis and Two.binary_compression](../lean/Three.lean) |
| Three nonterminals in total, two single-variable starts | Every true comparison compresses. A decision procedure follows given unambiguity. | [Two.three_compression and Two.decideThree](../lean/Three.lean) |
| One variable compared with a stack over the other two | Every true comparison compresses. | [Two.eliminate_one](../lean/Three.lean) |
| Any number of variables, all represented by polynomials in two proper generators from the grammar | A finite basis exists for the entire parity kernel. | [Two.basis](../lean/Generated.lean) |
| Two target symbols closed under their rules, all other variables recoverable from the source start | Every true comparison compresses. | [Two.recovery_compression](../lean/RecoveredTwo.lean) |
| Pairwise commuting variable series, including every one-letter grammar | A finite basis exists, even with arbitrary ambiguity for parity comparisons. | [commuting_basis and unary_compression](../lean/Commuting.lean) |
| A finite splitting family of $m$ factors covering the two stacks | A guarded proof with at most $m^2+m+1$ rows for every true comparison | [Factor.bounded_guard](../lean/Compression.lean) |
| At most one push per variable and terminal, or the more general finite XOR test succeeds | Compression for all stack comparisons | [Factor.simple_compress](../lean/Probes.lean) and [Factor.checked_compression](../lean/ProbeCheck.lean) |

These bounds concern the specified proof format. Language equivalence for simple deterministic grammars already has a classical [bisimulation and factorization approach](https://ii.uni.wroc.pl/~aje/mgr/6.pdf#page=15).

## Why three nonterminals work

Suppose the grammar has variables $X,Y,Z$ and the question is whether $X$ equals $Y$. To prove compression we can assume equality. Every variable then denotes a polynomial in just $Y,Z$. In fact, each denotes a single generator. This use of equality is legitimate because the proof is of the form “if the starts agree, then a finite certificate exists.” The executable search is never given the answer.

Two generators give an algebraic dichotomy.

### Commuting series

For commuting series, finite generation follows from [Hilbert’s basis theorem](https://people.csail.mit.edu/madhu/FT05/scribe/lect18.pdf#page=2) in the commutative polynomial ring. Lifting the generators back to ordered stacks adds the commutation relations. The Lean development proves the needed special case directly using Dickson’s lemma.

If the two series commute, so do all polynomials in them. Adjacent swaps of stack symbols are then true identities. There are finitely many swaps, and a context on each side lets them implement any permutation.

[Leading.lean](../lean/Leading.lean) proves a general reduction criterion. Choose a well-founded comparison of stacks preserved by contexts. Tied stacks must be identifiable using a fixed finite set of equations. Call a stack a leading stack if its value equals a sum of strictly smaller stacks. It suffices to cover all leading stacks by contexts of a finite set of leading stacks, up to ties. For each selected stack, choose one such expression in smaller stacks. A hypothetical missed identity can first be stripped of tied pairs. Reducing its least possible leading term would then give a missed identity with a smaller leading term, a contradiction.

[Dickson.lean](../lean/Dickson.lean) orders stacks lexicographically by their counts of each variable. Ties are permutations. It proves the required finite covering directly. Given one count vector, any vector failing to dominate it has a smaller value on at least one coordinate. This creates finitely many slices on which a coordinate is fixed. Induction on the number of remaining coordinates gives finite covering. Adding a missing multiset and using swaps realizes the corresponding stack contexts.

[Commuting.lean](../lean/Commuting.lean) also proves directly that series in one letter commute. Its finite-basis theorem therefore applies to all unary grammars in this rule format.

### Noncommuting series

The argument follows [P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, Proposition 6.7.3, pp. 375–376](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnfr.pdf#page=399). The Lean proof establishes the needed finite-polynomial independence statement directly over the two-element field.

1. [Cancel.lean](../lean/Cancel.lean) proves cancellation on both sides by using shortest supporting words. [Division.lean](../lean/Division.lean) constructs a solution of $B Z=A$ whenever $B$ has constant coefficient one. Its successive approximations stabilize coefficient by coefficient.
2. Suppose $X F=Y H$ with $F$ nonzero, and the shortest supporting word of $Y$ is no longer than that of $X$. Strip a shortest supporting word of $Y$ from the equality. All earlier contributions vanish. The new coefficient of $H$ has constant coefficient one, so division and cancellation give $X=Y Z$.
3. In characteristic two the commutator is $XY+YX=Y(ZY+YZ)$. Since $Y$ is proper, any word witnessing noncommutation yields a strictly shorter one for $Z,Y$. Removing the constant coefficient of $Z$ preserves the commutator. [FreePair.lean](../lean/FreePair.lean) uses this as its induction.
4. [FreeChange.lean](../lean/FreeChange.lean) proves that replacing $X$ by $Y Z'$ or $Y Z'+Y$, with $Z'$ the proper part of $Z$, preserves polynomial independence in the required direction. Each word has a unique longest encoding. Picking a maximum encoded length among uncancelled words detects a nonzero coefficient.
5. If no such right dependence exists, splitting a vanishing polynomial by its first generator forces both tail polynomials to vanish. Induction on polynomial degree finishes the proof.

Thus noncommuting generators have no nontrivial polynomial identity. For a larger grammar, [Generated.lean](../lean/Generated.lean) uses one defining row per variable expressing it in the two generators. Substitution reduces every true identity to formal XOR cancellation. Both generators must be expressible **inside the grammar**. An embedding into an unrelated free algebra alone would leave a gap.

[RecoveredTwo.lean](../lean/RecoveredTwo.lean) applies this argument to a closed two-symbol target. A recovery expression can use the source start, the empty word, XOR, concatenation and derivatives. When the starts agree, replaying the expression on the target represents the same variable using only the target symbols. This permits arbitrarily many recoverable variables on the source side. It does not assume the target series are independent.

## Another route through factorization

The factor argument works with arbitrarily many **proper** factors, each a stack polynomial whose empty-word coefficient is zero. A comparison can consist of products of those factors, or zero. The splitting hypothesis in [Pieces.lean](../lean/Pieces.lean) requires that each pair of head derivatives can be expressed as a sum of paired products. Whenever the original heads agree after appending two tails, each paired product must agree with those same tails.

Follow any accepted word. At each derivative step at least one of the split comparisons contributes to its coefficient. Continue that comparison until one head has been consumed. The two original tails then agree up to a product of factors on one side. Right cancellation proves this product is a quotient of the original heads. Left cancellation permits replacing it by any chosen quotient for that ordered pair.

[Factors.lean](../lean/Factors.lean) shows that one quotient per ordered pair, plus one slot for each potentially zero factor, suffices to derive every true comparison between products. Unused slots may be filled with zero identities. [Compression.lean](../lean/Compression.lean) closes all the derivative obligations and [Bridge.lean](../lean/Bridge.lean) transfers the certificate to guarded form, retaining the same rows after relabeling. The bound counts rows only. Lengths of quotient expressions are not bounded by it.

[Probes.lean](../lean/Probes.lean) supplies a sufficient condition for splitting. Take finite XORs of letter derivatives, chosen jointly for two current heads. Each probe must leave one product or zero on each side. The probes must reconstruct the original letter observations. [ProbeCheck.lean](../lean/ProbeCheck.lean) implements a finite verifier for individual-symbol factors.

In [ProbeExample.lean](../lean/ProbeExample.lean), both starts have two recursive alternatives on the same input letter. XOR with the second letter removes the shared alternative. The test with no change of letters fails. The new test succeeds for every stack pair in both versions of the grammar. Lean also directly verifies a three-row guarded proof of the example equality, proves unambiguity, and refutes a mutation with the word encoded by `[1,4,2]`.

## What failed, and what remains

[FactorLimit.lean](../lean/FactorLimit.lean) rules out making the factor argument universal by simply enlarging the proper family. In the [forest example](../lean/Forest.lean), $X$ generates a nonempty forest and $T$ generates one tree. The identity $XT=TX$ has a one-row guarded proof. Both variables accept a leaf of length one and they differ on two leaves. If a splitting family covered both individual variables, the quotient argument would imply $X=Q T$ or $T=Q X$ for a product $Q$. An empty product would give $X=T$. A nonempty product of proper factors would make the shortest word too long. This contradiction applies even to infinite proper families. It is a counterexample to that sufficient condition alone.

The two-generator argument has a separate obstruction. With three independent candidate generators, splitting a relation by first symbol may give $X F=Y H+Z K$. The division lemma uses one product on each side. Stripping a prefix of $Y$ can leave a contribution from $Z K$, so it no longer gives the same factorization. The general case still requires a way to compress such competing residuals or a counterexample to compression itself.

## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer. From the repository root run

~~~powershell
.\verify.ps1 -Lean 'C:\path\to\lean.exe'
~~~

The exhaustive Lean decision procedures establish termination under their stated hypotheses. They enumerate very large finite spaces and are intended as computability proofs. The practical Python search in [guard.py](../experiments/guard.py) is bounded and can return unknown.
