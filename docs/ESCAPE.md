# Can a true identity keep producing new obligations?

**The universal compression conjecture is still open here.** The results below characterize failure for an arbitrary grammar and establish compression for several families of unbounded size. The statements concern parity of parse counts. Language equality follows when both starts are unambiguous.

## A path that looks dangerous

Take two copies of the rules for a tree.

```text
X → b | a X X
Y → b | a Y Y
```

The comparison starts at $P_0=X+Y$. Each input letter acts by the left derivative, which rewrites the first symbol of every stack and adds the results by XOR. Along the infinite input $aaa…$ the successive comparisons are

$$X+Y,\quad X^2+Y^2,\quad X^3+Y^3,\quad \ldots$$

Every one of these polynomials is different. Their stacks grow forever. Yet after the first step we can use the original comparison as a fact. The identity

$$X^2+Y^2=X(X+Y)+(X+Y)Y$$

works because both copies of $XY$ cancel. The same telescoping works for every higher power. Measuring raw stack length misses this reduction.

## An exact criterion for a counterexample

Work in the augmented grammar of [BASIS.md](BASIS.md), with a literal helper for each input letter. Fix **any** stack polynomial $P_0$. An infinite input chooses letters $a_n$ and hence residuals $P_{n+1}=D_{a_n}P_n$. At step $n$, the facts $F_n$ contain the defining equations and all of $P_0,\ldots,P_{n-1}$. There is no permission to assume $P_n$ itself for free.

Call a path *escaping* if for every degree bound $d$ there is a time after which **no** polynomial $Q$ of degree at most $d$ has a finite guarded proof of $P_n+Q$ from $F_n$. Degree measures the longest stack in $Q$. The number of terms in $Q$ is unrestricted.

[Escape.failure_iff](../lean/Escape.lean#L201) proves the following equivalence.

> Compression fails for $P_0$ if and only if $P_0$ vanishes on all words and there exists an escaping path from $P_0$.

The vanishing requirement is essential. An unequal pair already has a finite distinguishing word. The path condition itself still quantifies over all finite proofs and arbitrarily late positions. This is a mathematical characterization, with no algorithm for deciding whether such a path exists.

### Why a failed proof gives a path

1. Suppose a vanishing row has no guarded proof using the current facts. If every immediate derivative had a proof using the row as one extra fact, we could join those finitely many proofs. Expanding the parent prefixes each derivative with its input letter. That letter guards the return to the parent. [Escape.assemble](../lean/Escape.lean) checks this substitution.
2. Some letter must therefore lead to another unproved row even after saving the parent. Repeating this choice constructs an infinite path. Every residual still vanishes.
3. For fixed $d$ there are only finitely many distinct polynomials up to XOR cancellation on stacks of length at most $d$. If $P_n+Q$ has a proof, the next step gets $P_n$ as a fact and thus gets a proof of $Q$ forever. The same $Q$ cannot recur as a reduction at a later step, since then the later residual would already have a proof. The Lean proof takes a common stabilization time for the finite list of candidates.

For the converse, a guarded proof for the root gives a guarded proof for every derivative, as shown below. Taking $Q=0$ then rules out escape.

**A usable sufficient condition.** [Escape.recurrent](../lean/Escape.lean#L238) uses only ordinary ideal membership. Suppose each infinite input has some bound $d$ for which the residual reduces to degree at most $d$ at arbitrarily late times, using polynomial contexts of its earlier residuals and the equations. Then compression holds. The bound may vary by input. The gaps between returns may be unbounded. We have not proved this condition necessary.

## Why differentiation preserves proofs

A guarded call can be protected solely by a suffix. Differentiating can also consume the only symbol of a left guard. The [correction theorem](../lean/Delay.lean#L230) handles both cases.

For a finite family $W$ containing the query, let $(W)$ denote its ordinary two-sided ideal. A finite guarded proof exists exactly when we can choose such a family and, for each $P_i$ in it, choose a correction

$$C_i=\sum_j P_{k_j}r_j,\qquad |r_j|>0,$$

so that $P_i+C_i$ has zero constant coefficient and **every** letter derivative of $P_i+C_i$ belongs to $(W)$. The same correction must work for every letter. The family may include the defining equations.

Move the right-only calls to the left to get the correction. The other calls retain their claim as a factor after differentiation. The defining equations have formally zero derivatives in the augmented grammar. Conversely, expand each corrected row by its first letter. Each derivative proof now has a left guard and each correction already has a right guard.

Because each row has zero constant coefficient, $D_a(P_jr)=(D_aP_j)r$. Adjoining one derivative per row for a chosen letter therefore preserves the guards. [DerivativeGuard.lean](../lean/DerivativeGuard.lean) also proves **left cancellation of certificates**. Given a proof for $UV$ and a word with nonzero coefficient in $U$, take derivatives until the left factor has constant term one. Write that factor as $1+R$ with $R$ proper. A proof of $(1+R)V$ can now prove $V$ by a guarded call on $RV$. No general right cancellation theorem is assumed.

## A positive result with many competing branches

[Block.lean](../lean/Block.lean) uses two ways of reading a comparison. The original grammar $G$ reads terminals. A second grammar $H$ reads blocks $B_i$, each a polynomial of nonempty stacks of $G$. For every variable $X$, require the semantic identity

$$X=\sum_i B_i H(X,i).$$

A block can represent arbitrarily complicated recursive behaviour. Suppose each stack in $H(X,i)$ has at most one symbol. Suppose also that the block series are right-linearly independent, meaning that $\sum_i B_i F_i=0$ forces each series $F_i=0$. Then [linear_window](../lean/Separate.lean) proves compression for all stack comparisons.

* A vanishing comparison splits into vanishing block derivatives by independence. Reading a block never increases the stack length in $H$.
* The proposed identities for the blocks themselves still need proofs. Take all their ordinary letter derivatives in $G$. This gives a finite list of extra obligations.
* Choose a degree bound covering that list and the query. All true polynomials within the bound form a finite set after duplicate cancellation. Their block steps stay inside the bound. An ordinary letter guards each use of a boundary derivative, and a nonempty block guards each block derivative. [ReplayGuard.lean](../lean/ReplayGuard.lean) checks the simultaneous substitutions.

The more general [window theorem](../lean/Block.lean) even allows different block grammars for different rows, subject to its common degree bound. The finite set used in the existence proof is selected by semantic truth. The executable proof search only needs the existence theorem.

### Finding the blocks

For a word $w$ to be a clear observation, no proper prefix of $w$ may have nonzero coefficient in any of the tested heads. Suppose every nonzero XOR of head series is detected by at least one clear observation. In a competing sum $\sum_i B_i F_i=0$, take a shortest tail $t$ on which the coefficients $F_i(t)$ are not all zero. Choose a clear observation $w$ for that combination. In the coefficient at $wt$, earlier splits vanish by clearness and later splits vanish by minimality. The split at $w$ contributes one, a contradiction. [Separate.lean](../lean/Separate.lean) checks this argument.

The original variables need not be independent. If every **live** XOR of singleton variables is detected on some clear observation, [Interpolate.lean](../lean/Interpolate.lean) constructs a dual basis by Gaussian elimination. Identical variables and more general linear dependencies are allowed.

One direct application is [Synchronous.lean](../lean/Synchronous.lean). When each letter fixes the number of children, two successful runs starting at the same height cannot finish at different positions of one input prefix. Every supporting word is clear. The number of alternatives and number of variables are unrestricted.

### Where that test fails and blocks still work

[BlockForest.lean](../lean/BlockForest.lean) gives each colour $i$ a tree $T_i$ with a private leaf. All other tree rules may have arbitrary recursive bodies using trees and forests of any colour. A forest satisfies $F_i=T_i+T_iF_i$, inlined into ordinary letter rules.

The combination $F_i+T_i$ is live on two private leaves, but every supporting word has a shorter successful tree prefix. Lean proves the singleton detection hypothesis fails. Reading whole trees as blocks still works. A tree leaves nothing and a forest can either stop or leave one forest. The private leaves separate the blocks. Compression follows for every stack pair.

## Remaining question

Can a vanishing comparison force an escaping path even after all earlier comparisons become available? An unrestricted proof must exclude such paths or construct one with the required lower bounds. A growing stack, a failed block test or a search timeout alone provides no such lower bound.
