# The sharp delay for two infinite unary languages

[CFG1](../README.md) / [Theorem U](../theorem-u/README.md) / Infinite languages

**Status · Written proof.** DeepSeek proposed the formula, the extremal pair and the initial degree estimates. Astra supplied the general upper bound in Sections 2–3. This argument is independent of the finite searches. The Lean formalization of Theorem U covers the larger class of all unary pairs and gives its larger cutoff. The refinement below has not been formalized.

**Why the extra hypothesis matters.** The example attaining Theorem U uses one finite language. Requiring both languages to be infinite rules that example out. More importantly, it forces both generating-function denominators to vanish at the same point. That eliminates the terms that could postpone the first difference.

## Statement

Let each grammar have at most $n$ nonterminals and generate an infinite language over a single letter, with at most one parse per word from the start. Use the same normal form as CFG1, with rules $A\to a$, $A\to BC$, acyclic unit steps $A\to B$ and a separate flag for the empty word. Count every nonterminal, including the start, which may appear on the right. There are no internal empty productions. Then the greatest possible length of a shortest distinguishing word among inequivalent pairs is

$$
D_{\infty,\infty}(2)=1,\qquad
D_{\infty,\infty}(n)=5\cdot 2^{n-3}\quad(n\ge 3).
$$

This statement requires **both** languages to be infinite. The unrestricted unary cutoff of Theorem U remains $3\cdot2^{n-2}$.

**Example with four variables.** Each grammar has a chain producing blocks of lengths 1, 2 and 4. Both starts generate a base word of length 8. One can append blocks of length 2, the other blocks of length 4. The sets of lengths begin with 8, 10, 12, … and 8, 12, 16, … respectively. They first disagree at 10. Section 4 gives the general construction.

## 1. Set up the generating functions

Compare the empty-word flags first. We can copy non-unit productions along acyclic unit paths, remove duplicates and trim to useful variables. Each new parse lifts to an old one by choosing fixed paths, and contraction recovers the new parse. This preserves unambiguity and uses no additional variables. Each useful variable is itself unambiguous because it occurs in a successful start context.

For $n\ge3$ put $L=2^{n-1}$ and $T=5L/4$. In one grammar let $r$ be the number of infinite variables and $f$ the number of finite ones. A useful binary rule cannot have two infinite children. Indeed each infinite child has an arithmetic progression of lengths by pumping a repeated variable in a sufficiently tall tree. For steps $p,q>0$, adding $pq$ on the left or the right gives distinct parses of the same unary word. The start is infinite, and a parse of length at least two has a binary split with a finite child. Hence $r,f\ge1$ and $r+f\le n$.

The finite variables depend only on finite variables and form a directed acyclic graph. A productive cycle would pump a positive length. Ordered with children first, their maximum lengths at positions $i=1,\ldots,f$ are at most $2^{i-1}$. Write $M=2^{f-1}\le L/2^r$.

Use ordinary integer generating series for positive lengths. Unambiguity makes their coefficients zero or one. For the column $X$ of infinite series, collect rules having no infinite child in $B$, and the finite sibling series for rules with one infinite child in $C$. Thus

$$
 X=B+CX,\qquad \deg B_i\le2M,\quad
 \deg C_{ij}\le M,\quad C(0)=0 .
$$

Use Cramer’s rule throughout, retaining common factors in the determinants. The start series is $P/Q$ with $Q=\det(I-C)$, $Q(0)=1$, and

$$
 \deg P\le(r+1)M,\qquad \deg Q\le rM.
$$

One numerator column uses $B$, the others use $I-C$. In particular $\deg P\le L,\ \deg Q\le L/2$. Also **$Q(1)=0$**. The start has infinitely many coefficients equal to one, so its value tends to infinity as a real argument increases to 1 from below. A nonzero denominator at 1 would make the quotient bounded.

## 2. Two restrictions on high-degree terms

### A. Above $3L/4$, only one numerator monomial is possible

For $r\ge2$, $(r+1)/2^r\le3/4$. Thus a higher term requires $r=1$, and $f=n-1$ since otherwise $2M\le L/2$. Here $P=B_S$ is the base polynomial of the sole infinite variable, the start.

The last finite variable has maximum length at most $M=L/2$, and every earlier one at most $M/2$. A base term above $3L/4=3M/2$ therefore uses two copies of the last finite variable. Its maximum length must exceed $3M/4$. At each position $i\ge3$, attaining more than three quarters of $2^{i-1}$ forces a maximizing rule to use the previous variable twice. Otherwise the sum is at most $2^{i-2}+2^{i-3}$. The same strict inequality then applies at the preceding position. At position 2 the only binary possibility is two copies of position 1. The chain consequently attains the full length $M$.

Each finite variable is doubled by its parent, including the top one doubled by the start. Two distinct lengths at a doubled variable would give two ordered splits of the same unary word. Thus the finite variables have singleton lengths $1,2,4,\ldots,M$. The high base term is precisely $z^L$, with coefficient one. In this case the only possible degree of a denominator term above $L/4=M/2$ is **$M=L/2$**, since $Q=1-C_{SS}$ and each sibling has one of these power-of-two lengths.

### B. Above $L/4$, at most one denominator term survives

For $r\ge4$, $r/2^r\le1/4$ so there is nothing to show. For $r=1,2,3$ we have $(r-1)M\le L/4$. Any determinant term of higher degree must therefore use an entry of $C$ in every row. Its permutation gives disjoint directed cycles covering every infinite variable, including the start.

Here the dependency edges are directed from parent to infinite child. Every infinite variable is reachable from the start by such edges, since a finite variable cannot reach an infinite one. Two disjoint cycles of the cover are impossible. Along a path from the start cycle to another cycle, fix side trees, an exit from the first cycle, an entrance to the second and a terminating derivation. Inserting extra turns before the exit or after the entrance, in numbers equal to the opposite cycle’s positive yield, adds the same length. The two trees differ at the exit. This violates unambiguity.

Hence the cover is one cycle visiting every vertex. There cannot be an alternative outgoing edge, rule or sibling tree at any vertex. An alternative and the corresponding chosen edge would each give a first-return walk to that vertex by following the covering cycle back. Traversing the two walks in opposite orders and then terminating gives distinct trees with identical total length. So the entire matrix consists of one cycle with monomial entries of coefficient one. Therefore $Q=1-z^q$, with $q$ the sum of the side lengths. The sign is negative because a cycle of length $r$ has sign $(-1)^{r-1}$ and the selected entries of $-C$ add a factor of $(-1)^r$. This proves B.

## 3. Cancellation at one

For two grammars put

$$
 R=P_1Q_2-P_2Q_1 .
$$

If the languages agree through $T$, the polynomial $R$ vanishes in all degrees through $T$, since the product of denominators has constant coefficient one. A term of either product above $T$ must use **both** a numerator degree above $3L/4$ and a denominator degree above $L/4$, by the universal degree bounds.

By A and B, the entire part of $P_iQ_j$ above $T$ is either zero or a single term $-z^{L+q_j}$. If exactly one product contributes, $R(1)$ is $1$ or $-1$. This is impossible since $Q_1(1)=Q_2(1)=0$.

If both contribute, both numerators have the high term. By the last conclusion of A, each high denominator degree must equal $L/2$. The two terms cancel identically. Thus in all possible cases $R=0$. The two series, hence the unary languages, coincide. This proves the upper bound.

## 4. Sharpness and the small case

For $n\ge3$, use $n-1$ finite variables $A_0\to a,\ A_i\to A_{i-1}A_{i-1}$ through $A_{n-2}$. Both starts have $S\to A_{n-2}A_{n-2}$. Add $S\to SA_{n-3}$ to the first grammar and $S\to SA_{n-2}$ to the second. Their length sets are

$$
 L+(L/4)\mathbb{N}_0,\qquad L+(L/2)\mathbb{N}_0 .
$$

Every variable in the chain has a unique parse. The total length determines the number of recursive steps at the start, so both grammars are unambiguous and infinite. The two infinite languages first differ at $L+L/4=T$.

For $n=2$, the only infinite positive unary languages possible are all lengths starting at 1 or all lengths starting at 2. Indeed there is one terminal variable of length 1 and one recursive start with unit increment. Its base must be either length 1 or 2, since using both creates ambiguity. The two possibilities attain delay 1. A different empty-word flag only lowers the delay.

## Checking the examples

Run `python research/examples.py` from the repository root. It computes exact word sets and checks for duplicate parses on a finite range for each displayed family. The upper bound for arbitrary sizes follows from Sections 1–3.

[Prior work and scope](PRIOR-WORK.md) · [What changes with two letters](BINARY.md)
