# Recursive branching without a fixed subtree

[Guarded proofs](BASIS.md) and [finite compression](COMPRESSION.md) continue the argument below. They establish several cases of the completeness question in Section 3.

**The general equivalence problem is still open in this work.** The results below apply to grammars in Greibach form. They let both children be recursive, use arbitrary stack lengths, and impose no matching convention on the letters.

## Results

| Lean file | Machine-checked result |
|---|---|
| [Branch.lean](../lean/Branch.lean) | `checked_equivalence` proves equality for all words from a finite certificate and two unambiguity promises. |
| [Predict.lean](../lean/Predict.lean) | `predicted` discharges the promises under a sufficient one-more-letter condition. |
| [Trees.lean](../lean/Trees.lean) | `Trees.equivalent` and `Trees.mutant_inequivalent` prove an equality and a counterexample with no assumptions left. |
| [Recover.lean](../lean/Recover.lean) | `criterion` reduces comparison to a finite list of semantic equations in the second grammar, given recovery expressions in the first. |
| [Dual.lean](../lean/Dual.lean) | `decide_recovered` turns that reduction into a terminating decision procedure under two extra checkable hypotheses. |
| [Replay.lean](../lean/Replay.lean) | `Replay.equal`, `Replay.unequal`, and `Replay.witness` verify a mutually recursive example, a changed grammar, and a distinguishing word. |
| [Limit.lean](../lean/Limit.lean) | A counterexample to dropping the independence hypothesis from the replay algorithm. |
| [Search.lean](../lean/Search.lean) | `decideWithBasis` proves termination and correctness under an algebraic finite generation hypothesis. `decideIf` only requires a pair-specific condition. |

### Formal scope

The rule format is $X\to a X_1\ldots X_k$, including $k=0$. Each transition consumes one input letter. A configuration is an ordered stack with the next symbol on the left. The grammar supplies a finite list of possible pushes per variable and letter. Repetitions in a list count as different derivations. Acceptance means that the stack and input both end together. The grammar and alphabet are finite in the search procedures. Conversion from arbitrary CFG syntax to these rules is outside this formalization. A separate empty-word flag can be compared directly when using a nonempty-word normalization.

The natural count in Lean counts leftmost derivations. A grammar is unambiguous at a given start if each word has count at most one. The Boolean evaluator computes the parity of that same count. Hence for promised starts it computes language membership. Auxiliary variables and identity rows need no unambiguity promise.

## 1. Reuse an identity inside a larger parse

Represent a finite xor of stacks by a list $p$. Its coefficient on an input word is the xor of the stacks' parse parities. Think of an identity as a claim that all coefficients vanish. A left derivative $D_a$ reads one letter from the first variable of every stack. It preserves the order of the pending subtrees.

A certificate has rows $p_i$. The first row is the xor of the two queried starts. Every row must vanish on the empty word. For each letter and row, a plan must give an exact formal identity modulo pair cancellation

$$
 D_a p_i=\sum_j u_j p_{k_j} v_j.
$$

Here both $u_j$ and $v_j$ can be nonempty stacks. The checker expands the proposed plan. It never assumes the identities being checked are already true.

The key induction proves that every row, **even with an arbitrary pending suffix**, vanishes on every word of length at most $m$. On an empty stack a derivative could start reading the suffix. That contribution cancels because the row has zero empty-word coefficient. The remaining derivative uses a checked plan on a shorter input. Each left context can either finish and invoke the shorter induction hypothesis or consume another letter. This explains why simultaneous recursion is safe.

### The generated certificate

The first example uses two terminals $a,b$. The four variables satisfy

$$
 X\to aXX\mid b,\quad
 Y\to aZ\mid aT\mid b,\quad
 Z\to bY,\quad T\to aYYY.
$$

A leaf is $b$. An internal node is $a$ followed by its two subtrees. The second grammar predicts whether the first child is a leaf or an internal node. The next letter distinguishes $Z$ and $T$. Their definitions depend on $Y$ again.

[branch.py](../experiments/branch.py) found four rows, writing plus for xor.

$$
 X+Y,\quad XX+T+Z,\quad YY+T+Z,\quad XY+T+Z.
$$

For example, $D_a(XX+T+Z)=XXX+YYY$. The plan writes this as $(XX+T+Z)Y+(YY+T+Z)Y+X(XX+T+Z)+X(XY+T+Z)$. Every other term cancels. Changing $T\to aYYY$ to $T\to aYY$ gives the checked distinguishing word **aabb**.

### How the search works

Fix a maximum stack length $d$ for candidate rows and a total context length $r$. Start with the space of all rows of degree at most $d$ with no empty-stack coefficient. For each iteration, take the subspace of rows whose derivatives all belong to the span of left and right contexts of the previous space, with context length at most $r$. Gaussian elimination over the two-element field computes these preimages. The dimensions can only decrease until stable.

For the example, the dimensions at $d=2,r=1$ are $20,15,14,13,11,9,8,8$. Four rows suffice for the actual proof. The smaller $d=1,r=1$ search returns **unknown**. A failed search never implies inequivalence. The Python search itself is unverified, but [Trees.lean](../lean/Trees.lean) independently checks its complete proof with Lean's kernel. The script [test_branch.py](../experiments/test_branch.py) regenerates that file in memory and checks it matches exactly. Use its `--write` option only to regenerate the example file.

## 2. Recover and replay

For every source variable $i$, provide an expression that reconstructs its series from the start using left derivatives, xor, concatenation and the empty word. The finite check `recoverOK` verifies this symbolically. Evaluate the same expressions on the target start to obtain candidate images $R_i$.

Equal starts force these images to be the correct series because all four expression operations respect equality. Conversely it suffices for the images to agree on the start, to have zero empty-word coefficient and to satisfy the source derivative equations after substituting $R_i$ for each $i$. The induction is on word length regardless of the number of children.

To decide those equations by formal cancellation, the target stack series must be linearly independent. A sufficient finite test uses the matrix whose $(a,j)$ entry is the parity of rules $j\to a$. A left inverse over the two-element field gives each target variable a list of letters whose observations isolate it. For an uncancelled stack of shortest length $k$, apply the corresponding list of probes in each of $k$ positions and xor the answers. Longer stacks cannot finish in $k$ letters. A length-$k$ stack must use leaf rules only. The left inverse isolates the selected stack, contradicting a proposed semantic zero. Thus equality in this subclass reduces to a finite syntactic check.

This is a decision theorem **given recovery expressions and the inverse matrix**, both checked in the example. There is no claim that all grammars have such expressions or that searching for them always terminates.

In [Replay.lean](../lean/Replay.lean), the start $S$ has alternatives $zT$ and $zSS$. The expression $T=D_z S+SS$ recovers a variable by canceling a product of two recursively defined series. Both grammars are verified unambiguous. A one-rule mutation is distinguished by **xzbc**. In [Limit.lean](../lean/Limit.lean), a different equal pair fails the syntactic comparison because the target has $YY=T+Z$ semantically. This directly refutes applying that comparison to arbitrary target grammars.

## 3. The missing theorem

Let $K_G$ contain every stack polynomial with zero parity series. It is a two-sided ideal. The condition `FiniteBasis G` states that finitely many true identities generate all of $K_G$ by xor and left and right stack contexts.

If this holds, every derivative of every generator is itself in the ideal. Appending the requested equality to the generators therefore gives a finite proof whenever the languages are equal. If they differ, some finite word distinguishes them. Lean formalizes a search that increases the bound on both proof descriptions and word lengths and proves termination under this hypothesis. Its exhaustive enumeration is designed for the computability argument. The Gaussian search is the practical alternative.

The weaker pair-specific conjecture is enough. Whenever the two starts have equal series, is there **some finite collection of true identities containing that equality, closed under all letter derivatives up to context and xor**? This is exactly the missing premise of `decideIf`. No argument here proves it for all unambiguous CFGs. Finite stabilization for each fixed degree does not establish a sufficient degree. Noncommutative polynomial ideals do not in general inherit the commutative finite-basis theorem. A counterexample to this conjecture would limit the proof method and would not establish undecidability of grammar equivalence.
