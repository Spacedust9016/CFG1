# Equivalence of unambiguous linear grammars

The [finite compression results](COMPRESSION.md) extend the project to recursive branching.

**Earlier work on mutually recursive branching** is in [RECURSION.md](RECURSION.md). It includes the proof checker, the recover-and-replay decision theorem, an explicit counterexample to dropping a hypothesis, and a conditional search theorem for the full branching rule format.

**Status.** The unrestricted problem for unambiguous context-free grammars is unresolved by this work. The verified result here is a decision procedure for the linear case in the rule form below. The proof does not assume a visible midpoint, equal output lengths, determinism, or a bound on recursion depth.

The [branching extension](BRANCHING.md) adds a generic Lean elimination procedure, an exact comparison theorem for finite summary machines with visible stacks, and an experimental solver for grammars containing balanced-parenthesis blocks.

## Historical context

In *Conjunctive and Boolean grammars* (2013), [Alexander Okhotin reported](https://www.sciencedirect.com/topics/computer-science/equivalence-problem) that the equivalence question was unresolved even for unambiguous linear grammars. The distinction between marked and unmarked input matters. For example, $S → aT, T → b$ and $R → Ub, U → a$ each generate only `ab`. Marking the position just before the terminal-only rule’s output gives `a#b` and `#ab`, respectively. Comparing those marked words would change the answer.

The Lean theorem below compares unmarked words. Its input is already in the stated syntax. Formalizing the preprocessing step would extend the checked argument to the original grammar descriptions.

## Precise theorem

[GeneralLinear.lean](../lean/GeneralLinear.lean) contains `Spine.LinearCFG.checkLinear_correct`. Let a finite alphabet be listed exactly once in `abc`. Take a finite grammar with two start variables $i,j$ and productions of these forms, where $a$ is a letter and $u,v$ are terminal strings.

$$
 X \to u \qquad X \to aYv \qquad X \to Yv \quad (v\ne\epsilon\text{ in the third form}).
$$

Assume that each of the two starts gives at most one derivation per terminal word. The theorem proves

$$
 \mathrm{checkLinear}(G,\mathrm{abc},i,j)=\mathrm{true}
 \quad\Longleftrightarrow\quad
 \forall w,\ w\in L_i\ \leftrightarrow\ w\in L_j .
$$

Here `gen G abc f i` lists all terminal yields using at most $f$ productions, with duplicates retained. Language membership means occurrence at some finite depth. The unambiguity hypothesis means no duplicate in any of those lists. Every recursive rule emits at least one letter. A word of length $l$ therefore needs at most $l+1$ steps. Distinct linear derivations correspond to distinct parse trees, since there is only one nonterminal to expand at each step. The unambiguity promise is an input assumption.

### Relating this to arbitrary linear grammar syntax

This preprocessing argument is on paper, outside the Lean theorem. Rename the two grammars apart, then take their union with the two original start names. Remove useless symbols and rules. An empty start may be kept with no rules. A productive reachable unit cycle would permit two successful parses of the same word under a promised start, so the remaining unit graph is acyclic. Replace each unit path followed by a non-unit rule by its single combined production, retaining path provenance. This preserves derivations by contraction and expansion of unit chains. For $X\to a_1\cdots a_k Yv$ with $k>1$, use fresh intermediate states private to that rule, emitting one left letter per step and saving $v$ for the final step. Constant rules include $\epsilon$. These transformations put every promised linear instance into the displayed form.

## Proof idea

Use a Boolean formal series $X_i(w)$ for the number of parses from $i$ modulo two. Xor is addition and multiplication is concatenation convolution, with **letter order preserved**. Unambiguity turns coefficient equality into language equality. In particular two identical parses would cancel, which is why the promise matters.

Write $D_a X(w)=X(aw)$. For a vector of series $X$ the system records its empty-word coefficients $v$ and its derivatives

$$
 X(\epsilon)=v,\qquad D_a X=T_a(X)+b_a .
$$

The operators have right weights, for instance $T_a(X)_i=\sum_j X_j C_{aij}$. A linear operator here respects xor and sends each branch of an input with zero root to the corresponding branch of the output. This implies causality and the identity

$$
 D_a T(X)= T(D_a X) + D_a T(\mathrm{root}(X(\epsilon))).
$$

The root series is supported on the empty word. The system has a unique solution by induction on word length. Right-only rules supply a multiplier $R$ with zero constant term. After differentiating, one solves $Y=Z+R(Y)$ for $Y=D_a X$. [Feedback.lean](../lean/Feedback.lean) verifies this inverse using recursion on the word length.

### Eliminate one unknown

A test is $P(X)=d$. Initially it asks whether $X_i+X_j=0$. If the operator vanishes identically, only the target needs checking. Otherwise take a shortest word with a nonzero coefficient in any of the right weights of $P$. Strip its letters from the **right**, one at a time, on both sides of the test. At each step all current weights have zero constant coefficient, so stripping commutes with the unknown left factors. The stripped equation is necessary. The original test stays in the list.

The resulting equation $Q(X)=e$ has one weight with constant term one. It uniquely determines that coordinate from the others, even though the weights need not commute. In ordinary series notation the recovered coordinate is

$$
 X_p=\left(e+\sum_{i\ne p} X_i Q_i\right) Q_p^{-1}.
$$

[Cutoff.lean](../lean/Cutoff.lean) implements the inverse coefficient by coefficient. Write $s$ for the affine reconstruction and $\pi$ for deletion of coordinate $p$. Project the initial vector and replace each transition by $\pi\circ(T_a+b_a)\circ s$. Pull all old tests through $s$ and check the reconstructed root. **A further test per letter is essential.** It checks the deleted recursion via

$$
 Q(T_a(s(Y))+b_a)=D_a e+D_a Q(\mathrm{root}(v)).
$$

Together with agreement on the other coordinates this forces the entire original recursion. Thus the reconstructed solution is the original one by uniqueness. [Linear.lean](../lean/Linear.lean) proves both directions of the reduction.

### Why there is a finite decision bound

[Bound.lean](../lean/Bound.lean) uses a finite list of possible residual constant series, including zero and the actual bias. Its defining property is that after processing any one letter, the remaining operation has the same linear part and some bias from the list. For a bound $m$ on list size, an observable nonzero impulse has a witness of length at most $m$. Peeling and solving a pivot each preserve this bound. Composition multiplies sizes. The new derivative tests require at most three such factors.

The proof gives the intentionally conservative length cutoff

$$
 B(0,m)=m,\qquad B(n+1,m)=B(n,m^3)+1+m.
$$

The extra $m$ allows for stripping a suffix and the extra one for taking a derivative. Agreement on all words of length **strictly less** than $B(n,m)$ implies agreement everywhere. The initial $m$ is explicitly computed from the grammar. Let $k$ be the maximum of base and ordinary suffix lengths plus the maximum right-only suffix length, taking an empty maximum as zero. If $W$ counts words of length at most $k$ and there are $n$ variables, the code uses $m=(2^{nW})^2$. This is a computability bound and is impractically large even on small examples.

## The unresolved step

For a branching rule $X\to aYZ$, the derivative contains the product $YZ$ of two unknown series. Treating $Z$ as a fixed right weight would require a finite set of residual biases. [Barrier.lean](../lean/Barrier.lean) proves this can fail even for $Z\to bZc\mid\epsilon$. The series for $\{b^k c^k\}$ has arbitrarily delayed first successes after prefixes $b^k$. A fixed finite set of residuals cannot account for these. This rules out that specific extension. It proves no undecidability result for general CFGs.

## Reproduce

From the repository root, use Lean 4.19.0 with its standard library and Python 3.10 or newer. The PowerShell script checks the Lean modules in dependency order and runs the Python tests.

```powershell
.\verify.ps1
# A local Lean executable may also be passed explicitly
.\verify.ps1 -Lean 'C:\path\to\lean.exe'
```

The clean run reported only `propext`, `Classical.choice`, and `Quot.sound` for the main theorem. There are no admitted proof steps. The classical arguments prove the cutoff. The decision program itself is a finite search.

[linear.py](../experiments/linear.py) is a separate **unverified** implementation of direct elimination using finite automata over the two-element field. It avoids enumerating the enormous cutoff. It accepts strings as terminal blocks and hashable state names other than `None`. Supply trimmed grammars without unit cycles. The prototype tests parity for inputs outside the unambiguity promise.

```python
from experiments.linear import equivalent

rules = [
    ("S", "", None, ""), ("S", "a", "S", "bc"),
    ("T", "", None, ""), ("T", "a", "U", "c"),
    ("U", "b", None, ""), ("U", "a", "U", "cb"),
]
assert equivalent(rules, "S", "T")
rules[-1] = ("U", "a", "U", "bc")
assert not equivalent(rules, "S", "T")
```

The initial pair both generate $a^n(bc)^n$. After the change, the first difference occurs at length six, where $S$ yields `aabcbc` and $T$ yields `aabbcc`. [test_linear.py](../experiments/test_linear.py) exercises rational-series arithmetic, five fixed comparisons, 25 compiler cross-checks, and 120 deterministic random cases. Bounded enumeration can refute an incorrect positive result. It cannot certify equivalence by itself.

## Context

The [maintained list of open questions](https://a3nm.net/work/research/questions/) and [Makarov's discussion](https://arxiv.org/abs/2212.03786) describe the general problem. [Harju and Karhumäki](https://users.utu.fi/harju/articles/eilenb.pdf#page=10) explain how multitape automata decide multiplicity equivalence for marked linear grammars. Under the unambiguity promise, matching parse counts is equivalent to matching languages. The marked case is also formalized separately in [Grammar.lean](../lean/Grammar.lean). The unmarked theorem uses the full terminal word, so it does not assume a separator.
