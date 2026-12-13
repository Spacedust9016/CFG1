# What survives branching

[The linear case](LINEAR.md) permits one unknown in a production. The extension below permits an unknown followed by one or more copies of a specific nonlinear language. The added support is useful because that language requires an unbounded stack.

## Verification boundary

| Component | Result |
|---|---|
| [Lift.lean](../lean/Lift.lean), `Spine.Lift.runTests` | Lean checks an executable elimination algorithm given a coefficient representation satisfying the explicit interface in `Backend`. |
| [Instance.lean](../lean/Instance.lean) | Lean checks a finite-state instance. The two executable checks produce true and false. |
| [Nested.lean](../lean/Nested.lean), `Nested.Algebra.nonzero_correct` | Lean verifies exact finite saturation for machines with a finite summary algebra and visible push and pop letters. |
| [Compare.lean](../lean/Compare.lean), `Nested.Algebra.compare_correct` | Lean verifies equivalence for two such machines with shared matching and runs two examples. |
| [balanced.py](../experiments/balanced.py) | A separate prototype implements the token-to-matrix interpretation and a faster span computation over GF(2). These operations and their connection to the Lean interface have a paper argument below. They are unverified in Lean. |

## A branching coefficient

Reserve the token `@` for the language $P$ of single primitive parenthesis blocks. Define

$$
P \to ( D ) \qquad D \to \epsilon \mid P D .
$$

The first matching closing parenthesis uniquely determines the first block. The grammar is unambiguous. For example, `(())` is in $P$ and `()()` is in $D$ only. Ordinary letters cannot occur inside a block.

The prototype permits literal and token strings as constants or after a recursive variable. To the left of a recursive variable it permits literal characters only. The ordinary alphabet can include literal parentheses. Membership always compares the final expanded terminal words. The unambiguity promise applies to the **expanded grammar**, since different choices of token boundaries may otherwise yield the same terminal word.

Here are two presentations of $x^n P^n$ for arbitrary $n$. The second generates even and odd values of $n$ by taking two steps at a time.

```python
# Run from the experiments directory
from balanced import equivalent

rules = [
    ("S", "", None, ""), ("S", "x", "S", "@"),
    ("T", "", None, ""), ("T", "x", None, "@"),
    ("T", "xx", "T", "@@"),
]
assert equivalent(rules, "S", "T")
rules[-1] = ("T", "xx", "T", "@")
assert not equivalent(rules, "S", "T")
```

## Why the elimination still applies

A code is a finite weighted automaton on ordinary letters and the extra token. Interpret it as a formal series on ordinary words by adding the weights of **every** spelling in tokens and literals. All arithmetic is modulo two. There are finitely many spellings because a token consumes at least two characters.

This interpretation preserves sum, concatenation, and the empty-word coefficient. It also preserves the inverse of a series with constant coefficient one. Indeed the proper part has no empty output, so each word receives contributions from finitely many terms of the geometric series. Both left and right one-letter quotients can be implemented on codes. For an opening parenthesis, removing it from the front of $P$ leaves $P^*$ followed by a closing parenthesis. Removing the last closing parenthesis leaves an opening parenthesis followed by $P^*$. All other single-letter quotients of $P$ are zero. The prototype adds the corresponding token contribution to the ordinary literal quotient.

These operations suffice for reconstruction, elimination, and the derivative tests. The remaining requirement is an exact scalar zeroness test. If a word is required after a negative zeroness answer, enumerate ordinary words by length until one has nonzero coefficient. The Python version explores nonzero right quotients breadth first.

## The scalar test

Let $A,B,Z$ be the transition matrices on the opening parenthesis, closing parenthesis and token. Define $C(w)$ to be the sum of the matrix products of all spellings of $w$, before applying initial and final vectors. For balanced parenthesis words $u,v$,

$$
 C(\epsilon)=I,\qquad C(uv)=C(u)C(v),\qquad
 C(\mathtt{(}u\mathtt{)})=A C(u) B + Z.
$$

A primitive block cannot cross a cut between two balanced words. For a wrapped balanced word, the whole outer pair can be consumed by one token. Otherwise its first and last letters must be literal. These alternatives partition the spellings.

For a word with unmatched parentheses, every primitive token must follow an actual matched pair under the ordinary stack matching. A parenthesis-only segment is made of balanced pieces interleaved with unmatched closing parentheses and then unmatched opening parentheses. A neutral letter ends the segment. No spelling can cross a neutral letter. Multiplication therefore combines the summaries at these cuts. In the Lean machine a pending opening parenthesis becomes literal on finalization, while a matched pair uses the wrap operation. A neutral letter finalizes the entire segment and clears the stack.

For $d$ automaton states there are at most $2^{d^2}$ matrices. That makes a full finite saturation possible. Lean verifies the abstract version by tracking three kinds of summaries. They represent balanced pieces that can be inserted at any depth, prefixes ending with an empty stack, and arbitrary finalized prefixes. The saturation algorithm adds only realizable summaries and stops after finitely many insertions. The closure proof covers all words by induction on the stack computation.

The faster Python implementation stores a basis of pairs $(C(u),1)$ for balanced words. The extra coordinate makes wrapping linear, with $(M,c)\mapsto(AMB+cZ,c)$. Concatenation is bilinear, with $(M,c),(N,d)\mapsto(MN,cd)$. Starting from $(I,1)$ and closing a basis under the two operations therefore gives exactly the span of balanced summaries. It has at most $d^2+1$ independent vectors. For arbitrary words, two further row spaces track whether an unmatched opening has been used in the current segment. Final output is linear, so it is nonzero for some represented word exactly when it is nonzero on some spanning vector.

## What remains open here

A production $X\to aYZ$ is manageable by this scheme when $Z$ has an independent effective representation of the required kind. For arbitrary mutually recursive $X,Y,Z$, using $Z$ itself as a coefficient would make the scalar zeroness subproblem depend on the same unknown grammar. The reduction has no decreasing measure in that situation. Unambiguity of a complete word does not provide a common visible matching rule across two unrelated grammars.

The concrete remaining Lean task for the special case is to construct a `Backend` value for the weighted token automata, proving the representation laws, including the connection between token substitution and the stack evaluator. The generic Lean theorems alone do not certify that bridge.
