# CFG1 · When do two grammars agree?

[**Read the research report**](https://spacedust9016.github.io/CFG1/) · [**Main theorem**](lean/GeneralLinear.lean) · [**Proof guide**](docs/LINEAR.md) · [**Recursive branching**](docs/RECURSION.md)

Can we decide whether two grammars generate exactly the same words, given that each accepted word has a unique parse? This repository gives a **Lean 4 decision procedure for unambiguous linear grammars** in the rule form below. The proof keeps the order of letters and requires no marker in the middle of a word.

> [!IMPORTANT]
> The general equivalence problem for arbitrary unambiguous context-free grammars remains open in this work. The branching results have additional hypotheses or apply to specific examples. Publication priority has not been established.

## Two parses, one word

<img align="right" width="365" src="docs/derivations.svg" alt="Two derivations of aabcbc from start symbols S and T">

Consider these two starts.

~~~text
S → ε | aSbc

T → ε | aUc
U → b | aUcb
~~~

Both generate $a^n(bc)^n$ for $n \geq 0$. The second puts one **b** in its base rule. Changing the last rule to $U \to aUbc$ makes the first disagreement appear at length six. The first grammar generates `aabcbc`, while the changed grammar generates `aabbcc`.

Try that change in the [live interactive report](https://spacedust9016.github.io/CFG1/). You can also download the [HTML source](docs/Research.html) and open it locally. It works offline and includes a proof viewer, a witness-bound calculator, and a downloadable source snapshot.

<br clear="right">

## What Lean verifies

The main theorem is [`Spine.LinearCFG.checkLinear_correct`](lean/GeneralLinear.lean). For two unambiguous starts in a joint grammar and a complete, duplicate-free alphabet, the program returns true exactly when both starts generate the same language.

$$
X \to u \qquad X \to aYv \qquad X \to Yv \quad (v \ne \epsilon\text{ in the third form})
$$

Here $a$ is a terminal and $u,v$ are terminal strings. Unambiguity is a promise on the starts. The [proof guide](docs/LINEAR.md) explains how to put ordinary linear grammars into this form. That preprocessing argument is outside the Lean theorem.

| Question | Where to look | Scope |
| --- | --- | --- |
| How can a finite search settle equality? | [Bound](lean/Bound.lean) · [GeneralLinear](lean/GeneralLinear.lean) | A computable upper bound on the shortest distinguishing word. The bound is too large for routine use. |
| How can a variable be removed? | [Linear](lean/Linear.lean) · [Lift](lean/Lift.lean) | A reconstruction argument with a consistency test for each terminal. The generic procedure needs a suitable coefficient implementation. |
| What if the grammar branches? | [Branch](lean/Branch.lean) · [Trees](lean/Trees.lean) | A certificate checker and an unconditional example, including a one-rule change distinguished by `aabb`. |
| When does recursive comparison terminate? | [Dual](lean/Dual.lean) · [Search](lean/Search.lean) | Sufficient conditions involving recovery expressions, independence, or finite generation. |
| What stops a direct extension? | [Barrier](lean/Barrier.lean) · [Limit](lean/Limit.lean) | Counterexamples to two proposed simplifications. |

## Reproduce the results

Use **Lean 4.19.0** and **Python 3.10+**. Both the proofs and the experiments use their respective standard libraries. The [toolchain file](lean-toolchain) pins Lean for elan users.

~~~sh
git clone https://github.com/Spacedust9016/CFG1.git
cd CFG1
python verify.py
~~~

Use `python3` if that is the name of your Python executable. To select a specific Lean installation, run `python verify.py --lean /path/to/lean`. On Windows, `.\verify.ps1` invokes the same checks.

The script builds all 20 Lean modules in a fresh temporary directory and runs three Python test suites. The Python implementations are experimental. In the branching example, Lean independently checks the certificate produced by the search.

## Reading guide

- [Linear equivalence](docs/LINEAR.md) develops the parity argument, elimination, and the finite bound.
- [Balanced blocks](docs/BRANCHING.md) explains the visible-stack experiment and which parts have a Lean proof.
- [Recursive grammars](docs/RECURSION.md) describes certificates, recovery, counterexamples, and the missing completeness argument.
- [Research report](docs/Research.html) compares the approach with prior work. Its embedded archive preserves the 15-module report snapshot. The repository adds [Recover](lean/Recover.lean), [Dual](lean/Dual.lean), [Replay](lean/Replay.lean), [Limit](lean/Limit.lean), and [Search](lean/Search.lean).

For the full current sources, use the repository checkout. The HTML archive is included for reproducing the earlier report.
