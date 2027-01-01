# How late can two grammars first differ over two letters?

[CFG1](../README.md) · [Exact enumeration](check_binary.py) · [Examples](examples.py)

**Status · Computer-assisted proof for small grammars and a written construction for every size.** DeepSeek proposed the general family and produced the first small-grammar classification. Astra implemented this self-contained check and extracted the mixed two-versus-three results. This page and the scripts are outside the Lean proof of Theorem U.

## Statement

Use terminals `a` and `b`, rules A → a, A → b, A → BC and acyclic A → B, and a separate flag for the empty word. Count the start, which may recur. Unambiguity is a promise about parses from the start. The table gives the exact maximum length of a shortest word in the symmetric difference of inequivalent languages. Size limits are per grammar.

| Variables | Any pair | Both infinite |
|---|---:|---:|
| ≤ 2 and ≤ 2 | 3 | 2 |
| ≤ 2 and ≤ 3 | 5 | 4 |
| ≤ 3 and ≤ 3 | 6 | 5 |

For n ≥ 3 the following family gives a first difference of **3 · 2<sup>n−2</sup> − 1** for two infinite languages. It proves the lower bound for the last cell and separates unary from binary behavior for every n ≥ 4. The general binary upper bound remains open in this work.

## The construction

With four variables, compare these grammars, both starting at S.

| Variable | Left | Right |
|---|---|---|
| S | CC | CC |
| C | AB | AB |
| A | b | b or SS |
| B | a or SS | a |

The first word on both sides is `baba`. The smallest recursive expansion replaces a single letter by two copies of `baba`, adding seven letters. This gives four words to inspect at length 11.

| Left only | Right only |
|---|---|
| `bbababababa` | `babababaaba` |
| `babbabababa` | `bababababaa` |

Every word on the left at this length has a doubled `b`. Every one on the right has a doubled `a`.

For arbitrary n ≥ 3 let k = n−3 and m = 2<sup>n−2</sup>. Use X₀ = S, …, Xₖ, A and B. For each i below k use Xᵢ → Xᵢ₊₁ Xᵢ₊₁. Set Xₖ → AB. Use the A and B alternatives from the table.

**Unique parses.** In the left grammar only B has a choice. The next letter is `a` for the terminal rule and `b` for SS because every S-word starts in `b`. Thus a left-to-right predictive parse is deterministic. On the right, read from the end. Every S-word ends in `a`, so A can choose between `b` and SS deterministically. Equivalently, reversing all productions and exchanging A with B and a with b takes one grammar to the other. Recursion can be repeated arbitrarily on both sides.

**First disagreement.** The minimum word consists of m/2 copies of `ba`. At least 2m−1 letters are gained by replacing any one terminal by SS. There is no word of intermediate length. Equality at the new length 3m−1 in this estimate requires exactly one expansion with two minimum subtrees. On the left this gives one `bb` and no `aa`. On the right it gives one `aa` and no `bb`. The two nonempty slices are disjoint.

## Why the small search is complete

Compare empty-word flags first. Unequal flags give delay zero. Collapse each acyclic unit path by copying the reachable non-unit productions and merging duplicates. Every new tree can be expanded along fixed original paths and recovered by contraction. Two new parses would therefore imply two original ones. Delete unproductive and unreachable variables. In a nonempty trimmed grammar every variable is useful, so any ambiguity at that variable can be embedded into a successful start tree. The empty positive language is handled separately.

The script represents each grammar by a terminal mask per variable and a set of ordered binary rules. Variable 0 is the start. It identifies renamings of the remaining two variables. It constructs all possible promised inputs without traversing every raw rule subset.

1. **Productivity.** Begin with every possible terminal mask assignment. For each variable without a terminal production, a shortest tree has children with strictly smaller minimum lengths. Taking these rules in order of increasing minimum length supplies a productive subset of any trimmed target. The function `supports` tries every such order and pair of children.
2. **Reachability.** Close reachability from the start. Until all variables are reached, a target rule from a reached parent must introduce a new child. Try every such rule. Some generated subset still lies in the target.
3. **Extensions.** The function `explore` adds every further rule one at a time, avoiding duplicate signatures. Once two parses of a word are found, adding rules cannot restore uniqueness. This justifies pruning even when only a short prefix was examined.
4. **Exact words.** The function `slices` encodes words as integers with a separate length, so leading a’s are preserved. Concatenation shifts the left integer and appends the right bits. Two insertions of the same word for one variable at one length prove ambiguity. The search prunes through length 7 and filters again through 12.

A successful finite test alone says nothing about later ambiguity. The retained grammars may be a superset of the promised class. For upper bounds we only need coverage of every globally unambiguous input and correctness on that promise. A reachable productive cycle characterizes infinitude after trimming. In its absence no parse path can repeat a variable. The function `infinite` tests whether a path of as many edges as there are variables exists.

## Why later differences are excluded

Group the survivors by their seven exact positive-length word sets. Out of 1,154 nonempty profiles, 397 contain multiple grammar signatures. For each such group, `certify` checks one of four sufficient conditions, in order.

| Groups | Reason that the language is fixed |
|---:|---|
| 92 | Every grammar is acyclic. With three variables the maximum word length is 4. |
| 18 | Every grammar uses the same single terminal. [Theorem U](../theorem-u/UnarySharp.lean#L35) gives cutoff 6. |
| 114 | Every grammar reduces to the same language equation for the start. |
| 173 | Every grammar is proved to generate the language of one shared deterministic finite automaton under the unambiguity promise. |

### Language equations

Each nonterminal denotes the union of its terminal letters and the concatenations specified by its productions. Choose the least solution under inclusion. A variable without self-reference can be inlined. For a one-sided equation X = F ∪ XC, repeated substitution gives the least solution FC*. For X = F ∪ CX it gives C*F. Here * means zero or more repetitions.

The retained start acts as a parameter. Substituting a least solution preserves the least solution of the system because each operation is monotone. To see this, every original solution bounds the eliminated variable’s least value at its other coordinates. Its remaining coordinates therefore bound the least solution of the reduced system. Extending that least solution back satisfies the original equations. The script tries both elimination orders and only introduces stars whose contents cannot hide a later eliminated variable. A shared start expression therefore suffices.

### Automaton certificates

A candidate automaton groups prefixes by their membership responses to suffixes through length three. The proposal can be wrong. The following checks must all succeed.

1. Compute for each variable the least relation on automaton states connected by a derived word. Terminal productions seed the relation. Binary rules compose relations to saturation. Every endpoint reachable from the initial state by a start word must be final. This proves language inclusion.
2. Generate candidate rational series P/Q for the **parse counts** at every variable, using the first 16 coefficients. Substitute them into the grammar equations and check the identities by exact integer polynomial arithmetic. Every denominator has constant term one, every numerator zero constant term. The positive-length recurrence determines the unique series coefficient by coefficient. The candidate list is only a search aid.
3. In a deterministic automaton with m states the length-count series U/V has numerator degree at most m−1 and denominator degree at most m, by the adjugate of the transition matrix expression I−zA. Therefore QU−PV has degree at most max(deg Q + m−1, deg P + m). Checking the coefficients through that inclusive bound proves equality of the entire series.
4. Under unambiguity, parse counts at the start equal the number of distinct words. Inclusion and equal finite cardinalities at every length prove equality with the automaton language.

A singleton signature already determines its language. For the remaining pairs, distinct profiles have a genuine first difference through 7. The function `max_delay` finds the longest shared prefix among distinct profiles for each size combination. In a mixed comparison the smaller set of profiles is contained in the larger one. A shared prefix with a distinct partner exists exactly when the larger set contains at least two profiles extending that prefix of a smaller member.

## Examples attaining every cell

- **2 vs 2, any pair, and 3 vs 3, any pair.** Use the [unary doubling pair](../theorem-u/UnarySharp/Examples.lean) over the available letter a. The second letter need not appear. The first differences are 3 and 6.
- **2 vs 2, both infinite.** Use B → b in both and compare S → a or BS with S → a or SB. The first difference is `ba` at length 2.
- **2 vs 3, any pair.** Compare all positive a-lengths, from A → a and S → a or AS, with lengths 1 through 4, from A → a, B → AA and S → a or AA or AB or BB. They first differ at 5.
- **2 vs 3, both infinite.** Use B → b and S → a or BS. On the larger side add C → BB and S → CC. The larger language adds exactly the all-b words of lengths at least 4. The final letter distinguishes the two kinds of words and the number of prefixed b’s is forced.
- **3 vs 3, both infinite.** The [construction above](#the-construction) at n = 3 gives `bbaba` versus `babaa` at length 5.

## Reproduction

From the root, use Python 3.10 or newer with assertions enabled. No downloaded tables or third-party packages are needed.

```sh
python research/examples.py
python research/check_binary.py
```

The second script retains 3,146 candidates through length 7 and 2,005 through length 12. It checks the 397 nontrivial equivalence groups and prints the tuples (3, 5, 6) and (2, 4, 5) in the order of the table. The first script checks the displayed witnesses on a finite prefix, including the general binary family for n = 3 through 8. The structural arguments above supply uniqueness for all lengths.
