# A 45-state lower bound for the actual decimal 196 checker

[The Lean theorem](../../../../lean/P196/Automata/Actual196/FoldedDFA/FortyFiveStateLowerBound/All.lean) shows that passing the literal Boolean checker requires at least 45 states. It also proves the same bound for the underlying deterministic folded-word invariant with closure, safety and the actual seed. Existence at 45 states or above remains open. Decimal 196 remains undecided.

## Exhausting the 44-state case

The previous bound supplies 41 pairwise distinct anchor states and one further state reached by the prefix `lap`. Depending on whether `m` reaches the state of `pip`, either `m` or `fc` supplies the 43rd state. The old argument shows that at least one of `la`, `fk` and `l` reaches a state outside those 43. Call that state the 44th. If the machine has at most 44 states, every other prefix must reach one of these known states.

Each new row rules out all but a short list of possible destinations for another prefix. To rule out one destination, assume the corresponding prefix states are equal. Substitute one for the other before a common suffix in a forced input. Exact successor steps and substitutions then force acceptance of a forbidden word. The checked cases use only admissible folded words, the original closure and safety conditions and the literal seed. The [arithmetic data](plan.json) records all selected histories. The following six rows describe the top-level cases.

| 43rd prefix | 44th prefix | Refutation |
| --- | --- | --- |
| m | la | `hohcd` has two possible destinations, each contradicted using further forced equalities |
| m | fk | Split on `l`, then on `la` or `gkeeg` |
| m | l | Both possible destinations of `fc` are contradicted |
| fc | la | All three possible destinations of `pnjn` are contradicted |
| fc | fk | All three possible destinations of `pnjn` are contradicted |
| fc | l | One joint trace uses the forced `fk = rjjk` and `m = pip` state equalities |

The fourteen separation rows and their joint traces are checked from scratch by Lean. An example in the last case starts with the actual folded input at step 11. The equality assumptions permit two substitutions. The resulting forbidden word has column value 38636863683. This palindrome is from the hypothetical path.

### Prefix scan

[prefix.cpp](prefix.cpp) enumerates all prefixes of up to seven pair sums seen on actual inputs through step 95 and then through step 190. For each pair it tests both prefix replacements before the unchanged suffix, rejecting invalid inputs and checking forbidden offsets up to 45 and 54 respectively. The two matrices have 463 and 961 vertices and 26,047 and 51,329 witnessed edges. Their exact digests are kept, along with the [discovery output](discovery). The proof rows select witnesses from these experiments and earlier prefix traces. The auxiliary graph and heuristic branching search have no role in the logical proof. The proof rechecks every selected trace, including any retained earlier witness.

The matrix first line lists the ordered prefixes, using underscore for the empty prefix. Subsequent triangular rows contain either a dash or time followed by a colon and a move sequence. L replaces the row prefix by the column prefix. R reverses the replacement. F takes the exact next folded word. Lowercase letters a through s encode sums zero through eighteen. A means no center and B through K encode center digits zero through nine.

## Candidate synthesis with reusable cuts

[enriched.py](enriched.py) extends the previous exact solver loop by loading all 13 earlier model refutations as necessary state inequalities. It keeps the 41 anchor states, 20,245 anchored incompatibilities, the direct arithmetic inequalities, the exact forbidden monitor and the necessary noninjectivity of letters zero through seventeen. It starts from the literal trajectory. No earlier trial table of the same size is submitted again.

The three searches with 96 actual inputs at sizes 44, 46 and 56 reached their 18-second query cap before producing models. The searches with 64 actual inputs and 22-second query caps produced five new tables each at sizes 44 and 52 and four at size 64. Each table had 36 exact failed successor implications. For an input that reaches a palindrome, sharing a terminal cell with a forced actual input rules out equality of their prefix states, even after removing a common suffix. This adds reusable inequalities to the next SAT query instead of merely changing the final bits of one model. The independent arithmetic audit checked 504 failed implications and 416 cuts, of which 365 are distinct across the runs. All 14 new tables have at least one terminal-independent refutation. See the [model records](models). The SAT search provides individual counterexamples. The separate Lean proof establishes the new universal bound.

## Reproduction

Use Bash, Python 3.12 and NumPy. The prefix scan also needs C++20 and OpenMP. The optional synthesis replay needs CaDiCaL 2.1.3 on PATH or specified through `CADICAL`.

```bash
bash run.sh
bash run.sh scan
bash run.sh sat
```

The first reproduces the arithmetic and generated Lean sources. The second reproduces the two exact prefix matrices. The third reruns the six bounded solver experiments. Timeouts can change across machines. At the repository root, use pinned Lean 4.19.0 and the official kernel checker.

```bash
python3 tools/verify.py --changed b1cac3beefff83cf93a5155a0a57a5fdcd1ba633
```

Continue synthesis at 45 states or above using the earlier 13 cuts and the 365 newly recorded distinct inequalities. Every eventual candidate still requires the literal checker and its soundness application.
