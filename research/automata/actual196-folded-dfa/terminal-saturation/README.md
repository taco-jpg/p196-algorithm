# Exact terminal completion for fixed transitions

[Lean proves](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/Boolean.lean) that a fixed deterministic table admits a passing actual-196 Boolean certificate exactly when its least reachable set of terminal cells avoids every forbidden cell. A terminal cell consists of the DFA state after all digit-pair sums and the center slot, which also records whether a center is absent. The state count and all 19 letter transitions are held fixed. Decimal 196 remains undecided.

The [semantic proof](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/Least.lean) starts at the cell of the literal folded word for 196. It defines an edge whenever some admissible input realizes the source cell and its actual successor realizes the destination cell. This edge condition quantifies over every admissible width. A cell is forbidden if any admissible input realizing it is forbidden. Every closed mask that accepts the seed must accept all reachable cells. Conversely the mask accepting exactly those cells is closed and accepts the seed. If it avoids forbidden cells, canonical Boolean completeness supplies genuine rows for the original checker at the same transitions. The existence proof uses classical reachability and supplies no computed passing table.

[The joint-cut theorem](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/JointCut.lean) converts a checked path refuting several simultaneous prefix equalities into a clause requiring at least one prefix inequality. Such clauses mention transitions and do not depend on a proposed mask. Each replacement keeps the same suffix and center. The argument checks the subsequent actual steps against the existing folded-word arithmetic.

## Search

The SAT encoder uses the previously checked letter-image witnesses, 41 canonical anchor states, their 20,245 incompatibilities, exact safety-monitor constraints and the literal inputs at indices zero through 47. It selects the 180 shortest distinct recent reusable cuts after loading the earlier 13. It blocks archived transition tables at the tried sizes. Each model is checked first with the exact arbitrary-width product, keeping up to 28 successor failures. A second check clears the final mask and propagates the forced terminal cells. If the product exploration hits its internal one-million-vertex cap, an incomplete result remains undecided.

Some experiments seed this second pass with the first 126 literal inputs as an acceleration. The others use only the literal seed. The isolated-seed experiments fix the start state and the state reached after reading 7 to have unique input prefixes. That is enforced by allowing no transition to the start and allowing entry to the seed state only from the start on 7. These are restrictions on the candidate family. Two of those runs additionally load 15 previously witnessed joint clauses, rechecking their exact substitutions and terminal palindromes before encoding the clauses.

| Trial sizes | Terminal seed count | Isolated seed | Prior joint clauses | Rounds per size | Solver cap per query |
| --- | ---: | --- | ---: | ---: | ---: |
| 45, 51, 58 | 126 | No | 0 | 5 | 48 s |
| 46, 53, 61 | 1 | No | 0 | 5 | 48 s |
| 49, 57, 63 | 1 | Yes | 0 | 4 | 48 s |
| 47, 55 | 1 | Yes | 15 | 3 | 39 s |

All runs reached their stated round limits. The 48 recorded tables have exact terminal-independent refutations and 1,344 replayed successor failures of the sampled masks. Thirty refutations take one substitution, and eighteen take two. The second group starts with a literal step out of the isolated seed. For example, the first table at size 49 forces acceptance of the actual successor cell, which also contains the terminating substitute `bjlJ`. The computation excludes those particular tables. No state count is ruled out beyond the earlier 45-state lower bound.

Each `.terminal` line gives an actual source index, the final forbidden offset and the sequence of substituted words. Lowercase a through s encode pair sums zero through eighteen. A means no center and B through K encode center digits zero through nine. A forbidden offset of (d) means a palindrome after (d+1) additions from the last substituted word. The independent audit checks every interchange, exact decimal successor, candidate failure and forbidden endpoint. It checks table uniqueness relative to the archived model sets after removing unreachable states and renumbering reachable states.

## Reproduction

Use Bash, Python 3.12 and NumPy. The native mode also needs C++20. The SAT mode uses CaDiCaL 2.1.3, optionally specified through `CADICAL`. A time cutoff can change the number of models obtained.

```bash
bash run.sh
bash run.sh native
bash run.sh sat
```

At the repository root, use pinned Lean 4.19.0 and the official kernel checker.

```bash
python3 tools/verify.py --changed 5fbd46d781bfec1cc37fdd0f7e1d293c53ae40c8
```

A later search can load all new terminal refutations as disjunctive cuts. If the exact product finds a safe completion, the next step is to produce its concrete Boolean rows and verify both the literal checker and its soundness application.
