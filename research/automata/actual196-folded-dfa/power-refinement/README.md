# Letter powers and exact closure refinement

Decimal 196 remains unresolved. The [Lean proofs](../../../../lean/P196/Automata/Actual196/FoldedDFA/PowerRefinement/All.lean) verify 119 new inequalities between powers of the letter transitions. For each letter in ({1,2,4,7,8,9,15,16}), reading it once differs as a function of the current state from reading it any of three through twelve times. The previous round also covers reading twice. The witnesses concern any passing checker and use no upper bound on the number of states.

## Power witnesses

For each letter (x) and (1leq a<bleq12), the [scanner](powers.cpp) tests the actual folded inputs at indices zero through 95 for a block of (a) or (b) occurrences. It replaces the tested run length with the other length, possibly leaving further letters of the run in place. It scans only at the start of a run. It tests forbidden offsets zero through 65 and stops at the first hit for that triple. The recorded log has 6,172 arithmetic tests, 138 witnesses and one trial count per letter. Nineteen witnesses recheck the previously proved relation between the first and second powers. The remaining 119 give the new proof data.

The [generator](generate.py) checks the candidate histories with ordinary decimal digit reversal. Every Lean certificate independently checks the exact forced starting word, replacement, successor steps and forbidden conclusion. If the two powers acted alike from every state, the replacement would preserve acceptance, which exact closure would carry all the way to a contradiction with safety. A forbidden offset (d) corresponds to the first palindrome after (d+1) additions from the substitute. The data encode letters by lowercase a through s, center absence by A and center digits by B through K. The Boolean proof takes the literal checker as its hypothesis and applies the shared checked replacement theorem.

The separate [long insertion scan](long18.cpp) tested 85,464 insertions of 96 copies of letter 18. It used actual indices zero through 900, all insertion cuts except those immediately after another 18, and forbidden offsets zero through 144. No hit was recorded. This finite scan establishes no injectivity or infinite-family result for letter 18.

## Synthesis at three state counts

[synthesis.py](synthesis.py) extends the archived SAT encoding with 328 distinct fixed-prefix inequalities from verified arithmetic histories in this and the preceding two rounds. It also enforces noninjectivity of each letter from zero through seventeen by existentially choosing two distinct sources and their common target. It uses the 41 canonical anchors, their 20,245 proved transition conflicts, literal positives at times zero through 63 and the archived exact safety product. It blocks already rejected transition tables from the lower-bound archive.

The search used CaDiCaL 2.1.3 with at most five refinements at each state count and a sixteen-second solver limit per query. For each satisfying model it runs the exact synchronized carry product through arbitrary word lengths until finding 45 failures or exhausting the reachable product. It adds concrete successor implications. A newly observed transition table is blocked only when a terminating substitute shares its terminal state and center with a forced actual input, independently of all final masks. Counts and model files are in [models](models).

| States | New trial tables | Recorded closure failures | Table refutations | End of search |
| ---: | ---: | ---: | ---: | --- |
| 44 | 5 | 225 | 5 | Refinement limit |
| 52 | 5 | 225 | 5 | Refinement limit |
| 64 | 3 | 135 | 3 | Time limit |

The [independent audit](audit_models.py) checks the 585 failed implications by decimal arithmetic and verifies the 13 terminal-independent contradictions. The three runs cover only their logged trial tables. No size is ruled out. Exact closure of a future surviving arithmetic model would still require construction and Lean verification of the original Boolean rows and their soundness application.

## Reproduction

Use Bash, Python 3.12, NumPy and GCC with C++20. Optionally provide CaDiCaL 2.1.3 through `CADICAL`.

```bash
bash run.sh
bash run.sh full
bash run.sh sat
```

Quick replay checks the histories and models and regenerates the exact Lean witness sources. Full replay also repeats both C++ scans and compares the logs byte for byte. The SAT option reruns the three bounded searches using the archived support code. Elapsed-time cutoffs can change the number of refinement rounds. The recorded CNF digests identify the solver inputs and the model files preserve the witnessed failures.

At the repository root the affected proofs can be checked with pinned Lean 4.19.0 and the official kernel checker.

```bash
python3 tools/verify.py --changed 3d0afbb158768c407ddeb49741cfec9e8e2d5536
```

A further refinement can load the 13 recorded table refutations before searching and include more terminating substitutions by adding a separate shortest-path search in each table's terminal classes. Letter 18 remains open for the uniform insertion argument.
