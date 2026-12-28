# Image-size bounds for the 19 letter transitions

The [Lean theorem](../../../../lean/P196/Automata/Actual196/FoldedDFA/TransitionImages/All.lean) gives a minimum size for the image of each letter's transition function in any passing decimal 196 certificate. Here an image is the set of possible next states when the current state ranges over the machine. These image sets may overlap. The total-state lower bound remains 45. The search for a passing certificate remains open.

| Pair sum | Minimum image size | Pair sum | Minimum image size |
| ---: | ---: | ---: | ---: |
| 0 | 6 | 10 | 6 |
| 1 | 7 | 11 | 8 |
| 2 | 7 | 12 | 4 |
| 3 | 6 | 13 | 6 |
| 4 | 9 | 14 | 7 |
| 5 | 4 | 15 | 5 |
| 6 | 7 | 16 | 7 |
| 7 | 8 | 17 | 4 |
| 8 | 5 | 18 | 4 |
| 9 | 8 | | |

## Witness method

Fix a pair sum (x). Every prefix ending in (x) reaches a state in the image of the transition for (x). If two such prefixes reached the same state, replacing one by the other before the same suffix would preserve acceptance. A substitution into a literal orbit word that leads to a palindrome refutes that equality. A collection of pairwise refuted equalities therefore gives a lower bound on the image size.

The [scanner](rank.cpp) uses actual indices zero through 95 and then zero through 190. It gathers actual prefixes of at most eight and nine letters respectively. It also appends each letter to each of the 41 canonical prefixes from the earlier proof, keeping admissible leading letters. It tests both replacements and takes the smallest forbidden offset, breaking ties by actual index. The first scan caps the offset at 66 and the second at 70. [cliques.py](cliques.py) finds a maximum clique in each finite witnessed graph. The retained data take a largest result, preferring the earliest last source index in a tie. A clique size here is a lower bound from that evidence. A sharper image bound might exist.

The selected 329 prefix-state separations all start on actual orbit indices at most 68. [generate.py](generate.py) independently checks each substituted decimal history and generates the Lean witness data. The Lean proof checks each replacement and step against the original definitions, then maps the prefixes without the last letter to inputs with pairwise different next states on that letter. Lowercase a through s encode pair sums zero through eighteen. The terminal A means there is no middle digit, while B through K encode middle digits zero through nine.

## Synthesis with inherited inequalities

[rank_synthesis.py](rank_synthesis.py) adds the verified image witnesses, the prior 13 table refutations and 365 reusable inequalities to the earlier encoding. It independently checks the decimal histories supplying the new constraints before encoding them. The first query at each size has 1,035 distinct prefix-state inequalities, in addition to earlier anchored incompatibilities, exact forbidden-monitor constraints, noninjectivity for letters zero through seventeen and literal positives at indices zero through 47. It blocks previously recorded tables from the lower-bound archive and the two recent synthesis searches.

Each run uses at most five rounds with a 55-second CaDiCaL limit per query. Each model is tested by the exact arbitrary-length successor product. The search records up to 40 failed implications and looks for terminating substitutes within 96 further offsets on those inputs. If the state and center coincide with a literal input through step 125, the equality of their prefixes is ruled out even after a common suffix is deleted. The resulting cuts are reusable. The artifact preserves model tables, failed implications, exact cuts and solver digests. Time limits and refinement limits leave other assignments open.

All three runs reached the five-round limit. The 15 new transition tables, five at each of 45, 48 and 56 states, each have a terminal-independent counterexample. The independent audit replayed all 600 recorded successor failures and 482 distinct reusable inequalities. None of the trial tables is equivalent to an earlier table in the archived model sets under state renumbering and removal of unreachable states.

## Reproduction

The quick command independently checks the preserved models and regenerates the Lean witness sources. The scan command reruns both searches, verifies their exact digests and reconstructs the selected cliques. The SAT command repeats three bounded solver searches. Timing can change the number of models obtained. Use Bash, Python 3.12 and NumPy. The scan needs C++20 with OpenMP. The synthesis replay needs CaDiCaL 2.1.3, available on PATH or specified through `CADICAL`.

```bash
bash run.sh
bash run.sh scan
bash run.sh sat
```

At the repository root, use pinned Lean 4.19.0 and the official kernel checker.

```bash
python3 tools/verify.py --changed d7979968eabad6c7a23ea3ed09f32af7b30bc13c
```

A further search can combine the image witnesses with reusable cuts from all saved models. Any candidate that passes the exact arithmetic product would still need original Boolean rows and Lean verification of the soundness application.
