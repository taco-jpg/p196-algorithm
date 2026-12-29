# Letter-uniform tag maps for the actual 196 checker

**Decimal 196 remains undecided.** This checkpoint starts from the
[three-tag refinements](../fiber-covers/README.md) and the complete
[terminal graph](../shortest-terminal-paths/README.md). Every arithmetic
refutation starts at 196 or at an exact iterate of 196.

## Construction and finite-family exclusions

A refinement augments every base state with one of three tags. A letter
advances the base state and applies a single tag map shared by every
base state. The permutation trial allows all six maps in the symmetric
group on three tags for each of the 19 letters. The function trial
allows all 27 maps, including maps that merge tags. The starting tag is
zero. A global relabeling of the three tags can send any initial tag to
zero while conjugating every letter map inside the same family. The
construction imposes no normalization along a base spanning tree.

Each inherited terminal path can contradict safety and successor
closure if its substitutions preserve the automaton state and the
center. If any substitution changes the base state, the path supplies
no constraint. Otherwise a passing transition table must separate at
least one pair of tags. The encoding uses the full substituted
prefixes. Each transition constraint forces the tag of the next prefix
from its predecessor tag and the chosen letter map. A separation
variable can be true only for two different tags. The resulting
disjunction is necessary for a passing mask. The inherited arithmetic
paths and Boolean variables therefore exclude a candidate family if
their conjunction is unsatisfiable.

| Trial | Base table | Tag maps | Result |
| --- | --- | --- | --- |
| perm-45 | k45p72/000 | One permutation per letter | Entire family excluded |
| perm-50 | k50p48/000 | One permutation per letter | Entire family excluded |
| map-45 | k45p72/000 | One arbitrary map per letter | 11 tables refuted, then solver timed out |
| mixed-50 | k50p48/000 | Mixed permutations per base edge | 60 tables refuted, then model limit |

The first two rows each exclude all 6^19 uniform permutation assignments
over their fixed base table, with any terminal acceptance mask. The
bases have 45 and 49 reachable states respectively. The replay
reconstructs every exact CNF and independently checks the archived
reverse-unit-propagation proofs. Pinned Lean 4.19.0 also accepted both
LRAT proofs, with 46,012 and 41,622 actions respectively. This checks
the exact formulas. Their relation to the automata uses the
construction and arithmetic replay described above.

The two model-producing trials preserve 71 new distinct tables and
1,136 arithmetic refutation paths. The full carry-product replay
completed below the 1,500,000-vertex cap on each saved table. Both
families remain open. These finite-family exclusions give no
state-count lower bound and do not decide decimal 196.

The dependency walk on the first LRAT proof retained 482 of its 646
inherited path clauses. Rebuilding with those paths timed out under
the exploratory three-second SAT limit. The published proof remains
bound to the full, exactly reconstructed formula. The
[dependency walker](reduce_core.py) and [bounded reduction trial](prune_paths.py)
preserve the attempted reduction.

## Reproduction and continuation

Python 3.11 or newer with NumPy runs the exact arithmetic, CNF and
proof replay. The optional Lean pass uses the repository's pinned
Lean 4.19.0. The native replay requires a C++20 compiler. The SAT
trials use CaDiCaL 2.1.3. The mixed trial uses 12 seconds per solve and
the letter-uniform trials use 15. Round i uses the archived initial
seed plus i. The two proofs were generated with
`cadical -q --plain --lrat --no-binary FORMULA.cnf PROOF.lrat`.

```bash
bash run.sh
bash run.sh lean
bash run.sh native
CADICAL=cadical bash run.sh sat
CADICAL=cadical bash run.sh resume
```

The resume branch tries all three-tag functions per letter over base
`k50p48/000` with all the saved exclusions, up to 48 models from seed
15500. Any positive candidate still requires
`Agent104.DFASafety.checkBooleanCertificate196` to return true and
its soundness application to the original decimal-196 conjecture to
pass pinned Lean and the repository verifier.
