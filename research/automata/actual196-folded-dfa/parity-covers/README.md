# Parity covers of fixed decimal 196 transition tables

**Decimal 196 remains undecided.** This round resumes the literal seed search
from the [bounded terminal paths checkpoint](../shortest-terminal-paths/README.md).
The 45-state continuation with 96 required literal orbit terms reached its
43-second SAT limit without a model. The [log](covers/resume-45.log) records the
full CNF hash and the inherited constraints.

## Construction and exclusion

For each selected base table, a new transition reads the letter in the
base state and XORs a per-edge bit vector into a tag. The start is the
base start with tag zero. The tag makes two words distinguishable
even when they reach the same base state. An independent tag bit can
be relabeled at each base state. Choose the relabeling recursively
along the directed breadth-first tree from the initial state to set
every tree-edge bit to zero. The root keeps its initial tag. The Lean
theorems in [ParityCover.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/ParityCover.lean)
check the run transport and the local tree-edge normalization.

The [synthesizer](lift.py) encodes each prefix tag by XOR gates. A path
from an exact iterate of 196 to a forbidden cell requires at least one
substituted prefix pair to finish in different states. The solver
adds a disjunction over the tag differences when those pairs still
match in their base states. Each model is checked by the full carry
product for both safety and successor closure. The trace audit
independently verifies the state and center equalities and the final
palindrome using ordinary decimal integers.

| Trial | Base from the previous checkpoint | Tag bits per edge | Model maximum | Outcome |
| --- | --- | ---: | ---: | --- |
| a | k45p72/000 | 1 | 24 | Exhausted after six rejected models |
| b | k50p48/000 | 1 | 30 | Model limit |
| c | k45p72/000 | 2 | 28 | Model limit |
| d | k52p72/001 | 1 | 40 | Model limit |

Trial a excludes all binary tag assignments over its chosen base,
including all final masks. Its six rejected assignments are blocked
explicitly in the final CNF and the remaining formula has a checked
[LRAT refutation](covers/a/exhausted.lrat). The independent audit
reconstructs the exact CNF using the archived voltages and arithmetic
paths. The [RUP checker](check_rup.py) independently checks 460
additions and the final contradiction. The pinned Lean 4.19.0 LRAT
checker separately checked 877 actions. The changed-source verifier
against commit 5f979850 accepted the parity-cover Lean module,
including kernel replay and the endpoint axiom checks. The pinned Lean standard library LRAT checker validates the
refutation of that formula. The link from the arithmetic path cuts to
the generated CNF uses the replay and the construction above.

The 104 model records cover 102 distinct reachable transition tables.
Two one-bit models occur again in the two-bit trial because both
configurations explored the same lower-dimensional tag subspace.
The continuation includes the completed trials in its history and
skips previously tested transition tables up to reachable state
renaming before the arithmetic checks. No model has a compatible final
mask. All native products finished below the 1,500,000-vertex cap per
model. The table sizes of these covers do not provide a general
state-count exclusion. Trial c did not exhaust the two-bit family.

## Replay and continuation

From this directory, use pinned Lean 4.19.0 and Python 3 with NumPy.
The native replay also needs a C++20 compiler. The SAT modes use
CaDiCaL 2.1.3 with a 12-second limit per cover model, with the seed
specified in [trials.json](trials.json) incremented at each round.
The arithmetic replay requires no solver.

```bash
bash run.sh
bash run.sh native
CADICAL=cadical bash run.sh sat
CADICAL=cadical bash run.sh resume
```

The next branch uses two tag bits over base k52p72/001 and imports all
saved cover exclusions. If that branch saturates, give the two
directions different reachable tag signatures, or add a state split
with a different transition rule. Any positive candidate still needs
the original Boolean rows, the literal 196 checker result, and the
soundness application in pinned Lean.
