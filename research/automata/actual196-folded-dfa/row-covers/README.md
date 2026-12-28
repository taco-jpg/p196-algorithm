# Learning transition rows from prefix conflicts

**The decimal 196 conjecture remains undecided.** The search applies to
Boolean folded automata with the original seed, safety and successor closure.

## Refinement

The [previous observed-prefix search](../prefix-covers/README.md) adds
individual equal-output constraints when two observed prefixes choose the
same input letter and have the same labeled source. This search resumes its
112 rounds of pair constraints. A conflict now activates an entire family
of transition rows indexed by the projected source state and the input letter.

For each source slot in the fiber, a new one-hot row selects an active slot
from the target fiber. Every observed edge in that row family must agree
with the selected destination whenever its source label chooses that row.
Later arithmetic witnesses can introduce more observed edges. They receive
the same constraints whenever their family is already active.

Every deterministic refinement supplies these choices for its active states.
An unused source slot can choose any active destination in the correct
fiber, which exists by the fiber minima. This is a necessary constraint.
Once the observed labels are consistent, the
[existing completion theorem](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/ObservedPrefixCompletion.lean)
justifies choosing the rest of the transition function. Each resulting
candidate is then subjected to the native carry-quotient computation,
including all admissible widths. Independent arithmetic replay verifies its
paths to forbidden terminal cells. These paths exclude every possible
choice of accepting masks for that table.

## Outcomes

The unrestricted search over the fixed 45-state quotient allowed up to
72 states. It checked nine new tables, with 144 arithmetic refutations.
The first solve of the ninth formula reached its 24-second limit.
A longer solve of the identical formula returned SAT, and its table was
rejected by 16 new arithmetic paths. The search then stopped at its
checkpoint. The requirement of at least 72 states over that quotient
continues to be the strongest established bound.

Over the fixed 49-state quotient, the row-family search used a budget of
66 states. In 48 rounds it activated 190 distinct row families and
checked 16 previously untested 66-state tables. It archived 256 arithmetic
paths from the complete computations. This run reached its round limit.
The requirement of at least 66 states over this quotient is unchanged.

## Reproduction

Run from this directory with Bash and Python 3.12. Native replay also uses
a C++20 compiler. The SAT driver uses CaDiCaL 2.1.3 from the pinned Lean
4.19.0 toolchain. Wall-clock limits may affect synthesis replay.

```bash
bash run.sh
bash run.sh native
LEAN=/path/to/lean-4.19.0/bin/lean bash run.sh lean
CADICAL=/path/to/cadical bash run.sh sat
CADICAL=/path/to/cadical bash run.sh resume
CADICAL=/path/to/cadical bash run.sh resume-edge
```

The default replay validates the exact DIMACS trail, candidate tables and
arithmetic paths. The native replay also regenerates the complete
carry-quotient reports. The two continuation commands respectively resume
the learned row families and restart the unrestricted budget search with
all newly archived witnesses over the 45-state projection.
