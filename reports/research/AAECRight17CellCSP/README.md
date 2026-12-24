# RIGHT17 full physical coefficient/carry search

This capsule records a computational search for a right cap in the original
228-step system, with seventeen free coefficients in each row and rotation zero.
Every row is independent until the original physical transition constraints and
the final-to-first edge are applied. Both digit normalizations, the shared
coefficient variables, the original collars, the selected pads, the suffix guard,
and the actual target crop are retained.

## Observed initial propagation

The frozen model has 21,907 variables and 22,116 factors. The first propagation
pass completed 27,998 factor revisions in an observed 1,114 milliseconds. It
removed 19,004 domain values and left 46 of the 3,876 coefficient cells singleton.
It reached a nonempty arc-consistent fixed point. No complete physical cap or
contradiction was obtained.

These counts describe the actual JavaScript computation. They are not a new
Lean exclusion theorem. A candidate must pass the separate full physical
validator and the existing Lean `rightRowsB` checker before acceptance.
A rejected branch remains computational until an appropriate Lean certificate
is checked.

## Reproduction and continuation

`HANDOFF.json` contains the exact source, input, review, fixture, model, and
checkpoint hashes. `checkpoints/000000.json` is the initial board;
`checkpoints/000001.json` is the complete first residual, including the domains,
queue state, removal trace, counters, and predecessor reference. The saved
model fixes all variable and factor identities. Read the branch continuation's
own contract and checkpoint before resuming it; the original propagation pass
must not be restarted as new research.

The redundant exact-nine constraint in this frozen model uses the actually
accepted source9e5/object3b59/report51520f. Later one-sided proof work does not
silently change this model. The search is distinct from the missing Packet12
CNF, from the older Packet09 run, and from other owners' wider cap searches.
No SAT/UNSAT statement about those earlier inputs is made.

P196 is unresolved. This capsule has no First228 witness, compatible cap pair,
decimal Lychrel witness, or proof about seed196.
