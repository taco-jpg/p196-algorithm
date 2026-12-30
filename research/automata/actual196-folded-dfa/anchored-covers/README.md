# Anchoring states by arithmetic witnesses

**The decimal 196 conjecture remains undecided.** A passing actual-196
Boolean folded DFA that refines [the fixed 45-state quotient][base45]
must have **at least 73 states**. The exclusion is specific to this
quotient.

## Fiber capacities and state names

The 24 existing quotient tables were scanned using 4,163 single-pair
arithmetic witnesses derived from the archived forbidden paths. A witness
requires two prefixes to end at different states in every passing DFA.
A clique of such pairs gives a lower bound on the number of states in
their common quotient fiber. Prefixes may be shortened by removing a
common final block because equal states before that block imply equal
states after it.

New or expanded cliques increased six sums of minimum fiber capacities:

| Quotient | Previous | New |
|---|---:|---:|
| `k45p72/000` | 63 | 64 |
| `k50p48/003` | 63 | 64 |
| `k52p72/003` | 61 | 62 |
| `k64p72/001` | 71 | 72 |
| `k64p72/002` | 70 | 71 |
| `k64p72/003` | 71 | 72 |

The selected cliques and their arithmetic witnesses are recorded in
[cliques.json](cliques.json). The replay reconstructs them from the
archived paths.

For the budget search, let a noninitial fiber have a witnessed clique of
size `m`. In every passing refinement those `m` prefixes arrive at
distinct states. Permute the active slot names in the fiber to send those
states to slots `0` through `m - 1`, extending the assignment arbitrarily
over the other active slots. Apply the permutation to both the sources
and destinations of the transition table. This preserves the projected
quotient, the total state count, the run on each word up to the same
renaming, and every acceptance decision after renaming the accepting
states. The initial fiber keeps its existing names. Thus the SAT search
can fix those prefix labels while retaining a representative of every
possible passing refinement.

## Exact 72-state exclusion

The solver allowed eight extra slots beyond the 64 mandatory ones. It
started with 1,315 distinct arithmetic cuts. The full carry-quotient
checker rejected both new 72-state tables, yielding 32 arithmetic paths
to forbidden cells. The next formula was unsatisfiable. Its SHA-256 is
`c32484c5a45dc85a65f80908b52faf6378c81823fa1fc7ecc86ad1e386ec164f`.

The [exact LRAT refutation](proofs/anchor-72.lrat.xz) passed an independent
RUP checker and Lean 4.19.0's LRAT checker. The latter accepted 100,477
actions. The formula reconstruction checks all new candidate tables and
arithmetic paths. The implication from this formula to the fixed-quotient
state bound uses the arithmetic cuts, the [total-state budget encoding][budget]
and the state renaming argument above.

## Continued 66-state search

Separately, the [learned row search][rows] over the fixed 49-state quotient
resumed from round 48. Another 18 rounds produced 12 new tables and 192
arithmetic paths. The run reached its round limit. Its exact continuation
is recorded as a delta over the previous archive. The 66-state budget
for that quotient remains unresolved.

## Reproduction

From this directory, run:

```bash
bash run.sh
bash run.sh native
LEAN=/path/to/lean-4.19.0/bin/lean bash run.sh lean
CADICAL=/path/to/cadical bash run.sh sat
CADICAL=/path/to/cadical bash run.sh resume
```

The default mode reconstructs the fiber witnesses and exact formulas,
replays both sets of arithmetic paths, and checks the compressed SAT
refutation. Native replay also re-runs the complete carry computation.
Lean replay additionally runs the pinned LRAT checker on the reconstructed
72-state formula. Synthesis replay uses CaDiCaL 2.1.3 and timed solves.
The final command permits up to 73 states over the same 45-state quotient
and supplies the new arithmetic paths to the solver.

[base45]: ../shortest-terminal-paths/models/k45p72/000.json
[budget]: ../budget-covers/README.md
[rows]: ../row-covers/README.md
