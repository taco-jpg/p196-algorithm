# Total-state budgets for two actual-196 quotient tables

**Decimal 196 remains undecided.** These checked exclusions apply to
passing refinements projecting onto two specified base transition
tables from the [shortest terminal paths checkpoint](../shortest-terminal-paths/README.md).

| Prescribed base | Reachable base states | Witnessed minimum fiber sum | Largest excluded total | Required total |
| --- | ---: | ---: | ---: | ---: |
| k45p72/000 | 45 | 63 | 70 | At least 71 |
| k50p48/000 | 49 | 62 | 65 | At least 66 |

The new bounds allow arbitrary deterministic maps on each base edge.
Different base states may have different numbers of refining states.
The bounds are conditional on the named quotient. They do not raise
the general lower bound for the actual decimal 196 checker.

## Complete representation under the budget

The earlier [clique certificates](../color-covers/cliques.json) give a
verified minimum number of states in each base fiber. A refinement
preserves the base start state and commutes with reading each letter.
Each reachable base state consequently has a nonempty fiber. The
state counts of these fibers add to the total.

With budget (k) beyond the witnessed minimum sum, each fiber may have
zero through (k) extra slots. Every reachable refinement under the
budget fits in this representation. Relabel the states in each fiber
as consecutive slots, putting the initial state in slot zero. Extend
the transition rows arbitrarily on unused slots. An active row cannot
target an inactive slot. This guard is omitted when both activation
literals are identical, because the guard is then a tautology.

A sequential count constraint bounds the number of extra active
slots across all fibers. At prefix position (i), the indicator at
threshold (j) records whether at least (j) extra slots have been
activated so far. Propagation retains every reached threshold and
advances it when the next slot is active. The last indicator for
threshold (k+1) must be false. Any assignment under the budget can
satisfy these implications by assigning the actual prefix counts.
Conversely the implications force threshold (k+1) after any sequence
with too many active slots.

## Arithmetic constraints and proof checks

The encoding propagates the tag through every substituted prefix in
a saved arithmetic path. Each path starts at 196 or at one of its
exact iterates. If all its equal-center substitutions preserve the
DFA state, closure forces acceptance of a forbidden palindrome
predecessor. The encoding therefore requires at least one
substitution to change state. Each saved new model also underwent
the full carry-product check below its 1,500,000-vertex cap. Exact
row assignments are blocked only after a checked refutation or a
match to a previously rejected reachable table. The rows determine
the reachable table independently of activity flags.

The replay reconstructs every logged CNF and independently verifies
the archived LRAT refutations. Pinned Lean 4.19.0 also checked the
proofs for the 70- and 65-state exclusions. The published
positive-slack formulas use sequential counts and omit the
tautological guards. An exploratory version used direct subset
clauses and retained those guards, which prevented the Lean clause
converter from preserving the original identifiers. Its replacement
preserves the budget semantics.

The experiment also continued the earlier three-tag color search
and tested intermediate budgets. In total it preserves 49 newly
refuted tables and 784 arithmetic paths. The ternary color trial
timed out after ten tables. The 66- and 68-state trials over the
49-state base reached their model limits. The 70-state trial over
the 45-state base ended in a checked contradiction after seven
models whose refutations are included.

## Replay and continuation

Python 3.11 or newer with NumPy runs the arithmetic and exact CNF
replay. The Lean pass uses pinned Lean 4.19.0. The native pass
requires a C++20 compiler. CaDiCaL 2.1.3 runs the bounded searches
with the per-trial limits in [trials.json](trials.json). Each LRAT
proof was generated with
`cadical -q --plain --lrat --no-binary FORMULA.cnf PROOF.lrat`
and compressed losslessly with xz.

```bash
bash run.sh
bash run.sh lean
bash run.sh native
CADICAL=cadical bash run.sh sat
CADICAL=cadical bash run.sh resume
```

The resume command tries up to 71 states over `k45p72/000`, carrying
forward every saved exclusion. A next experiment on the other
quotient can continue at 66 states, which remains open. A positive
candidate still requires the literal
`Agent104.DFASafety.checkBooleanCertificate196` check and its
soundness application to the original decimal-196 conjecture.
