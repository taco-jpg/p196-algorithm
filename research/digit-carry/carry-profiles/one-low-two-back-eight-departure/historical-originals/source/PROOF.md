# Exact U8 departure from the one-low/two-back boundary

## Status and scope

This is a source-only Lean candidate. Its three public endpoints and complete
expanded imported audit have been regenerated and checked with a data-only Node
program. No Lean compiler, kernel checker, provider-original collector, ref
operation, or theorem admission was run for this package.

The direct import is `P196.Direct196Nongrowth.OneLowTwoBackBoundary`. Its owner
reported all three native stages and all six endpoint audits successful; the
independent admission was still pending when this author packet began. This
package preserves the exact successful source body from the existing saved
review input and does not independently recollect or admit that original run.

The new module is
`P196.Direct196Nongrowth.OneLowTwoBackEightDeparture`.

## Exact public scope

| Endpoint | Arguments | Result |
|---|---:|---|
| `actual_low_zero_one_one_back_zero_zero_one` | 15 | Actual low011/back001 point, four correlated rows and all outgoing low cuts |
| `physical_eight_departure` | 27 | Complete U8/Q9 departure with both current E aliases and both following E aliases; following room and cover explicit |
| `selected_eight_departure` | 32 | SAME selected index, original selected Q exit and full Q9 prefix, current equality or a strict one-step advance, derived room, and every following equality exit |

`ImportedAudit.lean.txt` expands all six local predicates and the imported
`BoundaryRows` predicate in its complete public type examples. The audit ends
with the three exact fully qualified axiom requests. No partial-type check is
substituted for these examples.

## The new local point

At the next position, the actual low carries are U/T/R = 0/1/1 and reflected
carries are 0/0/1. Let x,y,z,q be the SAME U/T/R/Q coefficients and eta,theta,phi
their actual inner reflected carries. The three nongrowing emission equations
and the four-way Q cover imply exactly the following rows:

| U | T | R | Q | inner U | inner T | inner R | outgoing lows |
|---:|---:|---:|---:|---:|---:|---:|---|
| 3 | 6 | 14 | 9 | 0 | 1 | 0 | 001 |
| 3 | 6 | 14 | 10 | 0 | 1 | 1 | 001 |
| 3 | 7 | 15 | 11 | 1 | 0 | 0 | 001 |
| 3 | 7 | 16 | 14 | 1 | 1 | 1 | 001 |

The proof is deductive. Reflected U carry zero gives x+eta<10, hence
y=2*x+eta. Reflected T carry zero bounds y by9. The y=9 case forces z=9 and
q=0 and is excluded by the Q cover. Otherwise z=2*y+1+theta. Reflected R carry
one bounds z between9 and18; z=9 again gives q=0. For z>=10 the final emission
is q+20=2*z+1+phi. The four Q alternatives then give the four rows above.
The author program verifies the equations on these supplied rows only. It
does not enumerate possible assignments or assert orbit realizability.

## Incoming E correlations

The current U8 point is attached to the SAME growing E row, with
L=E+1, previous E=8+9*previous E-back, and current E-low equal to that previous
E-back. The actual growth and column equations give

    e_i + Eback_i = 10 * Elow_(i+1).

Both possible current profiles remain in `EightAncestor`:

* E_i=0, E-back_i=0, next E-low=0.
* E_i=9, E-back_i=1, inner E-back=1, next E-low=1, previous E=17,
  previous E-back=1 and current E-low=1.

The following U3 therefore reuses the existing exact `matched_e_step` helper
with base0 and offset3. It gives following E=3+9*E-back and matching next
E-low/E-back. Thus following E is3 or12. The current E9 arm already fixes
the following E-back to1 and consequently gives following E12 specifically.
No E alias is selected silently.

## Room and selected equality

The standalone physical endpoint keeps i+1<E as a real hypothesis.
The selected endpoint derives it without a new actual-orbit premise.

The original coefficient u0=1, admissibility and U/T nongrowth give T0<=3
and R0<=7, so actual R-low1=0. In the strict current branch i+1<=selected<L.
If i+1 were not below E, L=E+1 would force L-(i+1)=1. That contradicts the
actual R reflected carry1 supplied by the current U8 row. This also handles
the boundary collision rather than assuming extra room.

The endpoint retains i=selected separately, with all current Q10/11/14 rows.
In the strict current branch it retains i+1=selected separately, with all
three following Q10/11/14 rows. Only when i+1<selected does the preserved
prefix select the Q9 row. The exact selected rank decreases by one in this
one-step branch. This is not an induction or a recurrence claim.

## Reuse and actual-history binding

The Root `actual_matched_eight_strict` endpoint is reused directly; its table
is not re-proved. Its two private row-transport helpers are copied literally.
Three exact private E-balance helpers are copied from the source-only cc808
packet with that status retained in provenance. Their proof bodies are
unchanged.

In cc808, `ElevenSelectedAdvancedFrame` supplies `ElevenControlledFourteen`
at k and k+1<=selected. Set the new current i=k+1. This gives all current
low100/back011 ports, i<E, the matched previous E8/17 frame, and the SAME
selected prefix. Its original branch also supplies u0=1. The new endpoint
does not replace the original first-non9 witness n or its ordered prior
pairs: it introduces no existential index. A future caller may conjoin the
new result to that whole retained parent. No new actual13 wrapper is claimed
here.

## Remaining exact frontier

The strict following-Q9 arm is U3/T6/R14/Q9, with outgoing lows001,
reflected successors010 and matched E3/12. Those ports do not equal the
Root low100/back011 two-nine corridor. A fixed distance to the selected exit,
a return to an earlier frame, and any complete recurrence remain unproved.
