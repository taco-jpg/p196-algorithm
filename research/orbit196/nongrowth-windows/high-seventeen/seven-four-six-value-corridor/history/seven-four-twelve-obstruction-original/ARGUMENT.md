# Seven/four twelve obstruction

Status: SOURCE_ONLY_UNCOMPILED; author verification complete, independent peer pending.
Module: P196.Direct196Nongrowth.SevenFourTwelveObstruction
Public arities: 4 / 29 / 46. No actual24 source has been edited.

## Exact conclusion

The final full46 endpoint returns:
d i ≠ 12 ∧ f i ≠ 5 ∧ f i ≠ 14.

The current F room i < N is the only room premise. It derives strict
i+1 < N+2 for the E next-column growing equation, plus i+1 < N+3
for the D/U/R next-column nongrowing equations.

## Guard boundary

The imported existing DoubleLowGuard is applied to
(s i, carry s i + backCarry s (N+4) (i+1), z).
The first inlet uses the current lower carry plus the NEXT reflected carry.
The second inlet z remains unrestricted. The existing lower-S-one fact
excludes S values 7, 8, 17. No S-next guard or surrogate residue-only guard
is added.

## Current-column correlation

Root36 supplies U≤4, U+20=2D+afterDback, R=2U+afterUback.
D12 forces U4/afterDback0. The R9 alternative forces afterRback0,
Q9, then S7 or S8, contradicting the SAME guard.
The remaining R8 alternative forces afterUback0 and Q17 or Q18.
Q18 forces S17, again contradicting the SAME guard.
The exact surviving row is U4/R8/Q17/S16, with outgoing lower
D/U/R/Q = 1/0/0/1 and outgoing reflected D/U/R = 0/0/0.
Current Q reflected carry is one. Reflected-after Q and S remain free.

## Next-column contradiction

The SAME next D→U→R nongrowing maps, incoming lower D/U = 1/0,
and incoming reflected D/U/R = 0/0/0 imply Dnext≤1.

The other Root36 endpoint supplies current E14, outgoing lower-E one,
and current reflected-E one. The SAME next growing E→D map gives
Dnext + 10*(EnextLower+1) = Enext + 14 + 1 + EnextReflected.
The actual lower-carry bound 10*EnextLower≤Enext+1 gives Dnext≥4.
Both bounds concern the identical term d (i+1).

The retained Root36 equations A+6=D and F+1=A+9*backF, with A in 4..6,
show that either F5 or F14 would force the excluded D12 value.
No M phase is mentioned or removed by this local supplier.

## Verification scope

Eighteen new pure-Nat contracts, two binary cuts, and three exact
DoubleLowGuard specializations were checked symbolically.
All 210 author checks passed; 23 implications and 91 negated clauses.
Two complete construction outputs and two complete author reports agree.
The five copied private helpers remain literal Root36 declarations.
Root36 author152/linear517, prior DATA, and prior proof suites were not rerun.

This is source/API/arithmetic verification. Lean elaboration, native
compilation, original196 reachability, and an actual24 attachment are
outside this artifact. Root36 remains source-only; its independent peer
is a separate task and is not promoted by this author report.
