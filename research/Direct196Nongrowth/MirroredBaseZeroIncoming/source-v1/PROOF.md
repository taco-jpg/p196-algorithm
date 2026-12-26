# Matched base-zero incoming column

Status: complete Lean source; independent review 和 native verification pending.

## Exact scope

Use the SAME admissible rows a, e, u, with A→E→U growth,
E=A+1, L=E+1, followed by three nongrowth rows.
Set p=k+1. Retain k+1<A, the actual current Q_p=9,
the U/T/R low cuts (0,1,0), 和 reflected cuts (1,0,1).

The incoming A frame is a_k=0+9*alpha with low_A(p)=alpha.
The incoming E frame is e_k=8+9*epsilon with low_E(p)=epsilon.
Both alpha 和 epsilon are the actual reflected carries.
This describes matched A0/A9; an A9 frame with unequal low/back cuts
does not satisfy this interface.

## Derivation

The existing actual column transport supplies

a_p + beta = e_p + 10*low_A(p+1),

e_p + back_E(p) + 8 = u_p + 10*low_E(p+1).

The existing regular range lemma at base0 gives e_p≤10.
The existing actual current-Q9 point theorem retains its complete
four-row U/T/R profile, including every outgoing carry. Its U cover
is {9,12,13,14}.

For e_p≤8, both E quotients are zero, so u_p=e_p+8.
Only e_p=1,4,5,6 remain. At e_p=9, the two actual carry bounds
leave u_p in {7,8,17,18}; this contradicts the retained U cover.
At e_p≥10, the upper bound forces e_p=10. Both E quotients are one
和 u_p=9. Hence e_p≥1 is derived.

| u_p | e_p | E back | E next low | Complete A consequence |
| --- | --- | --- | --- | --- |
| 9 | 1 | 0 | 0 | a_p=1+9*beta; low_A(p+1)=beta |
| 9 | 10 | 1 | 1 | a_p=9; beta=1; low_A(p+1)=0; alpha=0; A inner=1 |
| 12 | 4 | 0 | 0 | a_p=4+9*beta; low_A(p+1)=beta |
| 13 | 5 | 0 | 0 | a_p=5+9*beta; low_A(p+1)=beta |
| 14 | 6 | 0 | 0 | a_p=6+9*beta; low_A(p+1)=beta |

For offsets1,4,5,6, reuse the unchanged incoming_a_base scalar.
For E10, rewrite a_p+beta=10+10*low as
a_p+beta+3=13+10*low, then reuse the literal private
base_three_thirteen_boundary body from the reviewed base3 source.
The original helper name, statement 和 proof remain exact.

## Relationship to the guarded base2 pair

The reviewed guarded base2 pair retains an E8/A0 or E8/A9 matched
terminal alternative. This endpoint supplies a current-coordinate
continuation only when its own current Q9 和 room premises hold.
The base2 terminal E17/base7 和 E17/base9 alternatives remain
covered by the existing regular-base interface; no arm is removed.

No successor U9 guarantee, additional selected-exit relation, or
unbounded recurrence is asserted. No actual-parent chain is rebuilt.

## Evidence

Seven private helpers are copied from the reviewed base2 source;
the offset-ten boundary is copied from the reviewed base3 source.
The complete point profile is reused through its public actual-carry
endpoint. The packet contains the source, full31-argument audit,
metadata, generator, author checker, literal source contexts, copy
manifest 和 source provenance. No Lean process or assignment search
was run for this source.
