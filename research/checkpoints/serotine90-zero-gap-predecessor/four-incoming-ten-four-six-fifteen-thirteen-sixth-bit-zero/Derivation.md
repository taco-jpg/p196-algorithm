# Masks28 和60: the shared six-column obstruction

This is the analytic counterpart of the selected source-only full31 theorem.
All rows below refer to the supplied physical chain w → v → u → q → t.
The target width satisfies T≥7, e≤1, 和 its first six coefficients are
[10,4,6,15,13,7+9e]. The seventh coefficient is unrestricted.

For an admissible row a of width K, write low_j=carry a j 和
high_j=carry a(K-j). Actual carries are bits, coefficients are at most18,
和 the reflected recurrence is high_j=(a_j+high_(j+1))/10.
For a nongrowing edge, the emitted coefficient C_j satisfies
C_j+10(low_(j+1)+high_j)=2a_j+low_j+high_(j+1).
For a growing edge at j≥1 it is
(a_j+low_j)%10+(a_(j-1)+high_j)%10.

## Forced clocks

A growing q→t would emit10,4 from q0=9,q1=14,low2=1.
The existing private10/4 third-cell arithmetic, supplied output6, forces q2=1
or q2=10. The next delayed remainder is at most2, so the fourth emitted
coefficient is at most11. This contradicts t3=15. Thus q→t is nongrowing.

The first two nongrowing cells give q0=5,q1=2. Public25137 rules out growing
u→q. The resulting u0=2,u1=11 lets public5207 act on the SAME w→v→u chain;
it supplies v nongrowing, w growing, 和 the actual first oldest carry alternatives.
The width equalities are Q=T, U=Q, V=U, W+1=V. Hence W≥6 without an extra
caller guard, so every delayed contribution through output5 is physical.

## Nongrowing profiles

Six cell equations on q 和 u, then four further cells on v, give:

| Row | Coefficients0..5 | Low cuts0..6 | Reflected cuts0..6 |
| --- | --- | --- | --- |
| q | [5,2,3,7,16,13+4e] | [0,0,0,0,0,1,1] | [0,0,0,0,1,1,e] |
| u | [2,11,1,3,18,6+2e] | [0,0,1,0,0,1,0] | [0,1,0,0,1,0,0] |
| v | [1,5,10,11,8,13+e] | [0,0,0,1,1,0,1] | [0,0,1,1,0,1,0] |

Each cut is the carry of that actual row at its displayed position.
The e=0/e=1 splits remain inside ordinary Lean arithmetic; they do not
introduce a census or a substitute predecessor.

## The growing sixth bound

Public5207 supplies w1=4+9a 和 low_w2=a for an actual bit a.
Write b=high_w2, c=high_w3, d=high_w4. Growing emissions10,11,8,
together with their reflected recurrences, successively force

w2=6+9b, low_w3=b;
w3=5+9c, low_w4=c;
w4=3+9d.

Since high_w5≤1, the delayed part of output5,
(w4+high_w5)%10, is at most4. Its ordinary part is at most9.
The full SAME w→v join therefore gives v5≤13. The previous table gives
v5=13+e, so e=0.

## Scope 和 saved-data qualification

The saved graph records mask28 through [1,5,10,11,8,14,2] 和 mask60
through [1,5,10,11,8,14,4] or [1,5,10,11,8,14,9], with empty next frontiers.
The proof uses only the common first six columns 和 actual admissibility/joins.
Neither stored inverse algorithm was run. No local survivor is asserted to
realize a full admissible row or an actual196 orbit row.

Existing full32 addresses sb=1; CG mask48/mask16 address another branch.
This theorem handles sb=0, sc=sd=1 in a later SAME-row attachment, selecting
se=0 while leaving sf free. The current artifact supplies only the generic proof,
its full imported statement, 和 exact source provenance. Native verification is pending.
