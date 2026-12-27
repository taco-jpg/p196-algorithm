# A local clock/profile restriction in the remaining family

Consider the supplied SAME physical edge q→t, with admissible q of width Q,
nextWidth(q,Q)=T≥8, 和 the complete finite-column equality. Let e,f≤1 和
t[0..6]=[10,4,6,6,13,7+9e,8+9f].

For source q, use low_j=carry q j 和 high_j=carry q(Q−j). Admissibility gives
q_j≤18, actual carry bounds≤1, 和 high_j=(q_j+high_(j+1))/10.
For a nongrowing edge,
t_j+10(low_(j+1)+high_j)=2q_j+low_j+high_(j+1).
For a growing edge at j≥1,
t_j=(q_j+low_j)%10+(q_(j−1)+high_j)%10.

## Nongrowing branch

The seven actual cell equations give exactly:

| Quantity | Ordered values |
| --- | --- |
| q coefficients0..6 | [5,2,3,3,6,13+5e,13+5f−10e] |
| lower cuts0..7 | [0,0,0,0,0,0,1,1−e] |
| reflected cuts0..7 | [0,0,0,0,0,1,1−e,1−f] |

The Nat subtraction is harmless: the bit bounds give13+5f−10e≥3.
The nongrowing width is Q=T.

## Growing branch: common ports

The growing outer equation with target10 forces q0=9 和 low1=0.
Reflected recurrence gives high1=1. The existing literal10/4 scalar law
then forces q1=14 和 low2=1. Define the actual reflected cuts
a=high2,b=high3,c=high4,d=high5,z=high6,r=high7.

The target third6 gives q2=1+9a,low3=a. Its fourth6 gives
q3=5+9b,low4=b. Its fifth13 gives q4=8+9c,low5=c.
Thus the first five source coefficients 和 first six lower cuts are fixed
in terms of actual reflected bits. All six a/b/c/d/z/r bounds are retained.

## Sixth bit zero

When e=0, the target sixth is7. Its delayed contribution is
(q4+d)%10=8−c+d. Nonnegativity of the ordinary contribution forces
c=1,d=0. The ordinary remainder is then0, so q5=9,low6=1.
The reflected recurrence d=(q5+z)/10 gives z=0.

The seventh emission is8+9f=(q6+1)%10+9. This forces f=1.
Since z=(q6+r)/10=0, the actual coefficient is q6=7, with low7=0.
The complete growing prefix is therefore
[9,14,1+9a,5+9b,17,9,7],
with lower cuts[0,0,1,a,b,1,1,0] 和 reflected cuts[1,1,a,b,1,0,0,r].
A source width Q=7 would identify low7 with the terminal growing carry1;
hence Q≥8 is derived inside this arm. No room premise is added.

In particular the target e=f=0 branch cannot grow. The branch e=0,f=1
(mask40) may use either clock, but its growing predecessor has this exact suffix.

## Sixth bit one

When e=1, the target sixth16 gives q5=8+9d,low6=d.
The seventh actual emission 和 reflected recurrence give
q6=9f+9z,low7=z. The complete lower array is[0,0,1,a,b,c,d,z],
while the reflected array is[1,1,a,b,c,d,z,r].

For f=0, the ordinary remainder forces z≤d, while the reflected recurrence
forces z≤r. For f=1, those same equations instead force d≤z 和 r≤z.
These preserve the correlations between physical cuts. They neither choose
an arbitrary last bit nor discard the ordinary-nine case.

## Evidence boundary

The saved first-edge lists for masks8/24/40/56 agree with these necessary
profiles. Root's saved depth4 extract also records both first-clock possibilities
for24/40/56. This source does not promote those local lists to admissible
completions, actual196 occurrence, or a global invariant. It uses only actual
admissibility, full supplied joins, 和 accepted Foundation laws.
