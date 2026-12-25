# Six-edge fourth-coordinate correlation

Status: mathematical argument and complete Lean source; native verification pending.

## Exact statement

Let x0,...,x6 be fourth coefficients of the SAME consecutive folded rows.
Let bj be the actual carry at width(j)-4, with 0<=bj<=1.
Under the already established third-coordinate sequence
9,18,17,16,14,9,9 and clock 0,1,0,1,0,0, the physical recurrence gives

x0+b0 < 10,
x1 = 2*x0+b0,
x2 = (x1+1)%10 + 8 + (x1+b1)/10,
10 <= x2+b2,
x3 = (x2+1)%10 + (x2+b2)%10,
x4 = (x3+1)%10 + 6 + (x3+b3)/10,
10 <= x4+b4,
x5 = (x4+1)%10 + (x4+b4)%10,
10 <= x5+b5,
x6 = x5%10 + (x5+b5)%10.

Every xi is at most18. Division is natural-number division.
Together with the existing independent supports
x0 in {2,4,6,8,9} and x6 in {4,5,6,7,9}, these equations force:

| Initial x0 | Possible same sixth-row x6 |
| --- | --- |
| 2 or6 | 4,5,9 |
| 4 or8 | 9 |
| 9 | 4,5,6,7,9 |

This is a13-pair restriction, stronger than the Cartesian product of the
two existing five-element supports. It does not assert occurrence in196.

## Physical derivation

The high carry entering coefficient3 is floor((xj+bj)/10), by the accepted
folded_carry_transition at index3. All widths are at least4: width3 would
identify initial coefficients0 and2 by symmetry, contradicting7 versus
{9,17,18}; accepted width_lower_potential at initial head7 preserves the
width4 bound at every later index.

The actual low carries at indices2 and3 are, respectively:
(0,0),(0,1),(1,1),(0,1),(0,1),(0,0).
The accepted folded_emission_no_overflow gives both third and fourth
coordinates on the four nongrowing edges. Its third-coordinate equations
force the high-carry values0,1,1,1 at rows0,2,4,5. Those are precisely the
four displayed inequalities. On the two growing edges, combine
folded_emission_overflow with folded_delay_update at index2. Its delayed
digit is (third + high-carry)%10, giving the constants8 and6 above.
No predecessor row or carry is chosen independently.

## Arithmetic argument

For initial2, the first two transitions force x2 in {13,14}; the third
forces x3 in {7,8,9,10}. The x4+b4>=10 condition removes the x3=9/10
branches, leaving x4 in {14,15}. Initial6 gives x2 in {12,13},
x3 in {5,6,7,8}, and x4 in {12,13,14,15}; the next high-carry condition
removes the cases below14.

For initial4, x2 is17 or8 or9. The x2+b2>=10 condition removes8.
The9 branch forces x3=0 and then x4=7, contradicting x4+b4>=10.
The remaining branch gives x4 in {13,14}; the next condition retains14.
Initial8 gives x2 in {16,17}, x3 in {13,14,15,16},
and x4 in {11,12,13,14}; again the next condition retains14.

If x4=14, then x5 is9 or10. The9 branch requires b5=1 and gives x6=9;
the10 branch gives x6=0 or1, excluded by the existing terminal support.
If x4=15, then x5 is11 or12, giving x6 in {2,3,4,5}; terminal support
retains4 or5. Initial9 retains the existing five-valued support.

## Scope and provenance

The13 pairs were projected from the already saved268 exact paths in
f0449dd616d30897e6d02bf98a52275522ca1f73; no inverse generation, new graph
search, or repetition of the9728-input computation occurred.
The new arithmetic Lean theorem imports only accepted Foundation and
proves the displayed conditional relation with omega.
The independent exact-candidate joint theorem is being authored separately.
A full SAME physical-history wrapper is in progress; the arithmetic
conditions are not yet represented as an accepted physical producer.

Existing scalar/physical2/2 gate sources remain unchanged.
