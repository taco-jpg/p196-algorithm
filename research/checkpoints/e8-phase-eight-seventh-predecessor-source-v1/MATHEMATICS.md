# Conditional seventh-predecessor and width7 boundary obstruction

## Status and exact premises

This is new, uncompiled Lean source. Its core module imports the pending
ExceptionalSixth source and therefore also retains the pending FifthCell,
ThirdFamily, and SuffixBridge providers. The original Phase8 theorem is
separately accepted. No executable623 context is asserted. A separate,
small corollary imports the already accepted SmallWidth theorem; its
original object is not silently inserted into the core input.

One positive integer k and one history R supply the original
ReturningRightCaps (304*k) R premise. The new branch explicitly assumes
the Phase8 fifth-last coefficient is10, the fourth-last is6 or15, and
the third/second-last coefficients are independently5 or14. There is no
neighbor equality, Phase9 reference-suffix premise, or occurrence claim.
The accepted Phase8 endpoint supplies the last coefficient10.

## Generic predecessor equations

Let w=(R0).length and N=8+w. In the main endpoint w>=7. The new coordinate
p is the Phase8 coefficient at N-7, with actual entering carry epsilon.
The immediately following coefficient q at N-6 is18 by ExceptionalSixth.
Its actual entering carry is delta=(p+epsilon)/10. All carries below are
actual lowAt or highAt scans of the same complete source row.

The previously reviewed pending profile also supplies Phase9 fifth-last
value10 with entering carry1, and Phase11 fourth-last entering carry1.
The FifthCell image equation supplies Phase9 fourth-last value7. These
facts fix the relevant reverse carries by the accepted high_succ law:
H8 at q is1; H9 after the fifth-last10 is0; H9 before that10 is1.
Consequently Phase10 fifth-last is1, whose reverse carry is0.

Use u/nu for the Phase9 sixth-last cell and its entering carry, U/s for
the Phase10 sixth-last cell and its entering carry, J for the next
Phase10 inlet, and Y/t for the Phase11 fifth-last cell and its inlet.
The exact local equations are

    delta=(p+epsilon)/10
    u=(18+delta)%10+(p+1)%10
    (u+nu)/10=1
    U=(u+nu)%10+(u+1)%10
    J=(U+s)/10
    Y=(1+J)%10+U%10
    (Y+t)/10=1.

Here p<=18 and epsilon,nu,s,t are binary. The two quotient-equals1
conditions are actual successor carry links; neither is an independently
chosen inlet. Edges8,9,10 all have the original crop0. Their complete-row
coordinates are N-7 through N-4, strictly inside the row at the displayed
width. No Nat subtraction is used without the corresponding width bound.

The resulting necessary profile is:

| p | u | nu | U | J | Y | t |
|---|---|---|---|---|---|---|
| 4 or13 | 13 | 1 | 8 | 0 | 9 | 1 |
| 5 or14 | 14 | 0 | 9 | s | 10+s | binary |
| 18 | 18 | 0 | 17 | 1 | 9 | 1 |
| 18 | 18 | 1 | 18 | 1 | 10 | binary |

In all rows delta=p/10; epsilon and s keep their actual binary values.
These are necessary projections, not witnesses that a return exists.
The isolated scalar corroboration checks the displayed equations only;
it is not a graph census, compiler execution, or proof acceptance.

## Width7 and the actual bulk boundary

At width7, p is the first cap coefficient at complete-row index8. The
fixed accepted word at phase8 has last coefficient0 and actual forward
inlet0. The phase9 fixed word has actual forward inlet1. The exact
phase8 full-window equality maps the seven-cell cap to these possibilities:

| p | necessary Phase9 cap |
|---|---|
| 4 or13 | [4,13,10,7,11,10,6] |
| 5 or14 | [5,14,10,7,11,10,6] |
| 18 | [9,18,10,7,11,10,6] |

The first row has actual inlet nu=(4+1)/10=0, contradicting the generic
profile's nu=1. Hence the public necessary-cap endpoint retains exactly
the other two lists. Neither list is asserted to satisfy Accept.

The larger list has reverse exit1 into the last bulk coefficient10 at
phase9. Its full window produces0+1=1 at complete-row index7, while
the actual target bulk word requires0 there. Applying getD7 to the
actual Accept window equality gives1=0. This is the earliest boundary
contradiction used in the proof.

For the smaller list, exact full-window equalities propagate only the
same actual history's cap through the following rows:

| phase | necessary cap |
|---|---|
| 9 | [5,14,10,7,11,10,6] |
| 10 | [12,9,1,16,3,1,13] |
| 11 | [3,2,11,8,10,4,5] |
| 12 | [7,5,2,18,0,9,10] |
| 13 | [7,12,7,11,9,10,0] |
| 14 | [16,4,16,3,0,1,1] |
| 15 | [7,11,11,10,3,1,2] |
| 16 | [3,4,1,7,2,4,10] |
| 17 | [10,7,5,8,9,6,5] |
| 18 | [0,15,10,16,18,12,10] |
| 19 | [7,6,7,8,16,12,4] |

The phase15 step retains its true crop1. Its raw coefficient at source
index8 is16, which becomes the last target bulk coefficient at index7.
The actual raw terminal10 becomes the last cap coefficient of phase16.
This is a full-window calculation, not an unshifted-tail shortcut.

At edge19 the cap reverse exit is0. The last bulk coefficient is7,
with actual forward inlet1, so its actual raw output at index7 is
(7+1)%10+(7+0)%10=15. The fixed phase20 bulk requires16. Applying getD7
to that same full-window equality gives15=16.

The source therefore excludes this explicit branch at width7. Earlier
cap-only observations about a crop15 mismatch for the larger alternative
and a terminal20 mismatch for the smaller alternative are retained as
exploratory history only; the final source uses the earlier index7
contradictions at edges9 and19.

## Accepted small widths and the separate corollary

The accepted theorem
EightBulkSmallWidthExclusion.no_returning_right_caps_of_width_le_six_all_cuts
excludes widths<=6 for every cut. The new corollary applies it at cut0
using the accepted PrefixReturn.cut_zero_return adapter, then combines
that old result with the new conditional width7 exclusion. Its conclusion
is width>=8 for the same explicit exceptional Phase8 branch.

No old small-width arithmetic, certificate, native object, replay, or
acceptance is regenerated. The separate corollary's SmallWidth object
admission and complete transitive input metadata remain null. Core-only
execution does not depend on admitting that separate accepted object.

## Verification boundary

All reference sources, complete102 original records, source types,
actual coordinate suppliers, and literal-frame spans are preserved.
The four new public endpoint types retain k>0, the same R and304*k return.
The core's generic width>=7 and the width7 specialization are distinct.
The new source uses bounded arithmetic tactics and kernel-reducible
finite window equalities, with unchanged4000000 heartbeats and1000
recursion depth. No elaboration, compilation, timing, resource success,
same-object replay, or axiom audit is claimed.
