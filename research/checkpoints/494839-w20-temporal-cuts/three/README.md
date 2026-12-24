# Three further projected phase52 exclusions

Status: complete source-only Lean draft. Compilation, kernel replay, and axiom
audit are pending. No new census, solver, producer mutation, or build was run.
The previous two-cut source 876874b8 remains byte-identical and is not imported.

## Interfaces

Namespace: `W20ScalarT240.PrefixWindow45.SavedFiveThreeCuts`.

`caps_phase49_fourth_bounds` gives three conditional bounds for the SAME actual
row at b+49, for b in {0,80,160}:

| Actual first three coefficients | Bound on actual coefficient3 |
| --- | ---: |
| [10,6,5] | 12 |
| [10,8,5] | 10 |
| [10,8,6] | 11 |

`caps_phase52_three_bad_excluded` excludes [13,8,13], [13,17,1], and [13,17,5]
from the actual first three coefficients at b+52. Its premises are the
original `capsB width rows = true`, explicit `5 <= width`, and the allowed
actual offset. The optional `_of_caps` wrapper derives width5 with WidthFive.

## Physical bound at moving48

The existing original domain48 contains 77 four-cell rows. For each such
row Q and binary carry r, an original accepted partial edge producing one
of the three listed phase49 triples bounds `(Q[3]+r)%10` by3,1,2 respectively.
This is the retained high digit in destination position3.

Let the actual five source coefficients be a,b,d,e,x. The exact moving48
formula for destination position3 is:

`(x + (e + (d + (b + a/10)/10)/10)/10)%10 + (e + (x+c5)/10)%10`.

The first term is a decimal digit, hence below10. The two actual suffix
carries are connected by

`c4 = (x + c5)/10`.

The draft derives this identity from the pinned Std `drop_eq_getElem_cons`
and existing `norm_append_eq`; it does not replace either carry by a free bit.
Adding the retained high-digit bounds gives12,10,11.

The explicit width5 premise ensures that x is actual coefficient4. At width5
the omitted suffix after x is empty, so c5 is the original scalar-side inlet.

## Exact saved predecessor chains

Read-only selection of the existing `backward_four.json` edges, restricted
to the already saved forward-domain lists, gives these unique triple paths:

| Phase49 | Phase50 | Phase51 | Proposed phase52 |
| --- | --- | --- | --- |
| [10,6,5] | [0,13,11] | [6,4,6] | [13,8,13] |
| [10,8,5] | [0,17,11] | [6,8,10] | [13,17,1] |
| [10,8,6] | [0,17,13] | [6,8,12] | [13,17,5] |

The phase49 and phase51 three-cell inward carries are1. Both carry values
occur on the intervening phase50 three-cell relation. This stored lookup
is explanatory evidence only: the Lean certificate recomputes each transition
from the original partialEdgeB and does not trust stored edge data.

The actual cap wrapper obtains all Forward memberships from
`caps_offset_forward_profile`. It uses each actual row at its own index;
no unknown row or scalar carry is identified after80 steps.

## Three short contradictions

Write x=Q49[3], y=Q50[3], and z=Q51[3]. The original four-cell edges retain
the relationship between each next coefficient and its inward carry.

For origin [10,6,5], the required phase50 third value11 forces the carry
from x inward to be1. With x<=12, the phase50 fourth value satisfies
`y in {0,1,2,3,4,5,9}`. The phase50 edge then gives z<=7. The proposed
phase52 third value13 requires the inward carry after the phase51 third
coefficient6 to be1, but z plus a binary deeper carry is below10.

For origin [10,8,5], x<=10 gives `y in {0,1,9}` and z<=3. Producing the
proposed phase52 value1 from phase51 third coefficient10 again requires
the contradictory inward carry1.

For origin [10,8,6], x<=11 gives `y in {0,1,2,3,9}` and z<=7. Producing
the proposed phase52 value5 from phase51 third coefficient12 similarly
requires inward carry1, which the actual next coefficient cannot provide.

The implementation checks the complete shared four-prefix chain, including
the original partial checker's high exit and every shared coefficient. The
enclosing capsB premise retains both full normalization exits. Coordinates
and carries are not replaced by separate unconstrained choices.

## Finite obligations and scope

| Proposed kernel reduction | Valuations |
| --- | ---: |
| Existing domain48 x binary carry | 154 |
| Existing forward49 x three binary carries | 104 |
| Origin[10,6,5], fourth0..12 x three carries | 104 |
| Origin[10,8,5], fourth0..10 x three carries | 88 |
| Origin[10,8,6], fourth0..11 x three carries | 96 |
| Total | 546 |

These reductions are written with `decide +kernel` and have not been run.
No `native_decide`, sorry, admit, or added axiom occurs in the Lean source.
There is no cap witness, phase45 head9 exclusion, or P196 decision.

The fourth phase52 exclusion [13,8,9] belongs to the separate special52
module owned by semantic_review. The phase53 consequence is also outside
this source, so the earlier two-cut module stays unchanged.
