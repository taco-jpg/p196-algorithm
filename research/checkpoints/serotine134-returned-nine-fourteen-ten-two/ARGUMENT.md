# SAME actual196 [9,14,10,2]: three-predecessor cover

Status: SOURCE_ONLY_NATIVE_PENDING. The paired source is da2328abba2bae013f86400a8970a9afc3193b86. This replaces the earlier unfinished-work status at this prefix; the older bcdff42,11f752,5f089 checkpoints remain immutable history.

## Exact interface

The sole endpoint keeps the SAME Canonical (orbit196 k) d W witness, k>=3, W>=5 和 four literal columns [9,14,10,2]. It returns actual canonical rows at k-1,k-2,k-3, their admissibility, widths, complete nextColumns joins 和 all low/reflected cuts. The first two edges are nongrowing 和 preserve W. The final edge retains both nongrowing 和 growing alternatives.

This is a necessary cover. It asserts no occurrence, global-row realization, terminal property, branch exclusion or resolution of P196. Extra caller correlations remain attached to the same full row; the whole-column equalities permit later exact transport.

## First edge: reuse the public supplier

Apply ReturnedNineFourteenIncomingProfile.actual196_returned_nine_fourteen_incoming_profile at v=1,w=0. Its growing alternative requires w=1 和 is impossible. Its SAME canonical predecessor a has width W, prefix [4,17,4,11], low cuts [0,0,1,0,1], reflected cuts [0,1,0,1,0]. The original public theorem is imported; its proof is not duplicated.

Root reports this supplier accepted in original run51924611049/job160539612750. No original log/artifact/object was acquired here. Original-object custody for a future consuming native gate remains root-owned 和 is not inferred.

## Second edge

Growing output [4,17,...] is impossible. The retained growing-head equation forces outer13 和 low1=1. Its second output is at most9+4=13, contradicting17. This exact helper is reused from61b56.

The four nongrowing NgCell equations force:
- output4 at cuts0/0: predecessor2, next low0/high0;
- output17 at cuts0/0: predecessor8, next low0/high1;
- output4 at cuts0/1: predecessor12, next low1/high0;
- output11 at cuts1/0: predecessor5, next low0/high0.

Thus b at k-2 has width W, prefix [2,8,12,5], low [0,0,0,1,0], reflected [0,0,1,0,0]. Corrected FourSeventeen covers output fourth9/14, so its public theorem is not misapplied to11; only its exact shared cell helper is reused.

## Third edge

For nongrowth, the four cells force [1,4,6,2], low [0,0,0,0,0], reflected [0,0,0,0,1], with L=W.

For growth, the outer2 forces predecessor11 和 low1=1. Let z be the actual high1 carry. Output second8 forces predecessor second6+9*z 和 low2=z. The third output12 forces predecessor third6+9*c, with c the actual high2/low3.

The fourth output5 rules out c=0 because its reflected summand would be6 or7. Hence c=1 和 the third predecessor coefficient is15. The fourth equation becomes5=(x+1)%10+5+e, so e=0 和 x=9. Its backward carry equation0=(9+f)/10 forces f=0.

The resulting growing row is [11,6+9*z,15,9], low [0,1,z,1,1], reflected [1,z,1,0,0], where z=carry p (L-1)<=1 和 L+1=W. No independent bit or clock is inserted.

## Actual time 和 canonical transport

The first edge uses the imported public witness. The next two calls use the exact retained actual_predecessor helper, whose Foundation proof uses canonical_exists, representation_next, decimalLength_of_canonical 和 value_injective. Explicit equalities k-1-1=k-2 和 k-2-1=k-3 avoid silently changing orbit times. Width>=5 supplies each predecessor width>=4 before the new nongrowth/growth split.

Nineteen private declarations are exact reusable bodies:17 from61b56, one ng_0_1_4 fromad037, 和 ng_0_0_5 fromc86. Four new scalar kernels 和 three new profile proofs supply the new construction. The public construction imports the first-edge theorem.

## Validation status

66 author static checks pass. Four new bounded scalar implications were checked over456 assignments, with11 satisfying hypotheses 和 no counterexample. These local scalar checks are separate from Lean acceptance 和 are not a seed/orbit census. Source/audit full type matches exactly, with10 arguments 和2897 trimmed bytes. Independent source review 和 strict native validation are still required. No native, original endpoint, binary, validator or ref action occurred.
