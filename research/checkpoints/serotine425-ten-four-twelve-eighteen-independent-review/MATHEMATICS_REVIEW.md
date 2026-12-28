# Complete source/API review: TenFourTwelveEighteenReturnFrontier

Status: SOURCE_API_PASS_NATIVE_PENDING. All48 declarations are in the current review; no Lean compiler or native process was invoked.

## Retained actual history

| Row | Actual clock | Width | Columns | Low carries0..4 | Reflected carries0..4 |
|---|---|---|---|---|---|
| D | k | W | [10,4,12,18] | caller row | caller row |
| P | k-1 | W | [5,2,6,9] | [0,0,0,0,0] | [0,0,0,0,0] |
| Q | k-2 | W | [2,11,2,9+5e] | [0,0,1,0,e] | [0,1,0,1,1] |
| R | k-3 | W | [1,5,11,9-3e] | [0,0,0,1,1-e] | [0,0,1,0,e] |
| S, e=0 | k-4 | L=W-1 | [10,4+9a,7+9b,2+9c] | [0,1,a,b,c] | [1,a,b,c,t] |
| S, e=1 | k-4 | L=W-1 | [10,4+9a,16,9] | [0,1,a,1,1] | [1,a,1,0,0] |

All bits are bounded by1. Each row is the SAME canonical witness supplied by the preceding actual row; every pointwise join is retained. MainW>=9, L>=8, k>=13. The e=1 arm additionally givesW>=10, L>=9, k>=15. The e=0 arm retains L=8 -> c=t. Its standalone incoming theorem additionally retains L=7 -> c=0 and t=b before the main history excludes that width.

## F01 — Whole current source and exact provenance

All48 declarations of the actual4efb source were inspected:45 private and3 public. Source43549 B and original audit7194 B remain literal at bindingb2dd and author-final05da. This is a whole-module review; the earlier321326 review had inspected only three copied4efb helper bodies.

## F02 — Imports and donor credit

The three literal Lean imports are accepted Foundation, accepted PrefixObstruction, and native-pending TenFourTenGrowingSelection. Eighteen private declarations exactly reuse the accepted Task42 source; one scalar exactly reuses the supplier source. The copied Task42 helpers are not a Lean import or new mathematical credit.

## F03 — Actual predecessor bridge

The literal actual_predecessor and same_canonical_columns helpers obtain the canonical predecessor of the same orbit196 row, establish Admissible, retain nextWidth and the full pointwise nextColumns join. Actual positivity comes from the canonical clock/width bound with the original W≥5 premise. No local row is promoted to orbit occurrence.

## F04 — First growing alternative excluded by fourth18

For growing incoming[10,4,12,18], the head forces p0=9, low1=0, high1=1. The second and third equations give p1=14 and p2=7+9a. The fourth reflected remainder is at most8 and the other remainder at most9, contradicting18. Both a bits remain in the bounded remainder proof.

## F05 — Three full nongrowing profiles

The exact incoming chain preserves P=[5,2,6,9] with low/high all0; Q=[2,11,2,9+5e] with low[0,0,1,0,e], high[0,1,0,1,1]; and R=[1,5,11,4+5f+2e] with low[0,0,0,1,f], high[0,0,1,0,e]. Each carry is taken from the same function and width. The two later growing alternatives are excluded by literal accepted five_two and two_eleven_small_third helpers.

## F06 — Nongrowing wrap alternatives retained

NgCell(0,1,9) retains x=9+5e, including x9 and x14 with different low carries. The following cell retains x=4+5f+2e and f+e≤1. Consequently fourth4,9,6 are still present before the actual lower-bound call. No wrap branch is discarded by a relaxed arithmetic assumption.

## F07 — Actual imported lower bound and exact API

The complete eight-caller supplier actual196_one_five_eleven_fourth_ge_six is invoked on the already obtained SAME R at k−3 and widthW, with hcanR and original hW. Its raw211-byte source and audit types match the retained independent supplier report. The resulting6≤4+5f+2e removes only fourth4, forces f=1−e, and keeps R fourth9−3e.

## F08 — Width-eight exclusion uses one carry array

P reflection excludes widths4,5,6; the central odd9 excludes7, yieldingW≥8. AtW8, the selected SAME R has lowcarry4=1−e and reflectedcarry(W−4)=e at the identical index4. No bit e satisfies1−e=e, soW≥9. This is an actual retained-carry contradiction.

## F09 — Generic growing [1,5,11] prefix

Outer1 forces growth. The paired head and emission equations yield source[10,4+9a,7+9b], low carries[0,1,a,b], and bounded reflected bits a,b,c,t. The reflected transitions are retained as named equalities and supply the fourth scalar without reselecting carries.

## F10 — Fourth9 incoming family and boundaries

For actual[1,5,11,9], the same growing predecessor has[10,4+9a,7+9b,2+9c], low[0,1,a,b,c], high[1,a,b,c,t]. Reflection excludesL4/5/6. AtL7 central parity forcesc0 and the overlap L−4=3 givest=b; atL8 the carry4 overlap givesc=t. The standalone theorem retains both conditional boundary clauses.

## F11 — Fourth6 exceptional x9 branch

Fourth6 forces b1,c0,t0 and source fourthx9, with lowcarry4=1. The resulting source is[10,4+9a,16,9], low[0,1,a,1,1], high[1,a,1,0,0]. The exceptional x9 wrap is retained rather than replaced by a regular quotient assumption; either a bit remains possible.

## F12 — Fourth6 physical widths

Reflection excludes L4/5/6; central odd9 excludesL7; L8 equates lowcarry4=1 with highcarry(L−4)=0. ThereforeL≥9 and the actual successorW≥10. This stronger bound is restricted to the fourth6 branch.

## F13 — Complete actual incoming wrappers

Both standalone APIs begin with an actual canonical row and onlyW≥5. They return the SAME predecessor at k−1, full canonical/admissible facts, nextWidth, L+1=W, L=W−1, complete pointwise join, positive and strict clocks, all columns and both carry lists. The nine explicit audit callers match every binder in order.

## F14 — Four-row actual transport and branch completeness

The main endpoint obtains P, Q, R consecutively, proves each nongrowing width equalsW before substituting, and normalizes the exact Nat subtraction clocks. It returns all three canonical rows, admissibility, full joins, width joins and carry/column histories before choosing the SAME fourth predecessor S. Both e0/Rfourth9 and e1/Rfourth6 disjuncts are explicit.

## F15 — Clock and final width conclusions

S is canonical at k−4 with L+1=W. MainW≥9 givesL≥8, and the canonical bound2L≤(k−4)+7 yieldsk≥13. In the e1 branchL≥9 yieldsk≥15 andW≥10. Tiny Nat-only helper lemmas isolate these consequences; no unrelated existential history is fed to broad clock arithmetic.

## F16 — Complete source/audit API and axiom requests

All three complete raw source/audit type slices agree byte-for-byte:1153,1043,3948 UTF8 bytes; trimmed1147,1037,3942. All three have nine callers. All four endpoint maps, numeric imported3, exact origins/paths and the three fully qualified source/audit #print axioms requests are retained. Axiom requests are not observed Lean axiom results.

## F17 — Source compatibility inspection

The new scalar rfl splits bind free scalar parameters. Physical carry callers retain named hha/hhb/hhc/hht equations and rewrite those equations directly, avoiding the measured let-bound carry substitution pattern. The numeric low2 rewrite has no redundant trailing tactic. No sorry, admit, native_decide, new axiom, by_contra or norm_num occurs. Elaborator/kernel acceptance still requires a native gate.

## F18 — Independence, residual scope and non-replay

R134 authored this complete source; Root supplied preliminary routes and saved diagnostics. V1 authored historical Task42 utility material and the imported supplier, so those roles are disclosed and the supplier's distinct R134 genuine is reused without replay. Author313 checks and earlier321326 copied-helper scope are separate. Both return branches remain necessary alternatives; neither occurrence nor a global P196 resolution is claimed.

## Reproduction limits

The executable checker verifies full text, complete type/caller maps, actual Git bindings, literal donor bodies, and the exact proof structures inspected in the findings. It does not execute a scalar census, the old author313 suite, the prior supplier genuine suite, Lean, or a transcript parser. These checks do not establish native mathematical acceptance.
