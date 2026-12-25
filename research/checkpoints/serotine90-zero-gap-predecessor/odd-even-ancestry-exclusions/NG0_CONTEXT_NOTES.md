# Even ng_r0: assigned private-body refinement

Original full source:3f2e8bf347d2a56c2c6f0d88bb0a4cdbe57925bc.
Repaired full source:91234b9444ee776b9ceb8bc357d81646fe7e3eba.
Exact single-range delta:ceb274bb83c9b9c746b6bd40f8b16510f019ebc9.
Status: uncompiled; no native/ref action.

Only the final proof tail of private ng_r0 changes. Its exact header, existential/frame unpacking, all other declarations, public theorem, imports, options 和 audit remain byte-identical. Reversing the recorded replacement recovers the original complete source. Root owns the separate13-body changes; this source does not contain or overwrite them.

## Actual arithmetic retained

After unpacking R0=(10,1,9,0), the first isolated proof retains only:
-10*l1≤A;
-A+r1≤9;
-10+10*l1=2*A+r1;
-r1≤1.
These force A=5,l1=0,r1=0.

After literal substitution, the second isolated proof retains only:
-10*l2≤B;
-B+r2≤9;
-1+10*l2=2*B+r2;
-r2≤1.
These force B=0,l2=0,r2=1.

Only bl3/bl4 are retained to split the two remaining low carries. For l3=0, the third emission19=2*C+r3 with r3≤1 forces C=9,r3=1. For l3=1,29=2*C+r3 forces C=14,r3=1. No other cell participates in those deductions.

The l4=0 branch contradicts the actual fourth high-cell bound10≤D+r4 together with r4≤1 和10=2*D+l3+r4. For l4=1, the actual fourth emission gives D=10 when l3=0, 和 D=9 when l3=1. The proof constructs exactly the existing two R1 branches.

Every Omega call clears all unrelated frame facts. The only retained original facts per call are respectively4,4,2,2,3 or2, with the explicit selected low-carry equalities where needed. All four l3/l4 branches remain explicit. No private helper, new premise, source case, table or public statement is introduced.

## Verification boundary

Static exact inverse 和 source readback pass. The arithmetic is linear in Nat with literal coefficients and binary bounds; no division API is added. Compilation/runtime remain untested. The prior300-second timeout was not localized to ng_r0; this is an authorized reduction of broad solver context, not a hotspot or causal claim.
