# Original16–18 backward refinement
Status: preliminary argument and scalar Lean source, UNCOMPILED/UNREPLAYED.
Original W20/scalarT240, independent b=0/80/160, same original rows/carries. No whole A1 exclusion or ordinary196 entry claim.

Reviewed ad1283/public caps_phase20_three_three_tail_refinement (final0bb81b) gives, from original20 [12,15,9,3,3,13,12,12], original19 [6,7,9,11,11,6,6,6] and original18 [1,15,12,R,S,U,V], R8/17, S,U,V3/12. Exact original16–19 core low branch gives original17 [10,7,6], H17(3)=0, original16 [17,P,Q], P2/11,Q5/14.

Original16 MOVING: source depth k produces target17 depth k-1. Original17 stationary/clock0: equal depths.
Source16 depth4/target17 third6 gives original16 fourth1/10.
Actual17 depth4 plus H17(3)=0 gives correlated (original17 fourth,H17(4),original18 fourth)=(4,0,8) or(8,1,17).
Source16 depth5 then gives fifth3/12 in target-fourth4 branch, fifth7/16 in target-fourth8 branch.

High original18 fourth17 branch:
original17 fifth11/H17(5)=1/S3 or16/H17(5)=0/S12.
Fifth11 -> original16 sixth4/13 -> original17 sixth<=14. Actual17 low1/high1 inverse gives sixth11/H17(6)=0 or15/H17(6)=1, so11. Original16 seventh7/16 -> original17 seventh>=6. Actual17 low1/high0 inverse gives seventh1/5, contradiction.
Fifth16 -> original16 sixth=(9 AND H16(6)=0) or18. Same actual16 high recurrence -> original17 sixth>=8. Actual17 low1/high0 inverse gives sixth1/5, contradiction. Preserve the zero carry on the9 branch.

Low original18 fourth8 branch:
original16 fifth3/12 -> original17 fifth>=2. Actual17 low0/high0 inverse gives (fifth,H17(5),S)=(1,1,3) or(6,0,12); eliminate1. Actual16 inverse to fifth6 gives original16 sixth3/12. Repeat two further positions: original17 sixth=seventh=6,H17(6)=H17(7)=0,U=V=12; original16 seventh3/12, source depth8 available at width8.
Proposed output original18 seven-prefix [1,15,12,8,12,12,12], original17 seven-prefix [10,7,6,4,6,6,6],H17(4..7)=0.

Reuse complete exact private scalar bodies from c951119abe7ca917a10d6c62a8c38de93c3de3b3 and ad1283c4f03dad2d7329dff05f4ab7359a049472. Do not blindly phase-rename stationary18 adapters:16 has advance1 and target depth k-1.
Four new scalar statements are in SCALARS.lean.txt. Complete actual-row adapters, thin composition, independent source review, Lean4.19 native compilation, same-object kernel replay and axiom audit remain open. Root owns high/common composition. Low component is available after current custody reviews. No new forward-depth census.
