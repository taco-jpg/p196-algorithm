# Actual59101599, c=0 — incomplete research argument

Status: PRELIMINARY; no Lean theorem or completed exclusion is claimed. The accompanying Lean file records the exact unresolved proposition. The current source c8787d72 retains SAME Q=[14,13,6,9+9c,9z,9+9r], bits z<=c,z<=r. For c=0, z=0. Target: actual head[14,13,6,9,0,9+9r], r<2, own width>=7 implies False.

Proposed actual descent, still requiring formal proof:
Q has forced NG predecessor P. Its first three coefficients are[7,6,13]. Fourth9 gives P3=4 or9; following output0 excludes P3=9 and gives P4=0. Thus r0 gives P=[7,6,13,4,0,4]; r1 gives P=[7,6,13,4,0,9].
Existing actual_seven_six_growing_predecessor forces P's SAME input to grow. First five input coefficients become[16,9,3,10,9] and reflected fifth carry0. Its next emission is at least9, excluding r0. Surviving r1 gives U=[16,9,3,10,9,9].

Prospective SAME actual chain:
U --NG--> V=[8,4,11,14,14,4+5h], h bit.
V --NG--> W=[4,2,5,17,6,v], v in{9,12,14}.
W --NG--> X=[2,1,2,18,12,w], w in{14,15,16}.
X --NG--> Y=[1,0,11,8,16,u], u in{6,7}.
V/W growth is incompatible with second<head-1. X growth is incompatible with first three[2,1,2]. Every edge must retain the canonical predecessor and complete map, not independently chosen matching rows.

Proposed terminal obstruction: actual[1,0,11,8,16,u<=7]. Already verified actual_one_zero_eleven_eight_growing_history supplies SAME G input[10,9,1,7+9a]. Fifth16 then forces source fifth9+9b by existing plus-nine balance. The next emission is at least8, contradicting u<=7. Only this new physical-column connection should be proved.

Prior art: source65c3d761 contains actual_two_one_two_eighteen_nongrowing_step and actual_one_zero_eleven_eight_growing_history. Existing earlier step contracts have fourth13+4k and16+2k, so they do not directly apply to14/17 here. Search also found cap-ten-nine-one-exclusion candidates at CP162 attempts019..021; their exact authority/scope must be checked before writing a duplicate terminal obstruction. Search hits and old sorryAx logs are not accepted proofs. The c=1,z=0/1 branches remain open. No chain above is claimed compiled.
