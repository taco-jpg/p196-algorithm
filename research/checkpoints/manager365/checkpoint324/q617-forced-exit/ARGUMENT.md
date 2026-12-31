# SAME q6=17: forced first low exit at cell8

Status: SOURCE_ONLY_UNCOMPILED. This source retains the complete cell8 result first. It introduces no new actual row, age, room or caller carry hypothesis.

## The missing ordinary P7 inlet is derived

The retained guarded result supplies A5=16. The existing high-fifth theorem, applied to the SAME System, GrowingTenJoin and EightAcceptedIncoming, supplies A5=R5+9. Hence R5=7.

The original System entry ports give U5=2R5+carry_R(W−6) and U5≥15. The genuine carry is bounded by1, so U5=15. Applying the existing fifteen-case theorem yields P5=P6=9 on the same rows.

The private initial_hp_ports proof is copied literally from7a280. Its full premises are supplied: the original H0..4, P3/P4, G4, complete H→P→G maps and admissibility. It derives ordinary P carry5=0. Two ordinary recurrences with P5=P6=9 then derive ordinary P carry7=0. No such carry is added to the public input.

## The real cell8 inlet tuple

The retained cell7 coefficients and their complete maps derive the ordinary/reflected inlets at8. For A's growing map the tuple is ordinary0, previous reflected1, current reflected1. For R,U,V the nongrowing inlet pairs are1/0,0/1,0/0. Q's growing map has ordinary1 and previous reflected1; its current reflected bit is retained. H and P have nongrowing inlet pairs1/0 and1/1.

Every equation uses the same physical rows and true outgoing/next-reflected carries. All required room follows from the retained8<L,W=L+1,P=W+1. No new width premise is needed.

## SourceGuard forces the low exit

The existing nine_band_step is applied at7 to the SAME complete SourceGuard and retained NineBandAt7. Its exhaustive band/low alternative gives G8≤9.

The H reflected inlet0 gives H8≤9. Q's shifted growing map, with previous coefficient18 and the true1/1 inlets, gives H8≥8. If H8=8, the H→P map gives P8=17 or18; the true P1/1 cell would then give G8≥15, contradicting G8≤9. Therefore H8=9.

The complete H and P recurrences now force

    H8=P8=9, G8=0,
    αH9=αP9=1, βH9=0, βP9=1.

This is the unsynchronized zero low-exit state. It is not NineBandAt8.

Q's shifted equation becomes10αQ9=Q8+βQ8. Its genuine carry recurrences give exactly Q8=0 with αQ9=βQ8=0, or Q8=9 with αQ9=βQ8=βQ9=1. The same U/V/R/A maps then give the correlated alternatives

    (A8,R8,U8,V8,Q8)=(14,4,10,0,0)
    or
    (A8,R8,U8,V8,Q8)=(15,5,12,4,9).

Their common ports are αA9=1, αR9=0, βR9=1, αU9=1, βU9=0, αV9=0. The ordinary and reflected Q ports are kept with their respective alternative.

The complete low result from nine_band_step is retained, then the existing low_exit_coupled and growing_low_exit suppliers produce GrowingCoupledLowExit8. No low-state classifier is re-proved.

## Existing first exit and first return

Let k be the already supplied first-exit offset, with its original positive bound, complete low-exit record at3+k, and complete before-run clause. The earlier guarded supplier already proves k≥5. If k>5, the SAME before-run clause at n=5 would give NineBandAt8 and G8=9. This contradicts G8=0. Thus k=5.

The theorem returns all supplied before-run states for n<5, covering physical positions3..7. It does not replace that history with independently chosen words or construct another first-exit witness.

For the existing complete PostReturn record, equality3+k=8 changes only the exit index. The same returnIndex, FirstGReturn firstness, first-return column, physical endpoint alternative, next-cell conditions, upper-nine implications, P family, adjacent-Q join and incoming balances remain. Its original strict inequality8<returnIndex gives returnIndex≥9. The theorem does not select a replacement returnIndex or claim that it equals9.

The full PostReturn type is copied from the selected7362 same_post_return header. The proof transports the supplied record by equality; it does not rerun that supplier.

## Join to the older cell8 families

The earlier B7=4 family is narrowed to B8=7,C8=3,E1_8=1,E2_8=0. Its next reflected bits satisfy βE1_9=0,βC9=1, and the original βB9 selects A8=14+βB9 and Q8=9βB9.

The B7=9 family is narrowed to C8=13,E1_8=6, and E2_8=4+9λ, where λ is the SAME reflected E2 cut8. It retains βE1_9=0, B8=6+βC9, A8=14+βC9, Q8=9βC9, and βB9+βC9=1. λ remains explicit and unfixed.

These are strict restrictions on the previous correlated alternatives, not claims of local or actual realizability. Both B7 families and both A8/Q8 modes remain in the theorem.

## Preservation and verification boundary

The public theorem takes exactly the same17 named binders as the cell8 theorem, with its whole result as old, and returns old first. The complete inherited281/2214/154 audit stays literal. The new2/33/1 section gives283/2247/155, with its own namespace opened before the first contract example.

Root owns the single Original9 merge. The new source supplies a pointwise consequence and quantified specialization to the existing first-exit/return records, not a new Actual wrapper. Whole q6=17 remains open.

No numeric enumeration, inverse expansion, native or host execution, provider proof, ref update or budget action occurred. Source/DATA comparisons and mathematical inspection do not establish Lean elaboration.
