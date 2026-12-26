# Actual phase8 first-cap restriction from the crop15 boundary
Status: preliminary mathematical argument and complete Lean source; not compiled.

For a SAME positive304*k physical return with at least one cap coefficient, let A_u be full-row cell8, H_u the actual reverse inlet at cell9, and G_u the actual reverse scan at cell8. Existing accepted local-column interfaces give G_u=(A_u+H_u)/10 and binary H_u. These variables refer to the same rows; no independent carry witness is substituted.

The exact fixed bulk cell7 is0 at BOTH even8 and even10; the forward inlet at cell8 is0. Their interior equations are
A9=A8%10+(A8+H8)/10,
A11=A10%10+(A10+H10)/10.
The actual odd9 bulk boundary forces G9=0 and therefore A9+H9<=9. Its forward inlet at cell8 is1, giving
A10=(A9+1)%10+(A9+H9)%10.

The prior uncompiled Crop15 source proves the conditional first-cell profile A11 in {1,3,5,7}. Combining that profile with the equations yields
(A9<=3 and H9=0) or (4<=A9<=7 and H9=1).
Backward transport through even8 then yields A8<=7 or10<=A8<=16. In particular no original R8 word can begin with8,9,17,18. The prefix wrapper derives the nonempty width condition from the explicit first coefficient and uses8<304*k to bind periodicRow to R8.

The additive source introduces two private scalar lemmas and two public endpoints. It preserves every byte of the existing7c538c2a source except insertion immediately before its final namespace end; all three previous public statements remain exact. The only import remains accepted LocalColumns, with the identical100 original622 dependency records. No original196 entry, First228 witness, global return exclusion, spatial periodicity assumption, or new proof acceptance is asserted.

A finite diagnostic checked152 binary/scalar inputs and found60 compatible traces with first coefficients exactly0..7 or10..16. This diagnostic is not the Lean proof and does not assert physical realization of any compatible scalar trace.

An initial hand calculation used bulk8 cell7=9. Exact source definitions show0; that draft inference was rejected before source creation. All statements and Lean code in this packet use the corrected value0.

The current Crop15Pair1/3 compilation path remains active separately. This additive1/5 source requires a genuine independent review and successful strict Lean build, replay, and five endpoint axiom checks before any theorem is called verified.
