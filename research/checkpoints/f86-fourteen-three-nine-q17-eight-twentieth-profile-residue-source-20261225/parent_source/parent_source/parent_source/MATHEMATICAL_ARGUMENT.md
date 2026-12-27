# Q17 = 8: correlated nineteenth-column support

Status: source-only, uncompiled. This packet retains the entire current Case conclusion 和 the original seventeen binders, fourteen proof premises 和 five conclusion implications. No extra width, carry, witness or realizability premise is added.

The selected trigger is U10 = 14, U14 = 3, U15 = 9, Q17 = 8. The result derives L >= 23 internally, then gives five necessary rows when U18 = 2 和 nine when U18 = 3. The row order is (U19, T19, R19, Q19, carry U (L-20), carry T (L-20), carry R (L-20)). Retained rows are not asserted to be realizable.

## The same incoming history

The accepted incoming-history endpoint supplies one actual canonical A/P/U chain. The copied actual_grand_three_frame 和 incoming helpers retain that witness throughout. The adapted grand_eight_seventeenth_frame preserves the full old proof prefix, drops the later P18 = 9 premise 和 returns facts already derived before that premise was used: P17 = 11, V >= 20, A17 = 2 + 9 * carry A (V-17), 和 carry A18 = carry A (V-17).

The next actual growth equation excludes P18 = 0. If P18 = 1, the A balance forces A18 = 9 和 P19 >= 9. If P18 = 10, the accepted matched transfer with base 2 和 c = 8 gives P19 >= 7. No c = 0 call to that transfer is made.

The U18 = 2 branch forces P18 = 9 和 P19 = U19 + 9. The U18 = 3 branch permits P18 = 1 or 10 和 gives P19 = U19 + 8. Both yield P19 >= 11 和 carry P20 = 1. A hypothetical W = 21 would identify P19 with P1 = 6 by the same admissible symmetry. This contradiction gives W >= 22 和 L = W + 1 >= 23. No independent witness or public width assumption is introduced.

## The same future history

The actual Q/B/C/D chain is kept on width N = L + 1 after Q grows. Existing exact helpers supply Q16 = 9, carry Q16 = 0 和 the low B/C cuts at 17. Q17 = 8 gives B17 = 17. In either Q18 case, B18 = 9. The actual D17 bound forces the reflected B cut at 18 to be zero; the same recurrence transports that zero to 19 和 gives C17 = 14, C18 = 9 和 both low B/C cuts at 19 equal to one.

The future_eight_bad_column helper rules out B19 in {2,3,7,8} using the two actual nongrowing updates 和 D19 <= 9. The small scalar filter then excludes the corresponding Q19 values. When Q18 = 1, the reflected B19 zero also excludes Q19 = 9. These are proof-level necessary consequences of the same future, not a new model enumeration.

## U18 = 2: two additional obstructions

First, the all-zero reflected20 cuts would imply U20 = 2. The same incoming equation then gives P20 = 9, carry P21 = 1 和 carry P(W-21) = 0. The accepted theorem growing_nine_mirror_boundary_forces_high_output_cut is applied directly to this P/U pair at s = 21, using P0 = 10, W >= 22 和 L = W + 1. It forces carry U(L-21) = 1, contradicting the derived zero. The accepted generic proof is not copied or rederived.

Second, suppose U19 = 2 和 both reflected U/T20 cuts are one. The same matched A history bounds P20 by 14. The U20 growth equation 和 the actual U/T recurrences force U20 = T20 = R20 = 9, P20 = 7 和 U21 <= 17.

If the reflected R20 cut is zero, Q19 = 3 和 Q20 = 9. The same future forces B20 = 12, C20 = 4, B21 = C21 = 9 和 the relevant reflected C cuts zero. Its low C21 cut is zero, so D21 = 18, contradicting the actual bound.

If the reflected R20 cut is one, Q19 = 4 和 Q20 = 0. The future B20/C20/D20 constraints force the reflected B21 cut to be one. But the same U21 <= 17 和 the three high U/T/R21 cuts force Q21 <= 4. The actual growth equation gives B21 = Q21, contradicting that reflected high B21 cut.

The remaining five rows are:
(2,4,9,0,0,1,1),
(3,6,13,8,0,1,1),
(3,7,15,12,1,1,1),
(4,8,16,14,0,0,1),
(4,9,18,17,1,0,0).

## U18 = 3: the seven-zero obstruction

The early packet retained eleven necessary rows. Root's bounded reading identified an additional consequence using only the existing same incoming P/U/T history. For U19 = 7, the established P19 = U19 + 8 gives P19 = 15. With carry P20 = 1, the actual growing emission is

U20 = (P20 + 1) % 10 + 5 + carry P(W-20).

Thus U20 >= 5. The existing U19 = 7 和 low U19 = 0 give low U20 = 0. If both reflected U/T20 cuts are zero, the reflected recurrences imply U20 + carry U(L-21) < 10 和 T20 + carry T(L-21) < 10. The actual nongrowing U update therefore gives T20 = 2 * U20 + carry U(L-21) >= 10, a contradiction.

The new incoming_eight_three_seven_zero_impossible helper formalizes exactly this argument. It removes only (7,14,8,17,0,0,0) from the support 和 literal audit. The old six early bodies 和 the seven exact forward/inverse operations are retained. The incoming-only obstruction did not exclude (6,12,4,9,0,0,0): U20 = 4, T20 = 9 satisfies that bounded argument. That historical qualification remains exact. A separate SAME-future obstruction below removes this row in the current source.

## U18 = 3: the separate six-zero future obstruction

For (U19,T19,R19,Q19,back20s) = (6,12,4,9,0,0,0), the SAME incoming equation gives P19 = 14 和 lowP20 = 1, hence U20 >= 4. The actual low20 cuts are U/T/R = 0/1/0. The three zero reflected20 cuts bound each next-row sum below ten. The explicit zero_high_zero_one_low_four scalar proof then forces U20 = 4, T20 = R20 = 9 和 the reflected21 cuts U/T/R = 1/0/0. The actual R update gives Q20 = 18.

The branch already supplies Q18 = 10, Q19 = 9 和 lowQ19 = lowB19 = lowC19 = 1 on the SAME actual future. Audit authored the separate private future_ten_nine_eighteen_impossible helper; its exact full 5,018-byte body is copied with its source-only packet 和 readback. The public assembly adds no premise 和 uses this same future witness.

The actual Q growth gives B19 = 1, B20 = 9 和 lowB20 = 0. If the reflected B21 cut is zero, then C19 = 3, C20 = 18 和 lowC20 = 0, forcing D20 >= 16. If that cut is one, then C19 = 4, C20 = 9 和 lowC20 = 0; D19 <= 9 forces reflected C20 = 0, whose actual recurrence forces reflected C21 = 0, hence D20 = 18. Both contradict the original actual D20 <= 9 bound.

The current source therefore removes the six-zero row using both halves. The old sixteen five-plus-ten files are retained under history/ten_rows, 和 SIX_ZERO_STRENGTHENING.json records all seven exact forward/inverse substitutions. The full public source type is lexically unchanged because its support definition keeps the same name; that definition 和 the expanded literal audit are strictly strengthened. No realizability assertion is made for the surviving rows.

The nine remaining rows are:
(4,9,9,9,1,1,0),
(5,10,1,3,0,1,0),
(5,10,1,4,0,1,1),
(5,11,2,5,1,0,0),
(5,11,3,8,1,1,1),
(6,12,5,12,0,1,1),
(6,13,6,13,1,0,0),
(6,13,6,14,1,0,1),
(7,14,9,9,0,1,0).

## Provenance 和 verification boundary

The source imports only the current Case module. Its exact source is the statement-preserving timeout-context repair at 282f9f6f, genuinely reviewed at 416e7f4b, but still uncompiled at this freeze. The earlier original Case compile timed out with an empty diagnostic 和 no object. No measured hotspot or performance improvement is claimed.

The current graph contains the unchanged 59 accepted inputs, one pending Case dependency 和 this target: 61 nodes, 98 project edges 和 five Std edges. The full Case packet, genuine review bodies, original failure provenance 和 separate Eighteenth admission are retained. Thirty-seven private declarations are exact current Case copies; one prefix is adapted transparently, nineteen other private helpers are Uniform-authored, 和 one exact private future helper is Audit-authored. The peer helper introduces no imported graph node; its structural checks are not independent approval of the assembled target.

The complete imported literal audit retains the entire previous result 和 expands both new row definitions. The public telescope in the exact contract includes its trailing colon 和 newline; the prior Case review omits that delimiter. Both complete types are stored exactly, 和 this serialization difference does not change a premise.

Author DATA checks verify textual identities, complete types, exact copy/API spans, inverse changes, preserved authority records 和 the actual source graph. They do not execute Lean, reprove an accepted supplier, enumerate a model, admit a new object or establish native acceptance.
