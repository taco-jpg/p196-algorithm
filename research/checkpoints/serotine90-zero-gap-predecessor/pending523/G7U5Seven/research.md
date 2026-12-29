# Original23 G7: exclusion of the SAME U5=7 case

**Status: source-only; Lean parser, compiler, official replay 和 imported-audit invocations are all zero in this authoring packet. P196 remains open.**

## Exact scope

The new endpoint `actual196000_terminal100_seven_seven_sixth_excluded` retains the whole original23-input `actual196000_terminal100_seven_four_sixth_excluded` result as its first conjunct. The sole appended conclusion is:

```lean
columnSum g W 3 = 7 → columnSum p L 5 ≠ 7
```

The existing next-palindrome hypothesis supplies all-low coordinates of the SAME terminal D. No D5, D6, D7 or new actual-ancestry premise is introduced. Both old terminal alternatives 和 the prior U5≠4 result remain present.

## Original rows and carry orientation

U,V,R,G share width L and the original three flat maps. G grows to E of width L+1; E and B remain flat at width L+1. The original older Q has width K, grows to U, and satisfies L=K+1, K≥7, Q0=10, Q4=0 and lowQ5=0.

For a width-N row, reverse index j means carry(row,N-j). Every next inner port in the source is the actual N-(j+1) carry. No independent bits or shifted orbit times are chosen.

The retained G7 state gives low5(U,V,R)=(0,0,1), reverse5(V,R)=(1,0), G4=11, low5(G,E,B)=(1,1,1), and reverse5(E)=0.

## Scalar and physical proof

1. Temporarily U5=7. Flat U→V→R gives V5=14 and R5=8 or9. The R5=8 case emits G5=17 or18; growing G→E then gives E5≥10, contradicting the retained reverse5(E)=0. Therefore V5=14,R5=G5=9 and reverse6(U,V,R)=(0,1,0).

2. The existing `terminal_nine_seed_low` consumes lowD5. It gives reverse5(G)=0,E5=1,B5=3+reverse6(E), and a correlated inequality involving reverse6(E),reverse6(B). The original G5=9 carry transition gives reverse6(G)=0.

3. The accepted `growing_sixth_nine_output_reverse_one` is applied at original G start5, original G head10, original G→E growth and exact widths L,L+1. It forces reverse6(E)=1. The retained scalar inequality then gives B5=4 and reverse6(B)=0. The original recurrence is not reproved.

4. At column6, low6(E)=low6(B)=0. The full original E→B→D equations with lowD6 force 10≤E6≤12. Independently the SAME Q→U map with U5=7 gives Q5=7 or16 and U6≥6. Combining these with the exact U/V/R column6 equations yields U6=6,V6=12,R6=5, reverse7(U)=reverse7(V)=0, and G6=11 or12.

5. The SAME Q→U column5/6 equations with U5=7,U6=6 force Q5=16,Q6=9 and reverse7(Q)=0. If K=7, symmetry would identify Q6=9 with Q0=10. Thus K≥8 before using Q column7. Its growing emission at7 has delayed digit9, so U7≥9.

6. Original reverse7(U)=0 forces U7=9 and reverse8(U)=0. Since low7(U)=0, the original flat U→V emission gives V7=18, contradicting reverse7(V)=0.

The symbolic scalar proofs use explicit constant-division bounds and remainder identities; no finite table enumeration is used.

## Complete Lean interfaces

- `Earlier000SevenSevenSixthScalar`: six public endpoints, full input counts22/11/12/21/8/8. Existing terminal-nine helpers are reused.
- `Earlier000SevenSevenSixthPhysical`: full13 SAME Q growth endpoint and full21 flat/terminal contradiction endpoint. `SevenFourSeedState` is reused without redefinition.
- `Earlier000Terminal100SevenSevenSixthExcluded`: original23 header and full prior source/audit contract preserved. The SAME ancestor witness is selected once.

Every public endpoint has a complete imported example and an exact #print axioms request. The physical audit expands the entire seed-state proposition; the actual audit retains the complete21,727-character prior expanded result.

## Dependencies and verification history

The complete U5=4 parent packet is `aab529f1742e564552f54627296ee4bbc96c2b4e`, independent peer `bdbda7edf52f52cf638783085cac529a3d7eb2bf`; it remains source-reviewed/native-pending unless Root provides an original native receipt. GeneralNine source `847f19018329d81de8ee7a996c21f66bb92c7077` has accepted receipt `8425cd7f1cc1eda67a5dbce845a027b189886163`.

The first author comparison is32/33. Its sole false observation omitted leading whitespace in an exact full-result comparison. The focused3/3 comparison removes only outer whitespace and preserves all source/audit bytes. No Lean failure, source repair, native success or cost claim is inferred.

The ownership announcement is issue505/comment8189887941. Root alone owns native admission and branch checkpoint integration.
