# High17 double-zero continuation

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

## Exact statement

For an admissible folded decimal column function f of width L at least12 with prefix
[18,16,13,5,17,6,9,17,0,0], retain the SAME forward chain
F -> A -> E -> D -> U -> R -> Q -> S.
The first three steps grow, the next three do not grow, and Q grows.
The SAME guards at S columns7,8,10 imply
F10 in {9,18}, D10=9, D11<=1, S9=15, S10=16.
The physical endpoint includes the entire seventh-iterate pair and all three required nongrowth clocks.

The canonical endpoint keeps the original seven callers. A future palindrome at orbit196(t+7), together with conclusion-side F7=17,F8=F9=0, supplies all three guards through the unchanged actual seven-step transport. It derives width12 internally: widths9 and10 contradict F0=18 against F8/F9=0, while width11 contradicts F1=16 against F9=0.

## Argument

The preserved high17 forward profile gives D8=11 and the three possible reflected ports at column9. The double-zero source forces A9=0,E9=8,D9=14. Thus Dback9=1 and the existing ports give Uback9=0. The nongrowing D equation forces U9=9, Dback10=Uback10=0.

At column10 the growing E equation gives D10>=8, while reflected bounds give D10<=9. The nongrowing D equation and Uback10=0 exclude D10=8, yielding D10=U10=9, Dback11=Uback11=0. The next nongrowing rows give R9=R10=18, Q9=17 and Q10=17+Rback11. The growing Q row gives S9=15 and S10=16+Rback11. Since the low carry into S10 is1, the SAME column10 guard excludes S10=17. Consequently Rback11=0 and S10=16.

The reflected R11 bound, together with Uback11=0 and the nongrowing U equation, gives U11<=4. Combining this with Dback11=0, lowD11=1 and the nongrowing D equation gives D11<=1.

Finally the three growing equations at column10 allow F10 in {1,9,10,18}; the corresponding A10 lies in {1,9,10}. If A10=1, then E10=1 and the reflected carries at A10/E10 vanish. The growing A equation gives E11>=1, but D11<=1 in the growing E equation forces outputE11=Eback11=0. With lowE11=0 and the reflected bound E11<=9, this forces E11=0, a contradiction. Therefore A10 is not1, leaving F10=9 or18.

## Preservation and verification

Both old modules, old public theorems, old applied audits and private actual transport proofs are retained exactly. The new source is additive and reversible to e4adf770/7fab7b34. The full imported audits apply all8 and all7 inputs respectively. The source contains no sorry, admit, native_decide, added axiom or unsafe escape.

The author review contains39 source/interface checks and exact bounded arithmetic traces for the three local implications. These are source checks, not Lean compilation. Independent delta review is assigned to researcher387. Compiler/provider-original intake remains solely with researcher179; no new accepted theorem is claimed here.

## Preventive source correction R1

The independent reviewer identified two by_contra tactic calls whose availability was not established in the held Lean context. Both are replaced by explicit Classical.byContradiction followed by intro. The entire public statements and applied audits are unchanged. This is a preventive source correction; no compiler failure was observed. Original source17f386/ca0a8fe5 and complete reproduction3ca13e13 remain physically preserved in checkpoint308827c.
