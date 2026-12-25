# History C: actual25 fifth-eight exclusion

Status: complete Lean source; independent source review pending; uncompiled and unreplayed.

## Exact original premises

For each independent b in {0,80,160}, retain original caps, actual31 prefix [8,10,10,9,13], and actual27 prefix [14,13,6,8,16]. All Q_s and H_s(k) below denote these same original rows and their actual high carries.

The first endpoint adds actual25 prefix [8,12,14,13,8] and proves False. The second endpoint removes exactly that branch from the existing four-case C history. It adds no width, suffix carry, phase28, or phase29 premise.

## Original-row proof

1. Exact C history4576 gives actual H25(5)=1 and actual26 prefix [17,5,10,7,18] in the selected fifth-eight case. Generic719e gives actual24 prefix [14,3,18,5,8].

2. Let x be actual24's sixth coefficient and c=H24(6). The actual moving24 depth6 edge emits actual25's fifth8:
   x%10 + (8+(x+c)/10)%10 = 8.
   With x<=18 and c<=1, the quotient is0 or1; the equation forces x=0.

3. Accepted WidthSix gives width>=6. If width=6, the same actual24 sixth coefficient is its scalar tail. Accepted Tail fixes that value to8,14,2 for b=0,80,160 respectively, contradicting zero. Thus width>=7 is derived internally. The next moving edge needs no additional theorem premise.

4. Let y be actual24's seventh coefficient, d=H24(7), and v be actual25's sixth. The actual moving24 depth7 edge gives
   y%10 + ((y+d)/10)%10 = v.
   Hence v<=10. The actual depth5 carry recurrence with H25(5)=1 gives (v+H25(6))/10=1. The actual25 depth6 stationary edge then gives actual26 sixth r in {0,1,9}. The v=9/carry1 crossing remains.

5. Existing e935 selects actual28 prefix [9,7,13,17,12] with actual H27(5)=0. The actual depth6 recurrence forces actual27 sixth u<=9. The actual26 depth6 edge reads
   (r+1)%10 + (18+(r+H26(6))/10)%10 = u.
   For r in {0,1,9}, this leaves u in {8,9}. H26(5) is never selected.

6. The actual27 depth6 edge gives actual28 sixth z:
   (u+1)%10 + (u+H27(6))%10 = z,
   with (u+H27(6))/10=0. Thus z is9,17,18; the u=9/carry0 crossing remains.

7. Exact2fb gives the same actual29 fifth k in {4,9}. The actual moving28 depth6 edge gives
   (z+1)%10 + (12+(z+H28(6))/10)%10 = k.
   For z in {9,17,18}, the output belongs to {2,3,11,12}, contradicting {4,9}. Both z=9 inlet possibilities remain.

## Retained three correlated cases

Common actual H25(4)=0 and H26(3)=0 remain.

| Actual25 prefix | H25(3) | H25(5) | Actual26 prefix | H26(4) | H26(5) |
|---|---|---|---|---|---|
| [8,12,10,3,4] |0|1|[17,5,1,7,9]|0|0|
| [8,12,10,3,9] |0|0|[17,5,1,7,18]|1|unspecified|
| [8,12,14,13,9] |1|0|[17,5,10,7,9]|0|0|

The consumer retains the unchanged surviving conjunctions from4576. It makes no full-C exclusion or P196 decision. The original four-profile source and metadata remain preserved.

## Source boundaries

Six exact complete local helper copies, six small scalar lemmas, one full original-row adapter, and one thin three-case consumer. The accepted Tail import is the actual P196.W20ScalarT240.Tail module. The initial source used the local store label NextTail as a module name; the one-line correction and exact original are retained. All declarations, proofs, and options are unchanged by that correction.

Compiler, replay, solver, census, cache, ledger, gate, and ref operations: zero.
