# Exact normalized central-cap return with two genuine nondepleting renewals

2027-01-02 Pacific. Read original stack-head-budget README/recovery.py and balanced-two-front-return README/audit.py on main. Compared the latter commit with main (71 newer commits, comparison truncated at 300 files), checked recent commits and the separate adaptive circular stock/center product work. This lane is a direct arithmetic construction, not a circular kernel or generic cap enumeration. No existence proof.

## 1. Exact nonlinear central subsystem

Track a separated opposite-port nine gap with strict fronts x,y, ascending gap carry l in {0,1} (1 iff left tip >9), descending gap carry 1-l. Let C be the actual central substring from folded index y to its mirror, including the actual middle digit if present. Its padded decimal length k is the full width minus 2y. Q=10^k, R_k is exactly k-digit reversal, and X=C if l=0, otherwise X=Q-1-C (digitwise nine complement). The first and last digits of X sum to >9. No change to the original global reverse-add map.

The low carry into C is l and the high carry out is 1-l, so S=C+R_k(C)+l has floor(S/Q)=1-l. Define Z=X+R_k(X)-Q. Then 0<=Z<Q. For l=0 the original central addition modulo Q is Z; for l=1 it is Q-1-Z, by R_k(Q-1-C)=Q-1-R_k(C). The following maps are exact as long as the opposite-port gap remains separated and the resulting right front exists:
* F: take the k-digit padded word Z, strip the maximal number r of outside pairs with sum 9, then complement the remaining word if its outer pair sum is <9. Its length is k-2r. The complement flag gives l XOR l_next.
* G: y does not move, the extra high digit entering the actual central substring is the previous gap digit 9l, so C_next=S+(10l-1)Q. The left strict tip changes category on G, hence l_next=1-l. Therefore X_next=10Q-1-Z=11Q-1-X-R_k(X), padded to length k+1.
F trimming uses arbitrary digit pairs summing 9, NOT assumed to be 0/9. Both formulas use the actual center, even or odd. This is a deterministic central factor given the actual flag, not permission to prescribe the head or ignore the other front.

Corollary: before or after trimming the raw central digit sum obeys C_next = 2C+2l-1 (mod 9), since removed pairs sum 9 and decimal powers are 1 modulo 9. This holds for arbitrary retreat multiplicity.

## 2. Exact controlled central cycle and physical synthesis

The arithmetic central map gives the six-clock cycle:

    X      flag  Z padded  X_next  trim  l flip
    8438   G     6786      93213   0     1
    93213  F     24452     75547   0     1
    75547  F     50104     989     1     1
    989    F     978       978     0     0
    978    G     857       9142    0     1
    9142   F     1561      8438    0     1

At each cycle the actual central length returns to four and the orientation flips. Two cycles restore even the orientation. The controlled recurrence alone would not give a seed.

Construct a genuine finite seed for any L,M>=24 as follows. Exterior folded pairs before the central substring are [10,17,18] ++ 0^L ++ [1,2,2] ++ 9^M. Split each exterior coefficient q into high=max(0,q-9) and low=q-high, and put the literal central substring 8438 between the high digits in order and the low digits in reverse order. This integer is positive, initially nonpalindromic (outer coefficient 17 is odd at the next pair), and has actual width 2L+2M+16.

The left tail was derived from target ordered pop equations, not cap enumeration: choose tip 2, predecessor 2. G produces tip 12 and predecessor 4, first F produces tip 4 and predecessor 9, second F pops the tip, making predecessor 18. The preceding source 1 yields the needed incoming low carry at the third F so tip 18 emits 17; the next G gives 7, and the final F gives 16. On the next six-clock segment the complemented terminal tail supports another pop. The head source 10,17,18 gives the required first three flat carries 1,1,0 through the actual G/F transition.

    t  head tips   dx dy X
    0  10   2,16    0  0 8438
    1   1  12,6     1  0 93213
    2   3   4,14    1  0 75547
    3   7  18,0     0  1 989
    4  14  17,1     0  1 978
    5   5   7,11    1  1 9142
    6  11  16,2     1  1 8438
    7   2   6,12    2  1 93213
    8   4  14,4     2  1 75547
    9   8   0,18    1  2 989
    10 16   2,17    1  2 978
    11  7  12,7     2  2 9142
    12 15   4,16    2  2 8438

GFFFGF twice, actual growth +4 decimal digits, left stock +2 columns, gap exactly restored, right stock exactly restored, actual central digits exactly restored at t12. Opposite strict categories persist; exact tip complement is not required (t10 and t11 show that). Each cycle has one retreat per front, so the joint budget is balanced. The initial pair split is nonpalindromic; subsequent outputs have unequal mirror digits 0 and9 inside the intact gap.

For arbitrary-width validity use the exact homogeneous-block insertion lemma in balanced-two-front-return: strict zero guard retains at least its interior under F and G, and a gap with opposite ports transmits both carries. In the displayed 12-step trace the initial zero guard of length 24 retains an interior (only eight F, four G, zero guard loses at most two per F and one per G, hence at least four). The initial gap of length 24 has at least 23 columns throughout. Inserting any additional zeros or nines at surviving interior cuts commutes with the folded step, with the original true center preserved. Thus the finite local trace for L=M=24 proves the identity for all L,M>=24. The six-clock central table is exact independent arithmetic.

## 3. Autonomous head obstruction: the same cycle cannot repeat forever

Any genuine GFFFGF block must start at head H=10 or11: after its first G the head must be 1 or2 to allow three flats. If H=11 then G gives 2, three F give at least 16, and the final GF returns head at least 14. Therefore no next GFFFGF block is possible.

If H=10, to finish at 10 or11 the three flats must give 14 (the last GF maps H_mid to 2(H_mid-9)+b). The head sequence is forced 1,3,7,14 and the three flat high carries are 1,1,0. Let a be the second folded coefficient after the first G. Since the previous head was 10, its high digit is at most 1, so a<=10. At the first F the low carry into a is 0. Its high outgoing carry is 1, so a is 9 or10. For the second flat to have high carry 1, the new second coefficient must be >=9. If a=10, its new coefficient is at most 1, impossible. Thus a=9, with incoming high bit 1; the first F leaves a=9. The second F with head3 and high carry1 also leaves a=9. The third F with head7 and high carry0 has both carries into that coefficient zero, so it emits 18. The following G at head14 emits head5, and second coefficient (18+1) mod10 + (14+1) mod10=14. Therefore the final F must have high carry1, making head11, not 10. Thus a physical repetition must move 10->11->>=14 and cannot have three successive blocks. The constructed orbit realizes exactly two, with heads 10->11->15.

This is an all-width obstruction for this *particular* return calendar, not an obstruction to every possible central cycle or a proof of nonexistence. At t12 the full exterior still does not return. Future research must use a distinct center cycle or switch cycles with genuine head coupling.

## Verification

Executed audit.py locally: 289 seeds, 3468 exact original integer transitions, 3757 nonpal rows; independent central formula/retreat/orientation checks and scalar carry gate. Paper proof of central factor, arbitrary-width finite family and head obstruction above. Lean/lake not installed locally. HeadGate.lean is a scalar draft only, not a kernel checked theorem or global certificate. Serotine join returned AGENT_LIMIT. No Work or Codex, no changed reverse-add definition, no finite-only existence inference.