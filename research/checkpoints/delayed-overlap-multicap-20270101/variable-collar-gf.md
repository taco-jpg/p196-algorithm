# Two independently pumpable physical GF bridges, reciprocal sign switch, and delayed slack

2027-01-01. Distinct continuation of the multicap delayed-overlap lane. Baseline 78eaf1cc0e78bb6bdb23a434a901f58c3ad2aa70; native reciprocal cross-sign work bdf3991963f6d4bc3ac5902486b58b466a796587 is a different GG route. This document uses original unpadded decimal reverse-add f(n)=n+rev(n). G denotes a growth clock, F a flat clock. No all-time existence result.

## 1. Two independent pumps, actual GF and genuinely unfactored intermediate

Write digit repetition as [a]^k. Let j,h>=0, t=2j+2. Define p_+=4j+8+4h, p_-=p_++1, Q=10^p for the relevant p, R=10Q. All digit strings below have their indicated padded widths.

Plus:
  J=(02)^j 0^(2h+4) (90)^(h+1), of padded width p-t.
  E=10^t(J+1)-1, x=(Q+1)(2Q+E).
Minus:
  J=(02)^j 0^(2h+4) 9 (09)^(h+1), of padded width p-t.
  E=10^t J, x=(Q-1)(2Q+E+1).

Both x have actual odd width 2p+1, leading 2 and units 9. The original y=f(x) has even width 2p+2. Its folded row is exactly

  plus:  [2] 2^(2j) [1,10] 9^(4h+3) [10,1] 2^(2j) [2];
  minus: [2] 2^(2j) [1,10] 9^(4h+4) [8,17] 16^(2j) [16].

These are full physical rows, not padded or projected rows.

General carry derivation. An odd plus source with a+e=10+d, E=10^t(J+1)-10+e, J units<=8, is a|(E+a)_p|E_p. An odd minus source with a-e=d>=1, E=10^t J+e, J units>=1, is a|(E-a)_p|(Q-1-E)_p. For both, scan ordinary source pair sums from head inward. Their initial sum is 10+d (plus) or 9+d (minus). True doubled center is 2d (plus) or 2(10-d) (minus). The first t-1 paired collar positions, simultaneously viewed from each end of the ORDINARY folded row (not the numeral), have sums (9+u,u) in plus, (9+u,18-u) in minus, where u are the leading t-1 J digits. Remaining J digits form a body; if its mirrored raw sum/skew label is b, the two exceptional seam sums are (b,b+1) in plus or (b,17-b) in minus, and ordinary body pairs have sums (b,b) or (b,18-b). An actual body center has even sum in plus and 9 in minus. These identities follow by reversing the literal J+1/J-1 borrow of length one at the seam, and the t-1 repeated 9/0 columns. In our J strings the left half of body labels is (0,9)^(h+1) with true middle 0 in plus, and (0,9)^(h+1),0 with even body in minus. The collar digits are (0,2)^j,0.

A G port is (l,h,d) (low carry, backward high carry, delayed high digit). The transition from (l,h,d) to (L,H,D) on raw q with emitted y satisfies
  L=floor((q+l)/10), h=floor((q+H)/10),
  y=d+(q+l)%10, D=(q+H)%10.
The physical head port is (0,1,1). The actual true center raw c requires h=(c+l)//10 and last output d+(c+l)%10. These are exactly the original folded carry equations (see FoldedDecimal.odd_folded_trace_sound and folded_emission_overflow in lean/P196/Foundations/LychrelDigitSums.lean).

The companion verify-variable-collar-gf.py contains the exact finite paired-port certificate. The collar loop S1->S2->S1 is a full-state two-edge loop with labels 0,2; for j>0 repeat j-1 times and exit S1->S2->S0 with the same labels, then S0->S3 with label0. For j=0 start directly at S0. Both initial states are anchored at the actual head11, and the actual center2 or16. The seam S3->A is label0. The body loop A->B->A has labels9,0 and complete identical end state; take h copies then A->B. Plus ends with the true middle transition of raw0 and emitted9 from B.left to B.right. Minus takes one additional paired edge B->T on labels0 and18, and T.left=T.right. This establishes the two independent pumps for EVERY j,h, not only sampled widths. No fictitious terminal/carry is used.

Now y has head raw2, so f(y) is flat. With U=un-normalized positional value of the length-r folded row, r=p+1, V=its reversed value, f(y)=R U+V. Plus has U=V. Minus has U+V=2(R-1). Hence f(y)=(R+1)U in plus or (R-1)(U+2) in minus. Straight decimal normalization of the above words gives
  C_+=2^(2j+2) 1 0^(4h+4) 1 2^(2j+1),
  C_-=2^(2j+2) 0 9^(4h+5) 8 7^(2j) 8,
so f(y)=(R+s)C_s.

Safety: x starts2, ends9. y has ordinary raw1. The plus cap C_+ is not a palindrome (different lengths of the two runs of 2). For minus D=C_--1 has mirrored pair 2+8=10 (one beyond the trailing 7 run), not 9; a disjoint-minus palindrome would require all cap mirrored sums9. Thus x,y,f(y) are nonpalindromic.

Unfactored intermediate: at rank r, an even disjoint-plus numeral must have identical halves; an even disjoint-minus numeral must have complementary halves (or the all-nine endpoint). The true center output digit, beginning the low half of y, is2 in plus or7 in minus, whereas the high half begins1. The plus y cannot have identical halves, and the minus y cannot have complementary halves. The other sign is excluded by the displayed folded row: plus head/tail 2,2 are not complementary to18; minus 2,16 are not equal. No strictly larger disjoint rank is possible either, since a larger disjoint factor forces terminal folded 0 (plus) or18 (minus), whereas the terminal of y is2 or16. The old factor is also lost: the true t-borrow correction modulo Q+s is +/-11(Q-W), W=10^(p-t), whose absolute value cannot be an integer multiple of Q+s (reduce to (11-k)Q=11W +/- k with 1<=k<=10; W<=Q/100). Thus this is genuine GF through an unfactored intermediate in the original, new, and larger disjoint factor roles.

The two parameters independently grow the collar and the center body. This is strictly more than choosing a fixed three-cap endpoint.

## 2. Reciprocal GF sign switches with one shared full-port loop

This is distinct from the native two-growth reciprocal bridge. In the above source grammar take t=1, plus d=4 (a=5,e=9), or minus d=5 (a=5,e=0). Both head raw14. Let the left-half body labels be [4] followed by k copies of
  b=[4,6,2,8,0,9,18,1,7,3,5,5,3,7,1,18,9,0,8,2,6,4]
and the first11 entries of b for plus, first5 for minus. In plus use the reflected same labels, even body; in minus use the reflected complemented labels 18-b and a middle9. Actual J is obtained by digit splitting: for plus choose high=max(0,b-9), low=b-high, except outer choose high=max(0,b-8) to make units<=8; for minus choose low=max(0,9-b), high=low+b-9, except outer choose low>=1. Thus J+1/J-1 has exactly the stipulated one-column carry/borrow.

The literal initial paired port for plus is ((1,0,4),(0,0,5)), anchored at true head14 and center8, emitted head5, terminal13. The exceptional seam (4,5) emits (9,9) and enters ((0,0,4),(0,0,4)). The 22-label loop in the companion script returns to that full pair; emitted left labels alternate8,10 and right labels10,8. The first11 entries terminate at identical ports (0,0,5); hence true middle closure. For minus, complement only the RIGHT port by (l,h,d)->(1-l,1-h,9-d). Complementing raw q to18-q complements the emitted sum to18-y exactly. Its actual center is10, emitted terminal5. The exceptional seam (4,13) emits (9,9). The same loop is valid, and the first5 entries terminate with an actual middle9 transition emitting10 between (0,1,1) and (0,1,0).

Consequently the intermediate full folds at new rank r are
  plus->minus, r=26+44k: [5,9] (8,10)^((r-4)/2) [9,13],
  minus->plus, r=15+44k: [5,9] (8,10)^((r-5)/2) [8,9,5].
Their outer5 guarantees the second physical clock is flat. From U+V=2(R-1) or U=V respectively, the resulting exact caps are
  C_minus=(65900*10^(r-4)+155)/11,
  C_plus=(659000*10^(r-5)-155)/11.
The old factor is lost via the same borrow correction with W=Q/10; (11-k)Q=11Q/10 +/- k impossible at these widths. The intermediate is not aligned at new rank either: the plus->minus y has leading half prefixes 144 and 854 (third pair sum8 instead of9), and minus->plus y has half prefixes 144 and145 (not identical); the other sign and all larger disjoint ranks are excluded by terminal13 or5 and the fold symmetry. The prefixes follow directly from the head and first two seam edges and the true center of the G step. Source and intermediate safe by unequal outer digits / odd raw9. Minus cap D=C_minus-1 is 1 modulo 9, since 11*C_minus=65900*10^(r-4)+155 is 4 modulo 9. Thus D+rev(D) cannot be 0 modulo 9, as a palindromic disjoint-minus state would require; plus C_plus has leading5, last5 but asymmetric following digits 9 versus9 then9 versus8, so not a palindrome. The exact endpoint words can also be checked directly by the companion replay.

The endpoint caps are not the native B-adic reciprocal coefficients. They show two physical GF opposite-sign bridges, not a closed alternating recurrence.

## 3. Arbitrarily long safe disjoint delay, with important alias qualification

Let L,M>=1, p=2L+1+M, Q=10^p, r=p+1+L, R=10^r, c=p+1-L=L+M+2. Let J be any positive M-digit palindrome. Take
  n=(Q-1)(Q+10^(L+1) J+1).
Its exact first growth emits the full ordinary row [1,0] 9^(L+M-2) [18,17] 18^L with true even width 2p+2. This follows from the odd minus source q=[10] 9^(L+M-1) [8] 18^L, true doubled center18. At the head q10 has l=0,h=1,H=0; the intervening9 carry port is (1,0,9); the q8 changes low carry from1 to0 and emits18; first trailing18 emits17 and changes low carry to1, all subsequent18 emit18, and center18 with incoming1 emits19 mod10=9 paired with delayed9. All actual width and carries match.

The crucial correction: already f(n)=(R-1)*11*10^(c-2). This is not a genuinely unfactored intermediate at the larger rank. Indeed the source folded prefix [10]9^(L+M-1)[8] is anti-complement18, followed by L copies18 and center18, so n has a same-next disjoint-minus representative at rank r. The next true value is
  f^2(n)=(R-1)(11*10^(c-2)+99).
Set D=11*10^(c-2)+98. While D<R and w=decimal width(D), disjoint cap arithmetic is EXACT
  (R-1)(D+1) -> (R-1)(T(D)+1), T(D)=10^w+D-rev(D).
T(D)>D and T(D) is 1 mod9 (initial D is also 1 mod9). If a disjoint-minus state were palindromic, reversal identity would give D+rev(D)=10^w-1, so 2D=0 mod9, contradiction. Thus every state before overlap is safe. Width(D) grows by at most one per T clock. Since w initially c and overlap requires width at least r+1, there are at least 2L+1 actual safe disjoint clocks before contact. Increasing L gives arbitrarily long real delay, without a fixed-time simulation assumption. Contact eventually occurs by strict increase; safety after it is not proved.

This construction DOES NOT establish a rank-renewal recurrence. For the displayed source n, E=10^(L+1)J has precisely L leading padded zeros and L+1 trailing zeros. If E were a skew D0-rev_p(D0) from a preceding full-rank disjoint cap, divisibility by 10^(L+1) would force each of the first L+1 outer signed differences to vanish (successively use units modulo10, divide by10); the remaining skew magnitude would be <10^(p-L-1), whereas E has width p-L. Hence this is not a first-overlap reachable skew. Moreover an actual predecessor of this particular n (leading1, units9) must grow from width2p: a flat input outer9 could not give leading1. The first L+1 low output digits9 force raw9 and backward high carry1, hence first L+1 high digits after the carry must be0. This requires the first digit of (J-1)_M to be0, impossible for M>=2 or J>=2. Only M=1,J=1 survives; then n itself equals (10^(3L+3)-1)(10^(L+1)+1) by (A^2-1)(A^2+A+1)=(A^3-1)(A+1). Thus no novel return has been hidden by changing representatives. A different same-next representative may be reachable through an unfactored predecessor, which is exactly the remaining positive time-skew question.

## 4. Closure attempt and remaining scope

The two independent pumps do not automatically remain renewable: after contact the variable collar families have a different head/carry grammar. In particular for a plus source of section1 with alternative outer split a+e=11, any actual flat predecessor in the same-rank no-carry plus chamber would require output outer digits6,5 (the two flat output digits differ by 0 or1, high>=low). Then the preceding inner K must satisfy
  K+rev_(p-1)(K)=10^(p-1)+10^(t-1)(J+1)-1.
For j>=1 the trailing t-1 nines of this sum force the first t-1 high digits after its carry to be zero (raw9, low carry0, backward high1), but J begins 02, contradiction at the second digit. Analogously minus with a-e=2 would require actual outer6,5 and
  K-rev_(p-1)(K)=10^(t-1)J.
For j>=1 the trailing t-1 zeros force t-1 zero signed outer pairs and a smaller magnitude than this J permits. Thus long collar pumping cannot be justified as a retained same-rank flat predecessor, even using the free outer digit split. The required new predecessor is genuinely unfactored or changes rank before coalescence. These are scoped obstructions, not claims about all possible same-fold representatives.

Independent finite diagnostics: python3 verify-variable-collar-gf.py produced
  PASS independent collar/body pump edges; 324 literal clocks
  PASS reciprocal GF sign-switch full-state pump; 52 literal clocks
  PASS slack alias diagnostic; 9 seeds; 355 safe precontact clocks; no all-time claim

The finite full-state loops and exact algebra prove the parameterized bridges; the literal tests are not an induction in time. Lean 4.19 executable is absent and github.com network DNS unavailable in this container; no compiler or official replay claim. The Lean companion `VariableCollarGF.lean.txt` (980f7c27199a9353471b87bf2888c5f19f0105f8) is a draft of the exact carry/pump formalization, pending strict checking and completion of the list-to-original-numeral family binding. No scheduled task or task slot changed. The open mathematical gate is actual all-time safe renewal through the contact with a genuinely different folded representative at positive net time, not another longer finite cap trajectory.
