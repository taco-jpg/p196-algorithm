# Lambda2 aligned cap: first true precision contact and no separated reset

**Status:** exact analytic original-arithmetic contact, with selected BigInt controls; not Lean-certified and not a recurrent or existence proof. This treats only the structurally selected contact h=s+2 in the aligned scale-gain lambda2 branch supplied by #963. No further rank or trajectory trials.

Let Y=10^(s-1), T=1000Y=10^h, s>=5, h=s+2. Write R=T/10, M=T^2-1 and

    N(A,B) = M[A(T^2+1)-B R]
           = A T^4 - K T^3 + K T - A,    K=B/10.

The aligned branch starts at N(10Y-1,200Y-20); its provider's exact separated formulas apply through the following previous row n5=N(88Y+22,9570Y-649), since A<T/10 and B-1<10^(d+2) there, d=digits(A-1). The next literal n6=N(176Y-66,19030Y-308) has K>T for the FIRST time. The n6 normalized width is 5h. This is the one contact where the separated same-next cap-reset candidate would instead have K<T.

## Exact physical overlap

The five normalized base-T blocks of n6, from MSD to LSD, are

    [176Y-68, 97Y+30, 800Y+1, 903Y-31, 24Y+66].

Indeed K=T+(903Y-31)+.2. The upper signed subtraction borrows twice, and lower K*T-A has no last block borrow because .2T-A=24Y+66>0. All blocks fit h padded decimal digits and the leading block has precisely that width. Their exact h-digit reversals in the same order are

    [240Y-429, 30Y+790, 100Y+8, 970Y-791, 660Y+420].

For example 176Y-68=175Y+(Y-68), whose low s-1-digit part ends 32 and otherwise consists of nines, reversing to .24Y-1. The other block identities follow by the same padded low cap reversal or zero padding. These are integer block identities, not carry-free digit guesses.

Summing the blocks with their reversed reflections and normalizing one carry gives f(n6) blocks

    [836Y+353, 67Y-761, 900Y+9, 933Y+759, 264Y-363].

These are EXACTLY the physical blocks of n7=N(836Y+363,99330Y+7601), so the formal aligned next formula happens to survive the first overlap.

The separated reset candidate n6*=N(150Y+414,3000Y+7631) instead has actual contact blocks

    [150Y+413,700Y-764,900Y,300Y+762,950Y-414],

with reversals

    [314Y+51,633Y-4,9,267Y+3,686Y-51].

Literal normalization gives

    f(n6*)-f(n6)=99 T^4/10.

Thus the earlier separated same-next repick is NOT a valid repick at this contact. Both source and actual n7 are nonpalindromic from outer digits (n6 head1, units6; n7 head8, units7). Their widths are 5h. The alternate source and its next are also nonpalindromic here (head1/unit6 and head8/unit7).

## All-cap reconstitution obstruction, the same contact only

Suppose some N(A,B) of width 5h has the same folded raw word as n6, with 0<A<T, 0<K=B/10, and a desired reconstituted bounded-residual role K=2A+O(1) or K=4A+O(1). For all sufficiently large s the latter condition gives k=floor(K/T)<=4. Write K=kT+v+f/10 with 0<=v<T and integer digit 0<=f<=9.

If f=0 the middle block is k (including if v=0), whose endpoint digit sum is at most4, unlike old middle block 800Y+1, endpoint digit sum9. Therefore f>0, and the normalized self-mirrored middle block is k+(10-f)T/10, since the outer negative anchor borrows. Exact equality of folded raw word at its outermost digit requires k+10-f=9, so f=k+1.

Write l=[A>f*T/10]. The high and low blocks are A-k-1 and f*T/10-A+l*T, respectively (if the latter is zero, its h-digit padding is legitimate). Their numerical sum is f*T/10-k-1+l*T ≡ l (mod9). In the known n6 the outer block sum is 200Y-2≡0 (mod9). Equality of all paired raw digits in the outer blocks implies equality of their digit mass, hence of their numerical sum modulo9. Thus l=0, A<=f*T/10=(k+1)T/10. If k=0 this contradicts actual width 5h, which needs A-1>=T/10. If k>=1 then K/A>=10k/(k+1)>=5, contradicting either bounded-residual target for sufficiently large A. A must grow with T by width 5h. The same argument with k=0 directly excludes ALL cap choices returning K<T at this contact, not just the chosen n6*.

For the direct separated larger-factor role, the actual outer h raw pairs of n6 are [7,13,5] 9^(h-6) [13,5,2]. In a separated template at rank M_(2h+j), j=1 or2, the same width would force outer anti-reflected cap length h-2j, since the outer factor exponent contributes 2j more digits. Its final cap raw must equal 18-7=11. The actual positions h-3 and h-5, respectively, are 13 and 9 (or 5 at the smallest boundary h=7). Neither is 11. This excludes only the corresponding direct separated higher-rank same-fold roles, not arbitrary overlaps, unequal-age paths or other representations.

Selected checker rows verify actual integer f at this one contact (plus the previous source link) and these block identities; they are sanity controls and not the proof of the all-cap result. No recursive scale/rank renewal or Lychrel seed is claimed.
