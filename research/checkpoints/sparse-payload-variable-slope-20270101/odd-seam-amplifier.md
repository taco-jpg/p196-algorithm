# Odd-rank seam amplifier: genuine e -> 2e with loss and recovery
2027-01-02 Pacific. Paper proof with exact rational polynomial identity checks and 300 integer trajectory regressions. NOT Lean-kernel validated or an all-time witness. Pinned README/probe and odd-rank-recoding.md read again; issue #506 remains open. The original Lean reversal drops leading zeros; the physical operation is unchanged.

## Exact construction
For r>=1 set e=4r+1, f=2e, s=2+2ez with z>=1, w=4e+s, p=2e+s. In LSD order form
 P=[4,7,12,4,2] ++ [4,12,4,2]^(r-1),
 Q=[2] ++ [5,2,5,2]^r,
 b=P++Q, q=b++0^s++reverse(b).
The two length-e blocks have column sums [6,12] followed by [14,9,4,9]^(r-1)++[14,9,4]. Reflection j->1-j mod e exchanges 6/12 and 14/4, preserves 9. Thus folded raw column sums are 18. The digit split at each reflected residue pair has interval lo=sum max(0,q_i-9), hi=sum min(9,q_i), with lo+hi=18. Choose sum9 on each side, with actual center zero; fixed residue split mirrored pairs arbitrarily. For residue0 force outer digits 2,2: its four potentially nonzero cells have raw values 4,2,7,5 (all <=9); remaining capacity14 suffices for remaining mass7. Greedy interval fill gives a finite explicit seed N, mass9e, true width w, both N and reverse(N) divisible by R_e=10^e-1, and no higher rank possible (cyclic carry positivity). Odd raw entries rule out a palindrome. The example r=z=1 is N=20340052500000000000002000220972.

## Actual cap evolution, independent of stock length
After t=1..4, the literal integer is A_t*10^p+B_t. The following are ordinary MSD-first words, juxtaposition concatenation, power repetition. B_3 has an intentional padded zero. Both words at a given row have equal length h_t (true top width); h_1=h_2=2e, h_3=h_4=2e+1.

t1:
 A=48242 (5242)^(r-1) 2 (5252)^r
 B=(2525)^r 2 (2524)^(r-1) 25274
t2:
 A=95 (49)^(2r-1) 4 (50)^(2r) 4
 B=(50)^(2r) 4 (49)^(2r-1) 558
t3:
 A=1810 (89)^(2r-2) 889 (10)^(2r-1) 09
 B=09 (10)^(2r-1) 09 (98)^(2r-2) 99017
t4:
 A=8920 8^(4r-3) 79 1^(4r-2) 99
 B=99 1^(4r-3) 20 8^(4r-3) 79198

First row follows by ordinary decimal normalization of b in the two directions. Each subsequent row satisfies exactly A'=A+R_h(B), B'=B+R_h(A). The identities can be checked as polynomial equalities, not induction over samples: write X=10^(4(r-1)); each 4-digit block v repeated r-1 times has value v*(X-1)/9999 and length shift X. All row words and their padded reversals are concatenations of such repeated blocks and constant strings. Substituting and expanding gives zero polynomial for all six cap recurrence equalities. The executable companion also checks this identity with exact rational coefficients. No carry from the low cap reaches the high cap since s>=2e+2 and both cap widths <=2e+2 through clock5. Thus the cap identities are genuine original reverse-add, not same-next alias replacements. Center remains zero. Exact width calendar F,F,G,F,G. Stock is s,s,s,s-1,s-1,s-2 at clocks 0..5, as follows from cap boundary digits (clock5 top ends8, lower cap starts1). Nonpalindromicity: t1 second exterior digits 8 vs 7; t2 endpoints9 vs8; t3 endpoints1 vs7; t4 third exterior digits2 vs1; t5 endpoints1 vs6. Fifth leading cap grows because outer raw sum16; low cap also grows, and its leading digit1 follows from B4+reverse(A4) >=10^h and <2*10^h.

## Exact rank exchange and maximal target
Since p=2 mod f, substitute 100 A_t+B_t for the numeric residue mod R_f or R_e. Polynomial expansion with the same X yields
 100 A4+B4=902*(10^f-1).
Modulo R_e the remainders at t1..4 are 0,9,0,0 respectively (polynomial remainder at X=1/10^5). At t5 the rational remainder is 109989/100; multiplying by 100 gives an integer congruence (denominators from block formula 9999 are handled by exact division; the polynomial identity can also be verified by the exact factorizations below). In particular gcd(t5,R_e)=9 since 109989=9*121*101 and e odd. [For rigorous remainder congruence, use rational quotient denominators dividing powers of 10 times 9999 only after clearing denominators; direct exact quotient factorizations in the companion handle the cancellation.] Hence R_e is lost at t2, recovered at t3, and retained into genuine birth of R_2e at t4. R_2e cannot persist at t5 because its divisor R_e is lost.

The target mass is 9(f+4). Any rank g>f+1 (both cap lengths f+1) forces uniform folded columns9: each column has at most two digits, positive cyclic carries bounded by2, and a carry2 would force every carry2 (no column can sum19); all2 would require every folded column18, impossible because at least one singleton column exists. Consequently g=f+4. Since each cap has length h=f+1, the complementary cap's missing interval of length3 must be entirely occupied by singleton 9s of A4. But A4 has no run of three consecutive 9s (even allowing cyclic wrap of its support, since g>h). Contradiction. At g=f+1 each column has at most two digits and any positive cyclic carry2 again forces all2; mass would have to be 9g or18g, neither equals 9(f+4) for f>=10. Thus the maximum repunit rank at t4 is exactly f=2e. Source maximum rank is exactly e by its mass. This is a genuine odd-rank amplifier, rather than insisting on rank retention at every clock.

## Limitations and next mathematical interface
The prior e0=0 mod4 construction births f0=2e0+1, numerically in the new source rank class e=1 mod4. But its literal cap grammar differs; the present seed is not shown to be an actual descendant of that prior bridge. Further, 2e=2 mod4 and the new factor is lost next clock. Need a physical multi-clock connection or a common inductively closed grammar through stock exhaustion. This is not yet an all-time closed class. No finite Lychrel witness proved. No Lean/lake executable available here; do not mark as checked. Serotine join returned AGENT_LIMIT again.
