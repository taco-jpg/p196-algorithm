# Run 10 — delayed even-width signed-rank obstruction

2027-01-01. Current main README, check.py and run9.md read. Issue506 latest observed root anchor 8297686676 and native anchor 8297535583 explicitly open; public MathWorld/OEIS remain conjectural. Serotine join rejected AGENT_LIMIT; no new registration or message. No Lean executable locally. Paper result, not a certified existence proof.

## Exact post-exit geometry

Let l>=2 be even, X=10^l, and use run8's exceptional row
f=(100X^2-1)(4400X^4+1010X^3+781X^2+101X+44)/9.
Write T(n)=n+rev(n) with genuine decimal reversal, g=T(f), h=T(g), z=T(h), H=3l+3, L=2H.

For l>=6, direct reversal of run9's g block table, regrouped into the leading five digits and six l-digit blocks, gives:
 
block | g | rev(g) | h (leading block now six digits)
---|---|---|---
6 | 97777 | 86777 | 184555
5 | 7^(l-5)99122 | 7^(l-6)800222 | 5^(l-5)99344
4 | 2^(l-5)39700 | 2^(l-5)39700 | 4^(l-5)79400
3 | 0^(l-4)2020 | 0^(l-4)2020 | 0^(l-4)4040
2 | 0^(l-3)793 | 0^(l-3)793 | 0^(l-4)1586
1 | 2^(l-2)00 | 2^(l-4)2199 | 4^(l-2)00
0 | 8 7^(l-3)68 | 7^(l-1)9 | 6 5^(l-3)47

Here digit^k denotes repetition; ordinary block addition has carry one out of blocks 0 and 5 only. In block 1 the reversed block equals 2^(l-3)199 (equivalently 2^(l-4)2199). For l=2,4, h is respectively 184996944055860057 and 184559934794004040158644006547, directly from f.

The true width of h is L. Let q_i be its reflected raw pair sum. For l>=6, its prefix is [8,12,9,10^(l-4),11,5,9], where 10^(l-4) here means l-4 repetitions of the raw integer ten, not exponentiation. Also q_(H-1)=q_(H-2)=4. For l=4 the prefix is [8,12,9,11,5,9] and both central-adjacent q values are 4; for l=2 the prefix is [8,13,4] and q_(H-1)=4 (q_(H-2)=9). These follow by reading the blocks or the exact short rows. In all cases q0=8, q1>=10, and h starts 1, ends 7; z has true width L, starts 9 and ends 8: outgoing carry at position L-2 is 1 by q1>=10, outer q0=8 produces top9 without overflow. Both rows are nonpalindromic.

## New universal delayed exclusion

For every even l>=2 and every integer s>2l+2, no positive N with T(N)=T(h) is divisible by 10^s-1 or 10^s+1.

First N must have width L or L-1 by T(N)>=N and T(N)<2*10^digits(N). A width L-1 precursor producing z would have leading digit1 due to overflow, contrary to z starting9. Thus N has width L; run9's reflected carry uniqueness argument applies also with final carry0, so its physical reflected raw sums equal q exactly.

Use run9's exact signed cyclic integration: sigma=+1 (negative factor) or -1 (positive factor); t_j=sum_k sigma^k d_(j+ks)(N)=10c_j-c_(j-1), c_-1=sigma*c_(s-1). If s<L/2 and s>2l+2 there are at most three lanes and at least one residue with only two. The carry bounds from run9 are 0<=c<=2 for sigma=+1, -1<=c<=1 for sigma=-1, derived from max/min and propagation. In particular a sum of two folded t values cannot have residue mod10 in {1,2,3,4,5} for the minus factor, or {3,4,5,6,7} for the plus factor. This remains true when the predecessor is the wrapped carry (for the positive factor its sign may change but absolute bound stays1).

Case A: 2l+3<=s<H. Set d=H-s, so 1<=d<=l. Exactly the first 2d residues have three lanes. Choose j=d-1 except when d=l>=4, in which case choose j=d-2. Let b=2d-1-j. Reflection maps each of the three positions at j to the corresponding reversed lane at b; because three lanes have even reversal parity for both signs,
t_j+t_b=q_j+sigma*q_(j+s)+q_b.
Here q_(j+s)=4: j+s=H-1 normally, H-2 exceptionally (l>=4). Write A=q_j+q_b. For l>=6 and d=1,2,3,4..l-2,l-1,l respectively, A=20,21,19,20,21,19 (empty ranges ignored). For l=4, d=1,2,3,4 gives A=20,21,20,18; for l=2, d=1,2 gives A=21,17. Hence in every case 17<=A<=21. For minus, t_j+t_b=A+4 is in [21,25], forbidden; for plus it equals A-4 in [13,17], also forbidden. This uses two nonuniform folded residues simultaneously rather than a center-zero argument.

Case B: s=H. Exactly two lanes at every residue. For minus, 0<=c<=2 follows from 0<=t<=18, including the cyclic wrap. At residue0 and its reflected residue H-1, the sum t0+t_(H-1)=q0+q_H=12; the same sum-of-two carry congruence excludes it. For plus, |t|<=9 implies c=0 (nonzero extremum would require predecessor of same sign around the cycle, impossible with the sign reversal at wrap). But t0-t_(H-1)=q0-q_H=4, contradiction.

Case C: H<s<=L. Central positions H-1,H are both single-lane residues. In minus sector 0<=c<=1 by the two-lane bound and existence of a single lane, excluding a carry2 propagated around the entire cycle. A single-lane digit must be 0 or9. Their sum is q_(H-1)=4, impossible. Plus sector all carries zero as above, so all single-lane digits zero, again impossible. Case D: s>L both factors exceed N.

This excludes the entire immediate AND one-clock-delayed repair of the exceptional exit, by literal divisibility or genuine same-next reembedding, across all larger strides, not just one proposed width. No choice of physical digit split or nonuniform carries can evade the stated congruences. It does not rule out delayed reembedding at z or other payload species.

## Pivot

At z=T(h) the outer raw sum for the next step is 17, so a genuine width growth occurs; the flat even-width witness above cannot simply be reused. The next meaningful task is to derive z's reflected pair tape and search symbolically for a larger-stride physical same-next representative with the correct signed cyclic carry endpoint, or change the shifted-pair identity before rank birth to produce A outside [17,21]. If feasible, use a constructive digit split with changed quotient residue and require closure at the next actual macro. No grid expansion, no all-time recurrence or finite Lychrel seed established.

Evidence: run10_check.py, six representative groups l=2,4,6,10,20,40, selected symbolic boundary witnesses (not a stride scan). Initial assertion that q_(H-2)=4 also for l=2 failed; corrected short case, rerun passed. SHA256 ef92abbbaab4c380c4bb41ad425718c997d61687f21d4c78f3a36d0d07297db9. No Lean execution.
