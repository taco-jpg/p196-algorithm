# Post-J exact alias fibers and isolated-marker variable-rank barrier
2027-01-02. Paper derivation with exact integer regression, not a kernel-validated result. Both original pinned files recovered. Original Lychrel196 definitions unchanged.

Let e>=10 be even, Q=10^e, J=160Q^3-97Q^2+31Q+5 from uniform-alternating-signed-corridor.md. Set X_0=J, X_(i+1)=step(X_i). These are physical states, not replacement aliases.

## Exact extended physical corridor
For i=0..4 the coefficient quadruples (A,B,C,D) of A Q^3+B Q^2+C Q+D are:
(160,-97,31,5), (660,33,341,-44), (1320,-924,671,22), (3520,836,7381,-847), (7040,-8327,13761,-594).
10 X_5=130900Q^3-176539Q^2+175230Q-12870.
Proof by padded block reversal: normalized blocks for i=0..4 are respectively
[159|Q-97|31|5], [660|33|340|Q-44], [1319|Q-924|671|22], [3520|836|7380|Q-847], [7039|Q-8327|13760|Q-594].
Each lower block is exactly e digits; top block uses its ordinary width a=3 or 4. The reverse is rev_e(last)*10^(2e+a)+rev_e(second-last)*10^(e+a)+rev_e(second)*10^a+rev_a(top), which gives the displayed identities by substitution. The fractional coefficient at clock 5 is essential. Widths are 3e+3,3e+3,3e+4,3e+4,3e+4,3e+5. The LSD-first raw folded tapes (exponents on a symbol denote repetitions) are:
* i=0: 6,5,9^(e-2),10,3,3,0^(e-3),3,3,10,9^(e-2),5,6.
* i=1: 12,11,9^(e-2),0,7,6,0^(e-3),6,7,0,9^(e-2),11,12.
* i=2: 3,5,1,9^(e-3),10,7,13,6,0^(e-4),6,13,7,10,9^(e-3),1,5,3.
* i=3: 6,10,3,9^(e-3),0,16,6,13,0^(e-4),13,6,16,0,9^(e-3),3,10,6.
* i=4: 13,0,7,18^(e-3),1,12,14,6,1,0^(e-6),1,6,14,12,1,18^(e-3),7,0,13.
Each contains an odd entry, hence X_0..X_4 are nonpalindromic. X_5 begins 1 and ends 3. Digit masses divided by 9 are e+1,e+2,e+2,e+3,2e. All preimages of X_(i+1) have the same source width: targets 1,3,4 begin with 6,3,7 respectively and cannot arise by a growing transition; targets 2,5 have endpoint pairs (1,2),(1,3), excluding a same-width source by the inverse carry equation (negative outer RHS). The pinned raw reconstruction therefore fixes the entire q.

## Rank-e fibers
Fold modulo e, k=(width-1) mod e, Q_j=sum q_i by residue. The initial exceptional Q_j vectors, followed by 18s (except i=4), are
i=0 (28,16,28); i=1 (27,36,27); i=2 (28,26,26,28); i=3 (28,35,35,28).
For i=4, Q=(38,33,33,38,37,36^(e-6),37).
Every cyclic carry is strictly positive: each rotation of the nonzero nonnegative digit-column tape is a positive multiple of 10^e-1. It is at most r=ceil(width/e)<=4. Hence U=ceil(Q_j/10), V=10U-Q_j, and stride c_(j+2)-c_j=U_(j+2)-V_(j+1) are exact. On the long Q=18 region both paired carries equal 1; each parity is anchored. Backward stride gives the unique possible carry vectors, followed by 1s:
i=0 (2,1,1), i=1 (2,2,1), i=2 (2,2,1,1), i=3 (2,3,1,1).
For i=3, t_1=28 exceeds the digit capacity min(9,10)+min(9,16)+6+3=27. For i=4, U_0=4, c_0<=3 from positive mirror carry, while c_2=c_0+4-7=c_0-3<=0, impossible.
For i=0,1,2 the independent reflected residue classes give the exact counts:
i=0: 96 choices in pair {0,2}, 24 in fixed residue 1; all other independent orbits have 10 choices, including the other fixed residue. Total 2304*10^(e/2-1).
i=1: 21 choices in pair {0,2}, 64 in fixed residue 1; other orbits as above. Total 1344*10^(e/2-1).
i=2: 84 choices in pair {0,3}, 25 in pair {1,2}; other e/2-2 pairs have 10 choices. Total 2100*10^(e/2-2).
The exceptional counts are coefficients of products of finite interval polynomials: for each index in representative residue j choose x in [max(0,q_i-9),min(9,q_i)], except x<=q_0-1 at i=0 (true leading digit on reflected side must be positive). For i=0,1,2 the exceptional raw columns are respectively (6,10,3,9) at j=0 with sum 19, (12,0,6,9) at j=0 with sum 19, (3,10,6,9) at j=0 with sum 19 and (5,7,13,1) at j=1 with sum 18. Fixed residues are independent reflected splits: (5,3,3,5) or (11,7,7,11), giving 6*4 and 8*8. No true-center ambiguity (odd source width has its center in the other fixed residue, where q=0). Every counted representative is nonpalindromic (same odd q) and actual step equals the target. This is a complete fiber classification, not a physical choice of next orbit state.

## All higher ranks excluded across all five clocks
For rank f>=e, r=ceil(width/f)<=4 and every cyclic carry positive. Thus every folded column must have V in [2,2r]. In particular Q_j=19,20,30,50 are universally forbidden (V=1 or0). Charge sum ceil(Q_j/10)=2 digitSum/9 and f<=digitSum/9 are necessary. At f equal to the mass/9 all carries must equal 1 so every Q_j=18.
For clocks 0..3 the mass bounds leave at most 1,2,2,3 ranks above e. At i=0,f=e+1 Q_0=19; i=1,f=e+1 Q_0=19, f=e+2 Q_0=27; i=2,f=e+1 Q_0=20, f=e+2 Q_0=25. At i=3,f=e+1,e+2,e+3 the charge excesses are 1,4,2 respectively, obtained by folding the displayed tape.
At clock 4 the mass jumps to 2e, so a fixed-offset argument would be inadequate. If f>width/2 a rank-f integer of that width has a central run of nines of length 2f-width, hence centered raw 18, contradicting the exact central zero stock. For every e+5<=f<=floor(width/2), residue e contains exactly two positions e and e+f; q_e=1 and q_(e+f)=18 because its reflected index 2e+3-f belongs to [3,e-1]. Hence Q_e=19, V_e=1, impossible. This handles the entire linearly growing rank interval in one isolated-marker argument. Remaining f=e+1..e+4 have respectively Q_0=50, charge excess 2, Q_1=19, and charge excess 2. Therefore no higher-rank alias at any of these five physical clocks, even through factor loss.
General reusable marker gate: in any nonzero width-w physical raw tape, if a residue column at rank f with ceil(w/f)<=4 sums to 19 (or a positive multiple of 10), then no positive rank-f representative exists. This applies independently of the other folded columns, of actual factor survival, and of payload digit splits. The separated extreme plateaus above make it applicable on a variable interval of ranks.

## Verification and gap
Exact JS regression in f9ece44a6af4180f5f1e68236aa45f7908698b23: 480 physical transitions, 10848 rank tests, 96 even ranks 10..200; all final assertions pass. Initial incorrect rational coefficient at X_5 corrected before final run. The broad isolated-marker argument is analytic, not inferred from the scan. Lean unavailable locally; the separate arithmetic draft does not establish the full theorem. Serotine AGENT_LIMIT. No all-time closure, no finite Lychrel witness. Further work must escape the two-plateau geometry or use a different lower-rank physical regeneration; merely choosing one of the exponentially many aliases cannot preserve payload information.
