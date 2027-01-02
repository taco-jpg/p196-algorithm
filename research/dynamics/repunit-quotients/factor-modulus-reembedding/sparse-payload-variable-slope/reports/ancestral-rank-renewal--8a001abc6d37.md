# Growing-ancestry rank doubling with an extra retained clock

2027-01-01. Paper-level exact construction, executed Python corroboration, not Lean checked. This redesign escapes the specific 3,5,4*,{14,15} entrance obstruction of jump-ancestry-obstruction.md, and supplies a genuine G in the ancestry. It is NOT an all-time renewal.

Let r>=3 be odd, e=2r, f=4r, D_j=10^j-1. Tapes are LSD first; juxtaposition concatenates, exponent repeats, [a,b] means literal coefficients (possibly >9). For a tape p write val(p)=sum p_i 10^i and raw(n)_i=d_i+d_(width-1-i) on the TRUE decimal width.

Put L=[5,0][10,10,0,0]^((r-1)/2). Define symmetric tapes
 C=L[3][10,10,2,13,0,0,13,2]^((r-1)/2)[10,10,3]reverse(L),
 B=[10][1]^(e-2)[0,7,1,1][6,6,1,1]^(r-1)[7,0][1]^(e-2)[10],
 A=[1][2]^(e-2)[1,7,8,2][7,12,7,2]^(r-1)[8,7,1][2]^(e-2)[1],
 Q=[2][4]^(e-2)[2,14,16][4,15]^(2r-2)[4,16,14,2][4]^(e-2)[2].
C,B have width 2f; A,Q width 2f+1. All entries are in [0,18], the odd centers of A,Q are respectively 2,4. Realize C as a true-width positive integer Y by choosing for every lower-half index i the digit max(0,C_i-9) and at the reflected position the complementary digit. In particular Y leads with 5 and ends in 0.

Define X=val(C), S=val(B), N=val(A), M=val(Q), T=step(M), U=step(T), V=step(U). Then the actual integer path is Y -> X -> S -> N -> M -> T -> U -> V with widths 2f,2f,2f+1,2f+1,2f+1,2f+1,2f+1,2f+2. All eight integers are nonpalindromic. In particular Q now has three actual preceding clocks (one growing) from a physical finite root, rather than the prior Q class's at-most-one-clock ancestry.

## Exact physical proof

For C,A,Q no raw coefficient is 9; all outgoing carries are exactly c_i=[p_i>=10], independent of incoming bits, with c_-1=c_w=0. They are symmetric and have zero final carry. The normalized digit is p_i-10c_i+c_(i-1). Its raw tape is therefore 2p_i-20c_i+c_(i-1)+c_(i+1). Substitution of the displayed run blocks, including their endpoints and reflected centers, gives raw(X)=B, raw(N)=Q, and raw(M)=(1+z)R where R=[4]^(e-1)[1,8][5]^(e-1) followed by its reverse. Thus T=11 val(R). For B only its endpoints produce carry; the true leading new digit of S is 1, units 0, second low digit 2 and previous high endpoint digit 0. Hence raw(S)_0=1, raw(S)_1=2, and at remaining interior indices i raw(S)_i=B_i+B_(i-1), with reflection at the new exterior. This is exactly A including its true center. All integer identities use the ordinary reverse-add, not a substituted alias.

Y and S have unequal ends. X,N,M are nonpalindromic since their respective symmetric non-overflow source tapes C,A,Q have nonzero interior carries: a palindromic normalization would force c_(i-1)=c_(i+1) for every i, incompatible with the zero boundary and zero first bit. Explicit normalized MSD-first decimal words for T,U,V, with digit repetition notation:
 T=4 8^(e-2) 604 1^(2e-3) 395 8^(e-2) 4;
 U=9 7^(e-2) 197 2^(2e-3) 802 7^(e-3) 68;
 V=184 5^(e-4) 4405 4^(2e-4) 5594 5^(e-3) 47.
T differs at the first position after its reflected 8 stocks (6 vs 5), U,V have unequal ends. The last two words follow by ordinary addition of T and its reflected digits, then U and its reflected digits; the runs propagate with uniform carry. The proof uses actual width (leading zeros in a reversal have no numeric effect).

## Rank calculation

For fold_j(p)_i=sum_{a congruent i mod j} p_a, val(p) is congruent to the value of its folded tape modulo D_j. Direct block indexing in A gives fold_f A=[4,9,14,9]^r: the outer 2 stocks contribute four units across the aligned two copies, and the middle [7,12,7,2] blocks give the stated four-period totals; the explicit end corrections preserve these totals at j=0,e-1,e,e+1,f-1. Since e=2 mod 4, folding once more adds opposite two-phase terms, giving fold_e A=18 identically. Consequently D_e divides N, N mod D_f=495*(D_f/9999) nonzero (10494=9999+495).

Folding the normalized M digits gives 9 identically except e-1 has 8 and e+1 has 10; this follows either by the run-block carry formula above or by adding the paired columns. Therefore M mod D_f=99*10^(e-1), and M mod D_e=10-10^(e-1) (mod D_e), nonzero for e>=6. The two halves of R are pointwise complements with sum9, so D_f divides T. Actual T digit fold is constant9 (also obtained directly from its decimal word). Its reversal at width 2f+1 sends j to -j, so D_f divides U too. Direct folding U gives [19,8,9,...,9]. Thus V mod D_f=10-10^(f-1) modulo D_f, nonzero; the same reduction at e is nonzero. This is a genuine factor-loss / doubled-rank creation / retained-rank / growth-and-loss sequence. It does not assert maximum source rank.

## Remaining ancestry obstruction and open renewal

The canonical earliest tape C cannot itself be an arrival of any positive integer. Its first five raw symbols are 5,0,10,10,0 for every r>=3. For a flat predecessor read outer pairs inwards, with state (a,b) the low incoming and high outgoing carries, initial (0,0). The candidate raw digit x and new carries (u,v) satisfy p=2x+a+v-10(u+b), with both normalized digits x+a-10u and x+v-10b in [0,9]. For p=5 the unique transition is x=2,(u,v)=(0,1). For p=0 it is x=10,(1,0). For p=10 from (1,0) it is x=4,(0,1); the alternative x=9 gives high digit10. For p=10 from (0,1) it is x=15,(1,0); the alternative x=10 gives low digit10. Finally p=0 from (1,0) has no transition: parity forces v=1 and x is -1 or4, the latter giving low digit -5. Thus flat ancestry is excluded. For a growing predecessor, first units4 requires x=4 or14; final carry1 requires x=14, whose high output is4 or5, incompatible with the next raw symbol0. Both widths are excluded before the center. This is a root obstruction to the canonical C only, not to every alternative predecessor of Q. The outstanding task is to construct a return to an entrance with these altered exterior constraints, or another compatible family, from V; a single physical growth in ancestry is not enough.

Example r=3:
509900399290040110001100 -> 511000410330133103011005 -> 1011110711661166117011120 -> 1222217828272827287122221 -> 2444435655555555574244442 -> 4888860411111111139588884 -> 9777719722222222280277768 -> 18455440544444444559455547.

Executed ancestral-rank-renewal.py on 200 odd r=3..401, all exact widths, digit pairs, integer steps, nonpalindromes, and residues passed. The parametric proof is paper-level, not inferred from finite tests. Lean/lake absent in runtime; no kernel claim. Original definitions untouched. No all-time closure or decimal Lychrel existence claimed.
