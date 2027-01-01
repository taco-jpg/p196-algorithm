# Carry-sensitive higher-mass bridge 9e -> 12e -> 16e (G,F)
2027-01-01. Exact analytic checkpoint; no all-time witness and no Lean kernel replay. Original decimal reverse-and-add, no alternate definition. This is distinct from the fixed-d 16G rays and from the minimal-mass 3d->4d tables.

## Constructive theorem
For every odd integer e>=3, there are actual positive integers A_e,B_e,D_e, with B_e=A_e+rev(A_e), D_e=B_e+rev(B_e). True widths are 36e-1,36e,36e. Their digit masses are respectively 81e,144e,144e. They are divisible by 10^(9e)-1,10^(12e)-1,10^(16e)-1 respectively. In particular B_e is a genuine HIGHER-mass bridge: its mass is 36e above the minimum 108e of its modulus. All three integers are nonpalindromic. The first clock is G and the second F, forced by their actual carries.

LSD-first notation: 36 blocks j=0..35 of e slots r=0..e-1. A omits slot (35,e-1). Other rows are full. Strings below run in increasing j, NOT ordinary integer display order. Ordinary r<e-1 alternate U,V by parity; special r=e-1 uses Z.
    row      U                                   V                                   Z
    A        407002206302023040100430603190544150  060304103430600640502033050007062206  62233052830403301103003040004360606
    B        019262906352353245146436637491947111  111749194736634641542353253609262910  238393928344333312133334438293938221
    C        010000000000000000000000000000000001  100000000000000000000000000000000010  010000000000000000000000000000000001
C is the actual incoming carry vector at each slot (includes the terminal carry at the absent A slot). At ordinary r reflection maps (j,r)->(35-j,e-2-r), so opposite parity. The componentwise identities A_U+rev(A_V)+C_U-10C_V=B_U and A_V+rev(A_U)+C_V-10C_U=B_V are literal; here rev reverses just the displayed column. For special j=0..34, A_Z[j]+A_Z[34-j]+C_Z[j]-10C_U[j+1]=B_Z[j]; initial C_U[0]=0; final C_Z[35]=1=B_Z[35]. These give genuine G, including the true center. All carry bits binary, all digits 0..9. C has exactly two ones per column, hence 2e actual carries. A leading digit 6 (at j35,r=e-2), trailing 4; B leading 1, trailing 0. Therefore both safe.

D uses four row types: r=0, r=1, 2<=r<=e-2, r=e-1:
    D0 131102309296886576359769070311341053
    D1 121012100188987886688789981101210121
    D2 121012101188987886688789881101210121
    D3 340143123170967953675687682903201231
Second actual incoming carry vectors E0,E1,E2:
    E0 000111111110100000000000000101111110
    E1 001111110100000000000000101111111100
    E2 001111111100000000000000001111111100
E2 is used at all r>=2 including special. At full B width 36e reflection is (j,r)->(35-j,e-1-r). Thus the five literal componentwise identities are
    B_U + rev(B_Z) + E0 - 10E1 = D0
    B_V + rev(B_V) + E1 - 10E2 = D1
    B_U + rev(B_U) + E2 - 10E2 = D2
    B_V + rev(B_V) + E2 - 10E2 = D2
    B_Z + rev(B_U) + E2 - 10(E0[1:] concatenated 0) = D3.
E0[0]=0, terminal 0, D3[35]=1 so true F. The D second-outer block witness at (j=1,r=e-1) has digit 4; its actual mirror (j=34,r=0) has digit 5. Thus D is nonpalindromic for every odd e>=3, including e=3 where the ordinary middle interval is empty.

Divisibility: group a digit at j*e+r by j mod K for modulus 10^(K e)-1. For each of the three A columns all nine residue sums are 9. For the B_U and B_Z columns the twelve residue sums are
    9,9,19,8,19,8,19,8,19,8,9,9
and B_V is
    9,9,8,19,8,19,8,19,8,19,9,9.
The compensation is along ACTUAL slots, not j-blocks: in ordinary columns, a residue with 19 is followed at the next r by 8 at the same j; at the special boundary the next slot is in j+1 at r=0. Thus the 19/8 deviations are exactly +10 at position i and -1 at i+1, with cyclic seam included. Direct check: high residues j=2,4,6,8 for even r, j=3,5,7,9 for odd r; the seam maps high even j at r=e-1 into low odd j+1 at r=0. Hence every deviation sums to zero mod 10^(12e)-1. The B column mass is 144, so S(B)=144e. Every D column has all sixteen residue sums 9, so S(D)=144e and divisibility holds. A mass 81e. All positive and true leading digits as above. This proves a nonminimal intermediate, not merely a necessary residue condition.

Independent literal arithmetic controls at e=3,5,7,9,101 verified both ordinary additions, all three widths/masses/divisibilities, and actual nonpalindrome status. Controls are not premises; the finite identities cover arbitrary odd e.

## General cyclic-fold transfer theorem and two-clock ratio restriction
For a source with true width p, write its raw reflected sum q_i=a_i+a_(p-1-i), 0<=i<p. For a candidate modulus M_k=10^k-1 define Q_i=sum_{j congruent i mod k} q_j. Then M_k divides the actual next integer iff M_k divides sum_i Q_i 10^i; no chosen carry or calendar. Q has reflection symmetry Q_i=Q_(p-1-i mod k).

Cyclic carry lemma: for a nonnegative, nonzero vector Q with each Q_i<=72 (e.g. p<=4k), divisibility is equivalent to the existence of a cyclic vector t_i in 1..8 with Q_i=10t_(i+1)-t_i. For necessity take t_i as the positive integer quotient of the cyclic rotation of Q starting at i by M_k. The rotation recurrence gives the stated formula; bound follows from Q<=72. Sufficiency telescopes modulo M_k. Since Q is symmetric, put u_i=t_(p-i mod k); then Q_i=10u_i-u_(i+1). Hence M_k | 99 sum_i u_i 10^i. If k odd, gcd(M_k,99)=9, and the decimal encoding of u must be a constant repdigit; if k even, gcd=99 and the encoding is a repeated two-digit block (multiply 01...01 by an integer in 1..98). Consequently t is constant for odd k and 2-periodic for even k; conversely such a t with the displayed Q identities suffices for the divisor. This is an exact raw-fold classification, not merely an implication. The analogous folded-digit vector of the output is represented by t_i minus the aggregate true incoming carry C_i at i mod k (including the terminal carry if G). Thus excess mass can be expressed by nonconstant cyclic folded carry, rather than assuming minimality.

Suppose a minimal-mass source S(A)=27d makes an actual jump to a multiple B of M_(4d), with true p<=16d. Classification forces alternating Q=19,8 because sum Q=54d; source reflection forces p odd. Both fixed residues of reflection mod4d have the same parity (distance 2d). One does not contain the true center, and its folded raw sum is even by reflection pairing. So high Q=19 is on parity opposite the center. All actual raw q at low-parity positions are <=8, so carry out there is zero, even with incoming carry. All high positions have incoming zero and carry out iff q>=10. High carries pair under actual reflection, center low. Therefore total carry C is even, and S(B)=54d-9C, C<=2d by positive divisibility and minimum mass (cyclic carry lemma for folded digits, bound <=36). For a safe B, C>0, since no carries give a palindrome.

Now suppose B makes a second immediate jump to a multiple D of M_k with k>4d and D nonpalindromic. Since p_B<=16d+1<=4k, classify raw Q of this next step as above. If k odd, Q constant 9t, then 2 S(B)=9kt; t must be even, t=2 by mass bound, contradicting even S(B). Thus k even.

If first clock F, p_B odd and reflection preserves parity. Aggregate digit masses on high and low source parities are 38d-10C and 16d+C respectively. The next raw-fold parity sums have ratio R=(76d-20C)/(32d+2C), in [1,19/8), strict >1 for higher mass C<2d. With two-periodic positive t=(a,b), a+b=4S(B)/(9k)<6, so only sums 2,3,4,5. Ratios up to order are 1,19/8,29/7,39/6,28/17. For R>1 only 28/17 is possible, forcing C=d and k=4d, contradiction. For C=2d, R=1 and constant t=1 or2. t=2 gives k=4d, t=1 gives k=8d and raw sums all <=9, so next output palindrome. No safe second increase can follow first F in this regime.

If first G, p_B even and next raw Q must be constant (even modulus reflection swaps parity). t=1 produces a palindrome, t>=3 violates S(B)<=54d and k>4d. Therefore Q=18, k=6d-C, 4d<k<6d. In this case initial high parity must be even (true terminal carry). Write p=2N-1, b_h=q_(2h+1) for 0<=h<N-1, b_(N-1)=b_(-1)=0; a_h=q_(2h)-9*[q_(2h)>=10] for 0<=h<N. Actual B raw reflected sums at even and odd positions 2h and 2h+1 are respectively a_h+b_(h-1) and a_h+b_h. This follows from q symmetry and the paired high carries, including the new leading carry. Put k=2l and fold these equations by h mod l. Both sides must equal 18 in every residue. Subtract to conclude that b folded mod l is constant. Since sum b=16d, that constant is 16d/l=32d/k, strictly between 16/3 and 8. Hence it is 6 or7:
    k=16d/3 or 32d/7.
Conversely, for a real source in this first-G class, the exact sufficient transfer conditions are: folded b is the corresponding constant 6 or7, folded a is constant 12 or11; then the two parity raw sums are both 18 and the next integer is divisible by M_k. Need separately ensure next nonpalindromic (the displayed family does). This condition explicitly depends on actual high carry decisions through a, not on arbitrary modular constraints. The first admissible ratio is attained above with d=3e and C=2e.

## Closure status
No all-time closure, no finite bounded root pool. The new G,F bridge increases exponent twice, but its landing minimal class 16e is not shown to return to an A_{e'} family. A fixed two-clock iteration cannot repeatedly multiply exponents by 4/3 while actual width increases by at most 2; a genuine return/recharge must consume time or change regime. The ratio theorem is bounded-fold, not a global exclusion of longer bridges. Direct symbolic constrained digit synthesis found the table; no d/clock-horizon search. Lean executable unavailable here: no kernel claim and no changes to Lean definitions. Next useful direction: use the exact a,b cyclic-fold conditions to build longer variable-width recharge with bounded root or find a provable impossibility for this specific higher-mass family. No success claim for Lychrel existence.

## Exact landing recharge and its next-transfer obstruction
Any minimal-mass positive source with divisor M_m for EVEN m admits no immediately larger safe repunit exponent k>m in the bounded-fold regime p<=4k. Indeed its folded digit sums at m are all 9 (positive cyclic carries have sum m), so its raw reflected sums fold to all 18 at m. At k, the cyclic theorem forces t periodic with average 2m/k in (0,2). For odd k, t constant 1 would force k=2m, contradiction. For even k, possible sums a+b are 2 or3: 2 gives k=2m with raw fold all9 and hence actual palindrome; 3 gives k=4m/3, q-fold alternating 19,8. But gcd(m,k)=m/3 is even; folding the two descriptions to gcd gives all54 from m versus 76 or32 from k, contradiction. This applies to D_e, so a same-exponent or unprotected recharge is essential.

A genuine same-exponent recharge occurs immediately in the displayed bridge, for every odd e>=5. Set X=D+rev(D). Its five digit columns at r=0,1,2..e-3,e-2,e-1 are
    X0 263204608473573153619539152642682096
    X1 242024202277975773277579772202420242
    X2 242024202277975773377579772202420242
    X3 242024202278975773377579772102420242
    X4 690286236151935917351376384806402362
Incoming carry vectors F0,F1,F2 at r=0,1,>=2 respectively:
    F0 000000000001011111011111111010000000
    F1 000000001011111111011111010000000000
    F2 000000000011111111111111110000000000
Five literal identities are
    D0+rev(D3)+F0-10F1=X0
    D1+rev(D2)+F1-10F2=X1
    D2+rev(D2)+F2-10F2=X2
    D2+rev(D1)+F2-10F2=X3
    D3+rev(D0)+F2-10(F0[1:] concatenated 0)=X4.
Initial and terminal carries 0; leading 2 so F. At (j=7,r=e-1) digit3 mirrors (j=28,r=0) digit4: actual nonpalindromic. F0,F1,F2 have respectively 15,15,16 ones, so total carry 16e-2 and S(X)=144e+18. D's residue sums all9 ensure its actual reversal is also divisible by M_(16e), so X remains divisible by that modulus, now nonminimal.

This gives exact safe GFF with modulus schedule 9e -> 12e -> 16e -> 16e, widths 36e-1 -> 36e -> 36e -> 36e, and mass 81e -> 144e -> 144e -> 144e+18. The final state has exactly the right mass for a possible slow additive increase 16e -> 16e+2. It does not attain it: true width even forces the next symmetric folded raw sums constant 9t for every k>16e. t=1 gives a palindrome, t>=3 is impossible by mass bound, so t=2 is the sole safe candidate k=16e+2. For e>=7 the folded raw sum at residue i=e-5 equals 22, not18: the six digits are X2[0],X2[35],X2[16],X2[19],X4[32],X0[3]. For e=5 residue4 likewise gives22 (X4[0],X0[35],X1[17],X3[18],X3[33],X1[2]). Thus the particular landing/recharge has no next immediate larger divisor with safe output. This is a symbolic obstruction, not a horizon scan. It does NOT rule out varying the earlier columns/carry patterns to get an exact slow +2 transfer, nor a longer or unprotected recharge.

Suggested next target: synthesize a replacement for the D/X columns with S(X)=9(16e+2), true nonpal witnesses, and exact folded raw sum18 at modulus 16e+2. The two-shift nonaligned residue seams now have a finite symbolic boundary description. A finite-root recurring macro still needs actual width/time growth and is not established.

## Exact missing-carry criterion for slow recharge (next synthesis lane)
Let m even, p<=4m, D positive of width p divisible by M_m with digit mass 9m, X=D+rev(D). The raw reflected folded sum at m is exactly18, so X's true folded digit sums are 18+C_i-10C_(i+1), where C is the nonnegative aggregate of actual incoming carries (including terminal). Its cyclic carry vector is exactly 2-C_i by telescoping and uniqueness of the cyclic recurrence. Positivity of X forces 2-C_i>=1, hence every C_i is 0 or1. Thus S(X)=9(m+h) is equivalent to EXACTLY h residue classes lacking an actual carry. With H_i=1-C_i, X's folded digit vector is 9-H_i+10H_(i+1). This is an exact sparse recharge parameterization, not only a mass constraint. In particular h=2 has precisely two missing carry residues; no other folded carry multiplicity is allowed. If true width of X is even and m+2>m, the sufficient next modulus condition is that X's raw reflected sum folds to all18 at m+2 (with separately verified nonpal witness). This isolates the nonaligned +2 transfer as a sparse-hole and true carry placement problem.

One fixed symbolic template synthesis was attempted after the explicit X obstruction: odd representative e=15, 36 blocks, first/last five slots distinct and period-two middle, exact three prior additions GFF, source mod9e minimal, raw mod12e alternating19/8, landing mod16e minimal, exact raw fold18 at 16e+2, fourth F carry witness. MILP had 3458 bounded integer variables, 3216 constraints and reached the 20s solver limit with no feasible solution returned; this is UNKNOWN, not infeasibility and not evidence against the unrestricted +2 bridge. No d/clock-horizon scan performed.
