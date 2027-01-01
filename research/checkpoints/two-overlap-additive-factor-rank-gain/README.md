# Genuine additive factor-rank gain at two-overlap coefficient contact

This is an independently checkable finite gain, NOT an infinite recurrence. Let t≥2, m positive even ≥2, k=mt, T=10^t, d∈{2,...,7}. Put M=10^k−1, M'=10^(k+t)−1, R=Σ_{i=0}^m T^i=M'/(T−1), B=R+T^(m/2). Let A=10d R+11B. In base T, each block of A is the two-digit decimal 10a_i+b_i with b_i=1 except center b_(m/2)=2, a_i=b_i+d; all digits valid nonzero. The b block sequence is palindrome. The decimal width of A is k+2, and reversal interchanges the two digits per block and reverses block order, so A−R_dec A=9d R. Initial N=M A has width 2k+2: leading digit d+1 and units9 (top two coefficient digits d+1,1 ensure subtracting A from 10^k A does not affect top digit). Since d≤7, N nonpalindrome.

The signed digit coefficient a_i=w_(i−k)−w_i of M A has negative entries at the nonzero low positions below k; the two overlapping positions k,k+1 cancel exactly (top and bottom base-T blocks both have b=1). For i=k+2,...,k+t−1 the first positive part is still zero. At k+t the first strictly positive appears (digit b_1≥1). All subsequent signed coefficients nonnegative. Thus the ordinary decimal normalization borrow bit tape b_(i+1)=1 for i=0..k+t−1, and 0 thereafter. Reversal of the true full 2k+2 digit number, via signed polynomial identity from clustered-pal-borrow-arbitrary-rank-multiplication, gives R_dec(N)=−M R_dec A +99 B_rev where B_rev=10^(k+1−t)(10^(k+t)−1)/9. Therefore actual original next is
N'=M' U,
U=11·10^(k+1−t)+9d Σ_{i=0}^{m−1} T^i.
U has highest base-T coefficient110+9d (3 decimal digits; for t=2 it overlaps into the next block, but below still matches stated arithmetic), more directly U=(110+9d)T^(m−1)+9d Σ_{i=0}^{m−2}T^i. Because 128≤110+9d≤173, width k−t+3, leading1, second digit≥2. Thus N' width (k+t)+(k−t+3)=2k+3, leading1 and units d∈2..7: genuine G, nonpal. M'∤N because M'/gcd(M,M')=R, gcd=M_t=T−1, and A mod R=11 T^(m/2) nonzero (R>11, gcd(T,R)=1). M'|N' exactly. Arbitrary additive increment t is obtained from a source with precisely two overlapped coefficient positions.

## Minimal stride2 target sparse collapse
At t=2, h=9d has two digits summing9, reverse r=99−h. Let S=Σ_{i=0}^{m−1}100^i. U=h S+110·100^(m−1), width2m+1. Reversing its explicit top3 digits and repeated two-digit lower blocks gives R_dec U=10r S+11. Since U is shorter than factor rank K=k+2, the signed birth/death intervals do not overlap; full factor next coefficient is U−R_dec U+11·10^(width(U)−1). Substitution yields
U_next=(100d+210)100^(m−1)−d−1.
This is exact sparse two-cap form. For any finite clock prefix with caps not meeting, such form remains two-cap with interior all0 or all9 (ordinary reversal shifts the fixed caps). A desired next source of the above two-digit block grammar with b_i≥1,d≥1 cannot have arbitrarily long all0 or all9 interior. This is a scoped barrier to a simple fixed finite-clock recurrence through this stride2 sparse exit, not exclusion of variable-time overlap or other coefficient family.

Literal numerical checker includes seven independently varied (t,m,d), true signed borrow tape, actual N+rev, widths and nonpal. Also 18 minimal stride2 sparse identity checks. All pass. No proof of all-time existence.

Independent root verified exact packet SHA and complete literal replay. No all-time claim.
