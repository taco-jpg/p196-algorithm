# Reciprocal cyclotomic roles, actual 12-clock cap reembedding, and signed collar debt

2027-01-01. Parameter-uniform paper derivation, independently executed exact-integer regression. No all-time Lychrel certificate. Lean source is a candidate only, not a kernel receipt: local Lean/lake unavailable. Distinct from #964 literal one-clock adjacent-rank divisibility and #965 variable-j scalar overlap. The #964/#965 issue endpoints returned 404; inspected the current repository's coupled-signed-factor-transfer, alias-genealogy-rank-budget and modular-coalescent-rank-amplification checkpoints and original LychrelDigitSums.lean.

## 1. Two independent actual affine cyclotomic representatives
Write T(n)=n+rev(n), C_p=10^(2p)-10^p+1, G_p=10^(3p)+1=(10^p+1)C_p. Let p<r be positive even exponents with the same 2-adic valuation, r/p not an integer. Choose a common odd multiple s of p and r sufficiently large, L=3s-1, X=10^L. Then 10X=-1 modulo both C_p,C_r. Choose A0=1 or 12, k0=0 or 2 respectively, a=(L+k0-1-3p-3r)/2 integral and >=12; put U=10^a. Define
    n_p=A0(X-1)-U G_p,
    n_r=A0(X-1)-U G_r.
Both have true width L+k0. Their deficit digits are two unit decreases from the common base digit word, in the interior all-nine region. The true reflection i -> L+k0-1-i interchanges the p row with its complement r row. Both reflected sums are identical, because the symmetrized deficit of either is U G_p G_r. Both sources are nonpalindromic (A0=1: asymmetric deficits; A0=12: head 1 versus units 8). Exact first physical successor:
    T(n_p)=T(n_r)=A1(X-1)-U G_p G_r,
    A1=2 (A0=1) or 101 (A0=12).
For A0=12, the cap reverse of A0-1=11 is 11 and 10^2-11=89, giving A1=101.

The two representatives really have distinct cyclotomic roles: C_p | 10 n_p+11 A0 but C_r does not, with reciprocal claim for n_r. To see nondivisibility, the order of 10 modulo C_j is exactly 6j: 10^(3j)=-1, and a smaller proper divisor of 6j is either 3j (impossible), 2j (residue 10^j-1 not 1), or <=2j-1 (positive 10^d-1<C_j). Thus C_j | G_i iff i/j is an odd integer. Factors 10 and 11 are units modulo C_j. In particular at A0=1 these are exact original affine Phi6 charts: 10n+11 divisible C_j is equivalent to n=(A+1)C_j-1+(10^(2j)-10^j)/10 for some integer A. No alias is asserted to be an actual next value.

## 2. Exact variable-anchor transport, general scalar and partial signed row transfer
For positive A>=2, b=A-1, k=len(b), positive c0, c=len(c0), h=3p+3r, let
    D=c0*10^a G_p G_r, N=A(X-1)-D,
    a'=L+k-a-h-c.
Assume min(a,a')>=k; max(a,a')+c-1+h<L; and c+|a-a'|<=min(3p,3(r-p)).
These inequalities ensure the four actual deficit packets and their reflected unions are disjoint from each other and the outer cap. The true word of N is b | complement_L(b+D). Therefore
    barA=10^k-rev(b),
    Dr=rev(c0)*10^a' G_p G_r,
    rev(N)=barA(X-1)-Dr,
    T(N)=(A+barA)(X-1)-(D+Dr).
The new anchor is min(a,a'), the new scalar is c0*10^(a-min)+rev(c0)*10^(a'-min). Actual coefficient carries are allowed; the next separated-chart step requires its own inequalities. Reflection uses L+k-1, not a padded or guessed width. The cap b advances by b'=b+10^k-rev(b), hence b'=1 mod9 always. A palindromic N would require b+rev(b)=10^k-1 (by comparing the outer k digits with the low complement), implying b=0 mod9. Thus all such chart states with b=1 mod9 are safe, independent of the inner packet coefficient. This is a safety theorem on the stated chart, not closure of the chart.

For signed redistribution let v_j be digit j of c0*10^a, j*=L+k-1-j-h. Transfer an integer delta at the two high-r-row positions j+3r,j+3r+3p to their reflected low-row positions j*,j*+3p. Feasible iff
    -min(v_j*,9-v_j) <= delta <= min(v_j,9-v_j*).
The alias is N'=N-delta G_p(10^j* - 10^(j+3r)). Its true width and every reflected digit sum are unchanged. No normalization ambiguity: this is literal digit transfer on four disjoint positions. Thus T(N')=T(N). C_p divides 10N'+11A; C_r is lost exactly when it fails to divide the displayed stock correction. The roles reverse by interchanging p,r. Arbitrary eligible digits can be combined, not just entire packets. For A0=1, the first three actual common states have (A,c0)=(2,1),(11,11),(110,121), a'=a+1, same a. At each, the alias with deficit 11*c0*10^a G_p, or G_r, is feasible (literal digit transfer of the whole upper row). Each retains its own role and loses the other. These are multi-clock role exchanges with exact debt 11A, not literal substitutions of orbit values.

## 3. General exact cap reembedding criterion, including signed feedback
For a canonical symmetric-cap chart b | complement_L(b+D) with D disjoint from the first k low digits and b of width k, define Delta_i=b_(k-1-i)-b_i (LSD-first). At same true width, reblock L -> L+d, k -> k-d (0<d<k) and keep a symmetric complementary cap. Necessary and sufficient for the outer pairs of the new cap is
    Delta_i=Delta_(i+d) for 0<=i<k-d.
Indeed the original differences are antisymmetric about k-1; the new cap requires antisymmetry about k-d-1, equivalent to the displayed periodicity. Conversely, choose pairs of new cap digits with these prescribed differences in [-9,9]; a positive leading digit can always be chosen since Delta_0>=-8. Choose the true middle digit arbitrarily when applicable. Keep or redistribute all other original pairs; the freed collar lies wholly inside the new lower field and its complement gives an exact deficit. Thus this is an actual same-next representative, not a change to the physical orbit. For d=1, periodicity and antisymmetry force Delta=0, i.e. the old cap must be a palindrome.

Even allowing a signed interior deficit D and overlaps with the cap, when 0<=b+D<X the exact original map is
    T(N)=(A+barA)(X-1)-[D+10^k(rev_L(b+D)-rev_L(b))],
with padded reversal only of the explicitly specified lower field. The bracket is the true signed carry debt; it cannot be replaced by an independent chosen carry. For an arbitrary signed normalization tape u of b+D the difference of padded reversals contains the usual -99 reversed signed carry correction, as in the prior coupled-signed-factor checkpoint. This formula retains the interaction with the low cap that the separated chart omits.

## 4. Actual 12-clock reblock with reciprocal roles after the next physical clock
Take the A0=12 branch of section 1. Parameter-uniform 12-clock transport using section 2 gives the following (A,c0) at t=1..12:
    (101,1), (1100,11), (1199,121), (2288,242),
    (4466,484), (8822,968), (17534,1837), (83963,9218),
    (157025,17347), (736274,91718), (1363637,173437),
    (5000006,907808).
The anchor a is unchanged. All steps have the separated conditions: union widths <=6, outer pad >=12, and gaps >=6. B=A-1 is 5000005 at t12, a true seven-digit palindrome. Every state t=0..12 is nonpalindromic by the source argument and mod9 cap theorem. The actual state N12=5000006(X-1)-D with D=907808*10^a G_p G_r admits the same-width alias
    X'=10^5 X, V=12(X'-1)-D-(10^7-100).
Proof: outer seven pair sums are all 9; choose new high/low two-digit caps 11/88 and move the five freed collar deficits entirely to low positions 2..6 (high partner digits 9). Other digits unchanged. True width L+7, actual T(V)=T(N12). This is a base-rank growth of five, and cap shrinks from seven to two, but it produces a new physical collar debt.

The reflection of that collar is X'-X, so the *actual* next state is
    W=101(X'-1)-D-Dr-(10^7-100)-(X'-X)
     =100 X'+X-10^7-1-1716517*10^a G_p G_r.
Here Dr=808709*10^a G_p G_r, with true reflection about L+6. V and W are nonpalindromic by their endpoint digits (1/8, 1/9 respectively). Since 10X=-1 modulo both C_p,C_r, the corrected affine debts are
    C_p,C_r | 10 V+101199120,
    C_p,C_r | 10 W+110000011.
Thus neither reciprocal factor role is destroyed by the actual collar feedback, even though the scalar cap chart has lost its separated geometry.

If min(3p,3(r-p))>=7, the four interior copies of 1716517 are disjoint. W has true width L+8 and the central digit of each packet is 6 at offset 3; reflection about L+7 maps these centers into each other. Transferring one deficit unit from the upper-r row to its two reflected partners gives
    W_p=W-G_p*10^(a+3)*(1-10^(3r)),
    W_r=W-G_r*10^(a+3)*(1-10^(3p)).
Both have the same reflected sums as W, the same actual next value, the same nonpalindromic endpoints, and their corrected affine debts 10W_p+110000011 and 10W_r+110000011 retain precisely their indicated cyclotomic role among p,r. Indeed modulo C_r the nontrivial correction of W_p is a unit times 2G_p, not zero; reciprocal for W_r. This gives an exact physical multi-clock reciprocal role network across a rank-growing cap reembedding and its subsequent signed carry feedback. The cyclotomic exponents p,r themselves remain fixed through this macro; the base exponent L grows by five.

## 5. Remaining all-time obligation (not claimed)
The collar term X'-X reaches the new high boundary; hence the new deficit is not separated from the cap and simply repeating the 12-clock scalar macro is invalid. The exact signed debt formula in section 3 is needed, not an invented stock reset. No proof that the new signed collar regenerates indefinitely, no varying-p/r all-time rank gain, and no finite Lychrel seed certified. The 12-clock reembedding is not an inductive closure.

Executed Python regression: 132 cross-rank births; 858 separated physical transitions; 2970 digit-row transfers; 66 exact 12-clock reblocks and signed collar returns; 132 post-reblock reciprocal role transfers. All use literal original decimal reversal, including true widths and nonpalindromic endpoints. Finite checks corroborate the paper identities and are not an all-time proof. No external paid usage, scheduled task, or workflow execution.
