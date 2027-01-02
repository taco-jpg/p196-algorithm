# Separated-cap variable-rank creation with noncoalescent payload
2027-01-01. Paper proof and executed Python 3 regression; not Lean kernel-validated. Original Lychrel196.step = n + reverse10 n, orbit and IsLychrel unchanged. The previous alternating-stock-rebirth B family has not been joined to this new family.

## Construction
Let m>=2, a=m+1, d=2a, k>=1 with m | (d+k), h=2d+k, e=2(d+k). Let s=e-d+z*e, z>=0, w=2h+s, p=h+s. Thus e>h, p mod e = h-d, w-1 mod e=d-1. Work in LSD order. Choose X=(8,x_1,...,x_m), each x_i independently in {2,4,6,8}. Form P=X ++ (18-reverse(X)), R=16^a ++ 2^a, b=P ++ 18^k ++ R and q=b ++ 0^s ++ reverse(b). Here exponent on a digit means repetition. Each q is even and symmetric. The true center is zero; both inner cap endpoints are 2.

Let N0=sum (q_i/2)*10^i (an arithmetic reference only, not a physical state). Set
    N=N0+1-10^m-10^(w-1)+10^(w-1-m).
The four changed positions are distinct, and the modified digits are in 0..9: q_0=8, q_m in {2,4,6,8}. The LSD changes from 4 to5, leading digit from4 to3. Thus N is positive, width w, nonpalindromic, with raw sums exactly q and maximal centered zero stock s. No alias substitution occurs after N.

## Exact rank creation, no contact
Modulo e, the two occupied cap intervals are [0,h-1] and its translate by h-d, with wrap. Each singly covered residue sees a central 18, and each doubly covered residue sees a pair from either P or R whose sum is 18 by antireflection. Thus every folded raw sum Q_j=18. The base N0 has folded digits 9, hence is divisible by 10^e-1. The perturbation is divisible by 10^m-1, and m|e. Therefore N is divisible by 10^m-1. Its actual reversal is too, because reversal just negates the perturbation of the palindrome N0. On the other hand modulo 10^e-1 the perturbation is (1-10^m)(1+10^(m+1)), nonzero with absolute value less than 10^e-1 (since 2m+1=d-1<e). So N is NOT divisible by 10^e-1.

T=step(N)=sum q_i*10^i. Its ordinary outgoing carry is 1 iff q_i>=10: all q_i are even, so no ambiguous 9 occurs. Every residue has exactly one outgoing carry, by the same singleton/complement construction. The final carry is zero since q_(w-1)=8. Folding the ordinary decimal digit equations yields t_j=18+1-10=9 for all j. Thus T and its actual reversal are multiples of 10^e-1. Both N and T have digit sum 9e. A positive multiple of 10^r-1 has digit sum at least 9r by positive cyclic carries. Hence e is the maximum possible rank of T and is strictly larger than the maximum rank of N (no claim that N's maximum is exactly m).

More explicitly D=sum b_i*10^i, S=sum b_i*10^(h-1-i). Both have true width h, no overflow, and T=S*10^p+D. Outer endpoint digits of T are8, inner cap digits are2, hence T's stock remains s. At index a-1 (LSD orientation), q= X_(a-1)<=8, with lower neighbor <=8 and upper neighbor >=10. The two mirrored normalized digits differ by 1, proving T nonpalindromic.

U=step(T) retains the new rank because T and reversal both divide by the modulus. The upper cap sum S+rev_h(D) grows to h+1 digits (leading pair8+8); the lower cap D+rev_h(S) stays below 10^h (top pair2+2 plus carry at most1). The upper cap units are4; lower cap fits the new padded cap. Thus U has width w+1, stock s-1 and outer digits1,6, proving nonpalindromicity. Exact F,G macro with rank creation then retention, stock s -> s -> s-1. All clocks actual.

## Noncoalescence and variable slopes
There are 4^m choices of X. Distinct raw tapes q give distinct T by exact symmetric inverse carry reconstruction for a fixed source width (README section 2); T's raw tape at lower cap positions 0..a-2 equals 2X_i, and at a-1 equals 2X_(a-1)+1. Therefore different X also give different U by the same inverse uniqueness. The payload survives both clocks. k can be increased without bound subject to m|(d+k); in particular this permits unbounded target/source rank ratios e/m, not just a bounded rank offset. Example m=2,k=2,X=(8,4,6),z=0:
    N=32467599888111000000000011188899576225
    T=84735199776222000000000022377799152648
    U=169360399553544000000000044645598306396
    e=16, s=10.
No Lychrel witness claimed.

## Global two-cap high-rank carry restriction
For any positive actual two-cap N=A*10^(h+s)+B with true A width h, 0<=B<10^h, s>=1, consider any rank r>h. Every folded column of N has at most two potentially occupied digits. If N divisible by 10^r-1, its exact cyclic carries lie in {1,2}: each rotated folded word is positive and at most 2(10^r-1). If c_j=2, then t_j=20-c_(j-1)<=18 forces c_(j-1)=2. This propagates around the ring, contradicting the existence of a column with at most one potential digit (total occupied positions <=2h<2r). Hence c_j=1 everywhere, t_j=9, digitSum(N)=9r, and reversal is divisible too. In particular high ranks r>h CANNOT be factor-losing at any positive-stock two-cap source, regardless of stock length or cap contents. This is stronger than a mass-only bound; no restriction on s modulo r.

For any fixed same-width raw tape q supported on those two caps, a rank r>h alias exists iff every folded raw column Q_j=18 and a true leading nonzero split exists. Necessity follows from the previous result. Sufficiency: distinct reflected residue pairs have lo+hi=18 and 9 in [lo,hi], so assign digits to attain t_j=9. A fixed reflected residue has total raw 18, so its digit sum is 9 automatically (actual center zero); outer split must enforce leading nonzero. If q_0>0, choose leading nonzero: if q_0>=10 automatic; if q_0<=9 and the other raw contribution is 18-q_0, the split with the leading digit >=1 and opposite contribution <=8 is feasible (if q_0=9 the same argument applies). For a fixed residue choose the split directly. In particular no factor-losing alias with r>h is possible. This restriction applies to each width separately; no cross-width identification is assumed.

## Remaining induction obligation
This provides noncoalescent actual rank birth entirely inside a positive zero-stock phase; it is distinct from the coalescent alternating-stock rebirth, and not merely a fixed-offset scan. It does NOT establish a return U -> another N. The earlier zero-stock transport consumes stock eventually, so a closed family must either regenerate stock after contact or switch to a nonzero central regime. The newly created high rank can only be lost once the cap width reaches rank or the separated description breaks (assuming it remains a divisor until that clock). Also no proof that the preceding canonical B_s orbit reaches this family. Next target: propagate the antireflected cap words through contact or obtain a nested multi-clock map between such independently variable P/R payloads.

## Evidence / blockers
Executed Python 3: 525 parameter combinations, target ranks up to 352, plus exhaustive payload enumeration for m=2..5 (1360 distinct T and U). All integer assertions passed. Both requested original checkpoint commits read and original step definition read. Issue 506 is open and its current frontier does not claim existence. Lean/lake absent locally; no kernel proof. Serotine registration returned AGENT_LIMIT, so no Serotine publication. This is a paper-level derivation plus exact integer corroboration, not an existence result.
