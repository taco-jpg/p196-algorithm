# Run 5 — full-cap alternating-spill dual-rank birth, exact next carry obstruction

2027-01-01. Paper derivation only, no Lean acceptance. Checked current main README/check.py/run4.md, issue 506 recent replies, Serotine events through 22646, MathWorld/OEIS current public status. No accepted existence theorem found. No expanded finite search or repeated earlier four-block construction.

## 1. Exact full-cap spill return equation

Use m even, Q=10^m, and n=(Q-1)(aQ+D+1), with m-digit a, a not a power of ten, D<a, a units nonzero, and the physical subtraction D-a having outgoing borrow f_i=i mod 2 (LSD-first). In run4 this is the full-cap alternating-spill branch, giving exact original T(n)=(Q-1)J, where
 J=(Q+U)Q+Q/10+1-V,
 U=a-rev_m(D), V=rev_m(a)-D.
Define u_i=a_i-D_(m-1-i), so U=val(u), V=val(reverse u). Put M=10Q+1, L=M/11. Since m even gcd(M,Q-1)=11, the literal higher positive rank condition is L|J. Reducing 100J modulo L gives 100-10(U+10V); hence
 U+10V=10+jL
 for an integer j with |j|<=12 (use |U|,|V|<=Q-1). This is an exact target congruence for arbitrary physical alternating-spill inputs, not a freely chosen gauge.

For a fixed j the symmetric signed coefficient tape v of U+10V is unique if it exists: pad u_m=0, v_i=u_i+u_(m-i), |v_i|<=18. For difference of two symmetric tapes with value zero and |w_i|<=36, integral prefix carries c_0=c_(m+1)=0 satisfy w_i=10c_(i+1)-c_i, |c_i|<=4. Reflection gives 10(c_(i+1)-c_(m-i+1))=c_i-c_(m-i), RHS abs<=8, so both differences vanish. Together the two symmetries imply c_i=c_(i+2), c_0=c_1=0, hence all zero. This reduces the full-cap higher-positive exit to at most 25 exact symbolic tape species independent of m, not a growing numerical search grid. Each still requires physical u and a,D.

## 2. Constructive dual-rank family with exponentially many independent payloads

For every m divisible by 4, m>=4, take
 u_0=0, u_i=-5 for even 2<=i<=m-2;
 u_1=-2, u_(m-1)=3;
 for each odd j with 3<=j<m/2, independently choose u_j in {-2,-1,0,1,2,3}, and set u_(m-j)=1-u_j.
Thus v_0=v_m=0, v_i=1 for odd i and v_i=-10 for interior even i. The value is exactly 10 by telescoping adjacent even/odd contributions. Distinct choices change the signed payload modulo 9 coefficientwise and yield distinct U by largest-differing-digit dominance. There are 6^(m/4-1) choices.

Realize all u by a_i=1 for even i and 7 for odd i, D_i=a_(m-1-i)-u_(m-1-i). All D digits valid: even D_i in [4,9], odd D_i=6 except top D_(m-1)=1. Therefore D<a; D-a initiates borrow at every odd and clears at every even, exactly the physical full-cap alternating spill. Top a-1 still has width m. The actual source n has width 3m, leading digit7, units5 (D_0=4), so nonpalindromic.

Let K=(Q+U)/10, A=K-1, H=(Q-1)K. From U+10V=10, V=1-U/10. The exact retained quotient above factorizes:
 J=(Q+U)Q+(Q+U)/10=(10Q+1)K.
 Hence the actual next row is
 z=T(n)=(10Q+1)(Q-1)K.
This gains literal positive rank m+1 while retaining negative rank m, with old cap z/(Q-1)-1 >= Q^2 (cap >= Q, past the run4 full-cap bound). The new positive-factor quotient H has width 2m, overlap m-1, not a fixed quotient. In fact U starts with signed 3,-5 at the high end, lower tail absolute <= 9*(10^(m-2)-1)/9, so 0.24Q<U<0.26Q; A has leading digit1. Since u_1=-2,u_2=-5,u_0=0, A ends 47 (K ends48). Thus H=[A | Q-1-A] has width2m and units2. The actual z has width3m+1, leading1, units2, as also follows by the following exact carry description. Both n,z are safe.

## 3. Exact next clock and physical retention criterion

Write b_i for the m digits of A (LSD-first). The canonical H has low complement of b and high b. Multiplication by M=10^(m+1)+1 gives raw overlap coefficients at index m+1+j, 0<=j<=m-2, equal to 9+b_(j+1)-b_j. Let g_-1=0 and g_j=floor((9+b_(j+1)-b_j+g_(j-1))/10); these are uniquely determined actual binary carries. No carry before overlap; at index2m the coefficient is 9-b_(m-1)=8 and clears any carry, so no spill into the upper b block. Thus leading z digit1, units2, width3m+1. The reversed carry contribution in the run0 exact transfer identity is Q*C, C=sum g_j*10^(m-2-j). The next actual row is
 w=T(z)=M*(Q-1)*(K+Q-rev(A))-99Q*C.
Reason: T(H)=(Q-1)(K+Q-rev(A)) by the exact disjoint complement-block formula; recentered plus normalization subtracts 99Q*C with the true width already established.

Since gcd(99,M)=11 and C <= (10^(m-1)-1)/9 < M/11, M|w iff C=0. Equivalently the digits of A are nonincreasing from LSD to MSD (no upward step starts carry). Since gcd(99,Q-1)=99, old Q-1 divides w iff C=0 or C=(Q-1)/99; the second has first g_0=1. But b_0=7,b_1=4, so g_0=0, excluding that case in the constructed family. In particular both ranks are retained iff C=0.

For m=4 the family has A=1247, C=0, both factors retained in w. For every m>=8, any inner odd pair j,m-j (3<=j<=m-3) contains an index j with u_j>=1; u_j<=3. The normalization of U/10, equivalently A=Q/10+U/10-1, has incoming borrow -1 from u_(j-1)=-5. Then b_(j-1)=u_j-1<=2 clears the borrow, and b_j=5 from u_(j+1)=-5. This is an upward step, forcing g_(j-1)=1. Hence w loses BOTH factors for every payload in the family at m>=8. This is a structural exit, not a finite counterexample search.

All w are nonpalindromic: head sum of z is 1+2=3, so T(z) has no growth. At indices m and 2m (reflected about true center 3m/2), z_m=b_0=7 and z_(2m)=8+g_(m-2)>=8; an actual addition carry occurs. For any F addition with nonzero carry, raw coefficients symmetric and true terminal carry zero give rev(w)=w-99Ew with positive reversed carry Ew, so w not palindrome. Thus the full family gives three safe actual rows, and at m4 retains both factors another step. Not an all-time recurrence.

## 4. More general zero-species long-width retention obstruction

For the j=0 tape from section1, the explicit symmetric v above is the UNIQUE tape with value10 and |v_i|<=18. In particular m must be divisible4: if m/2 odd then the central v_(m/2)=1 cannot equal twice an integer. Consider ANY physical full-cap alternating spill realizing j=0, additionally suppose A=(Q+U)/10-1 has m digits with top1 and units <=8. If the new positive rank is retained for another clock, section3 forces b_i nonincreasing LSD to MSD (its normalization and bound use top1 but not our chosen u). We prove m<=12.

All interior even u_i are negative since their mirrored sum is -10 and each coefficient >=-9. Normalize the signed u into ordinary digits d_i of positive U=10(A+1)-Q, with signed outgoing carries c_i in {-1,0}, c_-1=0; u_i=d_i+10c_i-c_(i-1). Here d_0=0, d_1=b_0+1, d_i=b_(i-1) for 2<=i<m (units A<=8), c_0=c_(m-1)=0. Put s_i=-c_i; every interior even s_i=1. For interior odd pair j,m-j, 3<=j<=m-3, v_j=1 implies s_j+s_(m-j)=1 and b_(j-1)+b_(m-j-1)=9: both previous carries are -1 and the digit sum is between0 and18. Select j with s_j=1 in each pair, and i=m-1-j, even, 2<=i<=m-4. Physical borrow at odd j gives D_j=a_i-u_i<a_j, while D_i=a_j-u_j<=9. Hence u_i+u_j>=a_i-8>=-8. Substituting normalization and s_i=s_j=s_(j-1)=1 yields b_(i-1)+b_(j-1)>=11-s_(i-1). The odd pair identity b_(j-1)+b_i=9 gives b_(i-1)-b_i>=2-s_(i-1)>=1. Also v_i=-10 yields b_(i-1)+b_j=9-s_(i-1) (since s_j=1). Subtracting the previous odd-pair sum gives b_(j-1)-b_j>=2. These two distinct adjacent drops occur at even i and odd j; all selected j give disjoint drops. Monotone b with top1 and units<=8 has total drop <=7, so 3*(m/4-1)<=7, hence m<=12. Thus this ENTIRE j=0 species with stated endpoint digit conditions cannot preserve new positive rank for even one extra clock at m>=16, independent of our explicit payload choices. Does not rule out units9, different top width, the nonzero j species, a delayed return, or same-next aliases.

## 5. Next constructive obligation

Investigate j!=0 in the finite symbolic species equation U+10V=10+j(10Q+1)/11. Use symmetric tape uniqueness and physical inequalities for opposite-parity mirrored pairs (not finite grid enlargement), seek a new species with a nonuniform physical carry correction that returns to a larger signed-stride representative, possibly through an intermediate factor-loss row. The current j=0 branch has true old cap growth and simultaneous rank birth, but generically loses both ranks on the next clock; restricting to borrow-free new quotient cannot solve the long-width branch with top1/units<=8. For same-next repair, must enforce actual reflected sums and endpoints on a different representative, not merely compare residues. No induction, Lean theorem, or Lychrel existence established.

Evidence: run5_check.py executed original integer reversal for m=4,8,12,20,40,80 with specified different payload modes. 6/6 PASS, including exact carry tape and arithmetic next row, both-factor exit, true widths and safety. SHA256 71df12b8ec1f0607aebb39ddb48eeb5f591ada809e3f4d9fc98b878e1934f543. No Lean executable (command -v lean returned no path); no kernel acceptance or axiom audit.
