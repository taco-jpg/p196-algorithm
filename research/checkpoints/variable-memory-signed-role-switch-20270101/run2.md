# Run 2 — reciprocal borrow-front switch, simultaneous high-rank birth and variable payload
2027-01-01. Paper derivation + actual integer checks. NOT Lean compiled, NOT an all-time invariant. Public sources and repository issue #506 still report existence unresolved; Serotine recent messages through 22612 provide no accepted existence result.

## 1. Exact many-borrow minus -> plus transfer with arbitrary middle and staircase
Let k>=4, r>=k+2, X=10^k, A=X/10, R=10^r, B=10R, Q=AR=10^(r+k-1). Choose a nonincreasing finite staircase 3>=v_1>=...>=v_p>=0, p<=floor((k-2)/2), and pad v_i=0 thereafter. Allow the identically zero staircase. Define
  V=sum_(i=1)^p v_i(10^(k-i-1)-10^(i-1)).
Thus 0<=V<A/3 and V=0 mod 9. All digits below are LSD-first. Build k-digit high and low caps a,d by
  a_0=d_0=d_(k-1)=8, a_(k-1)=7-v_1.
For 1<=i<j=k-1-i put
  a_i=4+v_i, d_i=4+v_(i+1), a_j=d_j=4.
If there is a central index i=j put a_i=d_i=4. All are digits (4..8); the high cap has a nonzero top digit. Let alpha=val(a), beta=val(d). For ANY padded palindromic middle M of length r-k, define
  H=alpha R+X M+beta, n=(R-1)H.
The physical normalization of the signed coefficient product (x^r-1)H has exactly the borrow tape (-1)^(r+k-1) 0^(r+1): the units digit H_0=8 initiates the borrow; every lower-only coefficient is -H_i, every overlap coefficient d_i-a_i is <=0 except last, which equals 1+v_1 and ends it. All higher-only coefficients are nonnegative, with no further borrow. True width is 2r+k, head 7-v_1>=4 and units 2; source is nonpalindromic.

Let u_i=a_i-d_(k-1-i), U=val(u). The cap construction gives u_0=0, u_(k-1)=-1-v_1, u_i=v_i and u_(k-i)=-v_i at other supported staircase indices. Hence
  U=-A-10V, val(reverse(u))=V-1.
The middle cancels in H-rev(H), so H-rev(H)=UR+1-V. The recentered physical carry transfer of README section 1, with signed outgoing carries -1 through index r+k-2, gives
  T(n)=(R-1)[H-rev(H)+11 A R]+99 R/10 * ((X-10)/9)
      =(R-1)[10(A-V)R+1-V]+11(A-1)R
      =(B+1)[(A-V)R+V-1] = N.
Indeed the reversed borrow divided by 10 splits as A R(R-1)/9 + R(X-10)/90, with no fictitious endpoint or padding. This is an actual sign change at higher exponent; N mod (R-1)=11(A-1) is strictly between 0 and R-1. The staircase changes the signed raw cap payload, not a common mod-9 correction: for v_1>0 the coefficient u_1=v_1 is nonzero mod 9. Both source and target quotients have unbounded width, though the quotient shrinks by one digit at this transfer (no monotone quotient growth asserted).

The higher plus factor B+1, and even Q-1, can be made absent at the source. Vary the central middle digit (odd middle width) or central reflected pair (even) simultaneously over 0,1,2, with all other middle digits zero. The H increments are D_c=10^j or 10^j+10^(r+k-1-j), with j=floor((r+k-1)/2); any two choices differ by at most 4*10^(r-1)<0.91 R. For the test (B+1)|(R-1)H the reduced modulus is (B+1)/gcd(B+1,R-1)>0.90 R (gcd divides 11; in fact >=10R/11). For (Q-1)|(R-1)H the reduced modulus is (Q-1)/(10^g-1)>=R, g=gcd(r,r+k-1)<=k-1. Each test therefore excludes at most one of the three choices. At least one source has NEITHER higher factor. This is an explicit three-choice existence argument, not an expanded grid.

## 2. Zero payload: simultaneous actual rank birth and long physical spill
For V=0, N=(B+1)(Q-1). Thus the first step simultaneously acquires both plus exponent r+1 and minus exponent m=r+k-1 (new at the source by section 1). The next original step is
  W=T(N)=11 B(Q-1), and Z=T(W)=11(B+9)(Q-1).
Proof of the long-spill step: put C=10^(k-2), so Q=BC. The canonical blocks of N are [C | C-2 | B-1] with widths k-1,s,s, s=r+1, high to low (middle padded); actual width 2r+k+1. Its reversal is 10CB(B-1)+(9C-10)B+1. Addition gives W=11B(BC-1). In multiplication of Q-1 by B+1, the overlap of all-9 digits initiates a carry, which continues through the entire upper block and causes genuine width growth. This is precisely the long-spill case excluded from run 1's short-spill obstruction. W ends in s zeros, which are stripped by original reversal: rev(W)=rev(11(Q-1))=99(Q-1), giving Z exactly.

All four rows n,N,W,Z are nonpalindromic. n by its head and units, N by head1/units9, W by trailing zeros. For Z set H0=11B+99, h=s+2<=m (k>=4). Z=[H0-1 | Q-H0] with actual high width h, low width m. Palindromicity would force (H0-1)+rev(H0-1)=10^h-1 by outer h digits. Instead (11B+98)+(89B+11)=100B+109. Thus the actual negative rank m persists at least two further clocks with safety, no numerical alias or changed dynamics used.

## 3. Nonzero payload: true width, actual variable carries, exact next obstructions
For V>0 let D=V-1 (padded k-1 digits), d_j its digits, D*=rev_(k-1)(D), delta=D*-D, and G=(A-1-D)R+D. The target N=(B+1)G has literal padded blocks
  N=10(A-V)R^2+(A+9V-10)R+(V-1).
The middle and low blocks have width r, top has width k because 0<V<A/3. The head is >=6, units 9-v_1>=6. It is nonpalindromic: equality of the top and reversed bottom k digits would imply 10(A-V)=rev_k(V-1), impossible modulo 9 (1 versus 8). The actual next row grows, head1 and units >=2, so is safe as well.
In multiplication of G by B+1, the k-2 overlap raw sums are d_j+9-d_(j+1), j=0..k-3, because the two caps are digitwise complements. Outgoing binary carry c_j is 1 at a descent, 0 at an ascent, and retains the previous c at a tie. Initially c_-1=0. At least one descent occurs since d_0>=6 and d_(k-2)<=3. The final spill stops immediately: the next raw coefficient is d_(k-2)<=3. Thus there is no extra leading carry and the exact reversed overlap carry mask E=val(reverse(c)) satisfies 0<E< A/90. This is a nonuniform, payload-dependent physical tape, not a freely selected gauge.
The recentered transfer now gives exactly
  T(N)=(B+1)[(A-1+delta)R+(A-1-delta)]-99 R E.
Consequently the plus exponent r+1 is lost (99E<B+1 and gcd(R,B+1)=1). Also neither of the next two negative factors can occur literally:
  10 T(N) mod (10R-1) = 2[11(A-1)-9delta]-99E;
  1000 T(N) mod (100R-1) = 11[101(A-1)-99delta-90E].
Here the right sides are congruent representatives. Both are strictly positive using |delta|<=A-1, 90E<=A-10, and smaller than the corresponding modulus since R>=1000A. Thus the nonzero-staircase branch cannot supply immediate literal sign renewal at rank r+1 or r+2. No claim about a same-next repair or delayed renewal in this branch.

## 4. Attempt to close the all-time return; exact bottleneck
The zero-payload branch genuinely returns to a larger negative factor, and carries reach the far end. However its quotient collapses from width r+k to width r+3. At Z the new factor exponent m=r+k-1 and the true physical width is 2r+k+2. A renewed member of the proved source family (overlap k'>=4) must have width >=2m+4=2r+2k+2, a gap of k digits. Even an exact same-next representative can differ in width by at most one, since T never shrinks and grows by at most one. Therefore an immediate return is impossible, including width-changing alias. At least k-1 additional real growths are needed even allowing a same-next repair (at least 2k-5 clocks under the supplied 2G-T<=3 bound). Merely iterating this rank-gain macro is invalid.
For the exact disjoint phase with H>0, H-1 of width h<=m and Q=10^m, the arithmetic conjugacy is
  T((Q-1)H)=(Q-1)[H+10^h-rev(H-1)].
This follows from the same padded complement block expression; actual leading nonzero of H-1 is required. Starting from H0=11B+99, the first four quotient iterates (as long as h<=m, which holds for all four transitions for k>=4) are 22B+88, 44B+66, 88B+22, 176B-66. The next renewal cannot be invoked until the actual width catches the new stride. This exact bridge identifies a deterministic sparse-cap quotient dynamical problem, not a free choice of the next H.
NEXT: seek a symbolic delayed signed-cap return in this conjugate quotient dynamics, permitting an overlap-contact transition and a true same-next repair. Alternatively avoid the zero-payload collapse by finding a different nonuniform source borrow mask (not merely the staircase variation of all-one borrow prefix) whose post-switch plus row has a long spill while preserving independent quotient stock. Need an actual recurrent family, including every intermediate width and safety condition; no grid enlargement. The staircase nonzero branch's literal +1/+2 negative exits are excluded; arbitrary larger rank/alias/delay remain open.

## 5. Evidence
Companion run2_check.py executed at five chosen representative cases, two zero-payload and three nonzero staircase, up to overlap k=18. Verified original T, signed normalization tape, explicit new-factor source witness, exact next formulas, safe rows, nonzero payload physical carry mask and scoped exclusions. SHA256 ef1f0f3eb9f3ba7e18567dbdd22ede4dc9534cc531d991ad86ddce761e186d6b. Lean 4.19 and lake absent locally; no new Lean theorem, no formal acceptance, no existence proof. No prohibited axioms or modified reverse-add.
