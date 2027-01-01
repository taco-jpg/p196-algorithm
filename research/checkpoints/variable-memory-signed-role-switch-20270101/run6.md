# Run 6 — sharp positive-factor carry threshold and first full-spill exit

2027-01-01. Paper derivations, not formally checked. Current main README/check.py/run5.md, recent issue506 replies, Serotine22547+ (actual cursor22647 through22649), current MathWorld/OEIS checked. No accepted existence proof found. No larger finite grid or repeated prior construction.

## 1. All nonzero j species reduced to exact tapes
In run5 m even, Q=10^m, L=(10Q+1)/11. The symmetric v tape with value 10+jL must be
v_0=v_m=j, v_i=1-j (odd i), v_i=j-10 (interior even i).
Indeed add j times the alternating polynomial 1-x+x^2-...+x^m to the run5 zero-species tape. Although the candidate can have absolute coefficient22 for |j|<=12, comparison with any physical |v_i|<=18 gives symmetric difference |w_i|<=40. Its zero-value normalization prefix carries have |c_i|<=4, endpoints zero. Symmetry of w_i=10c_(i+1)-c_i forces both reflected carry differences zero (RHS <=8), hence c_i=c_(i+2), c_0=c_1=0. Thus all w_i=0. Physical u_0=j=a_0-D_(m-1); a_0>=1, D_(m-1)<=a_(m-1)-1<=8; hence -7<=j<=9. Central v_(m/2) even implies j even for m=0 mod4, odd for m=2 mod4. In every species exact output z=(10Q+1)H where H=(Q-1)[11(Q+U)-j]/110; H>0 and H<Q^2 because |U|<=Q-1. Thus h=digits(H)<=2m, so the theorem below applies to ALL species, not only j=0. Their attained plus rank can survive next clock only by completely carry-free normalization, regardless of the signed payload.

## 2. Sharp all-positive short/full-overlap retention theorem

For arbitrary r>=2, R=10^r, M=R+1, H>0, h=digits(H)<=2r, n=M H, use true original decimal reversal. The following iff holds:
 M | T(n) iff (normalization of (x^r+1)A has no carries) OR
 [h=2r and H=R^2-R+B with 1<=B<R and B units nonzero].
A is the canonical digit polynomial of H. The exceptional branch is genuine full spill; no other nonzero carry/borrow correction can retain M in this domain.

Proof: if h<=r no overlap and no carry. Otherwise nominal length L=h+r, true length K=L+delta, delta in {0,1}. With actual binary outgoing normalization carries c_i and terminal zero, run0 exact identity gives T(n)=M[H+10^delta rev(H)]-99E, E=sum_i c_i 10^(K-2-i). Carries start only at i>=r. Thus E has at most 2r digits, all binary. Write E=R A0+B0 (A0,B0 binary r-digit blocks, padded). Retention means M|99(A0-B0). gcd(99,M) is 1 if r even and 11 if r odd; |A0-B0|<M/9. For r even A0=B0. For r odd possibilities are A0-B0=0 or ±M/11. The signed-digit expansion of ±M/11 is unique with coefficients [-1,1], by highest differing coefficient dominance; it alternates ±1 at every position. Hence either nonzero case forces complementary alternating A0,B0. For -M/11 E_0=1,E_1=0; the carry at i=K-2 is already in the pure upper (non-overlap) region, where c_i=1 requires c_(i-1)=1. Contradiction. For +M/11 E_(2r-1)=1 and E_0=0; the high bit requires h=2r,delta=1; overflow instead requires E_0=1. Thus A0=B0.

If delta=0, high bit E_(2r-1)=0, so E_(r-1)=0. This is the last overlap carry c_(h-1). Every later raw column is a single digit <=9, so every later carry is zero; B0=0, A0=0. If delta=1, c_(L-1)=1, and every pure upper column needs incoming1 and digit9, propagating backwards to c_(h-1)=1. Thus E_0..E_r=1. Periodic A0=B0 forces every bit of E to be1, h=2r, the entire upper r digits of H are9, and the first overlap carry requires B units nonzero. Conversely that H produces exactly the full run c_r..c_(3r-1)=1 and E=(R^2-1)/9, yielding retention. Endpoints and true length included.

This proves no run5 symbolic species can make a genuinely nonuniform carry-retaining move at its newly attained positive rank (h<=2m=2r-2 with r=m+1). If it stays at that rank, its quotient must follow ordinary T without carry correction until the first possible full overlap. This does not exclude a delayed rank-losing exit, larger h, or a same-next alias.

## 3. First full-spill quotient renewal and literal +1 impossibility

In the exceptional branch n=R^3+(B-1)R+B, n is palindrome iff B=1: high zero block reflects to low positions1..r; this forces B one digit and B-1=0. With V=rev_r(B) (padded width r), exact next quotient is
 H1=R^2+(10V-2)R+B+1, T(n)=M H1.
Reason: rev(H)=V R+(R-1) and 99E/M=11(R-1). Since V>=R/10, H1>R^2, with width 2r+1 or 2r+2. Actual cap growth, not a modular identity. For B all 8, head sum 9 and actual addition has a carry from mirrored interior 8s, so both n and T(n) nonpalindromic.

Neither 10R+1 nor 10R-1 divides T(n), for any exceptional B. Set eta=±1, target M'=10R+eta, g=gcd(M,M') =1 except g=11 when eta=-1 and r odd. By exact quotient formula and reducing 100H1,
 M'|T(n) iff M'/g divides 100(B-eta V)+101+20eta.
For eta=+1, equality to j M' gives |j|<=10 but j=21 mod100, impossible.
For eta=-1, write S=B+V; 100g S+81g=j(10R-1), 0<j<20g, j=-81g mod100. For g=1 only j=19, giving S=19R/10-1. This has units9, length r+1, next-highest digit8. Its symmetric raw endpoint sum q<=18 must equal9 to emit units9; the same high endpoint plus incoming<=10 cannot emit8 with overflow. For g=11, j=9,109,209. j209 gives same impossible S. j9 gives S=(9R-90)/110, width <r and units1, impossible for padded symmetric raw addition with no overflow: low raw endpoint1 forces top emitted digit>=1. j109 gives S=(109R-100)/110<R and units0, so raw endpoint0 (no overflow), impossible since B units nonzero. Therefore literal stride +1 in either sign is excluded at the first full-spill clock. No assertion about higher stride increments or same-next reembedding.

## 4. Nonuniform second retention is fatal for units 1..8
Assume r>=3 and 1<=B units<=8. H1 has width 2r+1 and is
 H1 = 10R X + 8R + (B+1), X=R/10+V-1.
X is r digits, not all9, so normalization by M cannot overflow: after overlap the pure upper X block has a digit <=8 which clears the carry. Here E<=2r digits. As in section2, A0-B0=0 or (odd r) ±M/11. The negative sign is impossible by E_0=1,E_1=0. The positive sign forces E_1=1,E_2=0, impossible because i=K-3 is a pure upper column for r>=3. Thus retention iff E=R A0+A0. The first overlap (index r) has raw 8+B units+1>=10, so nonzero. Last overlap c_(2r) must be1 (else no spill and E=0); pure upper carries form an initial run of 1s followed by zeros. Therefore if v=r-digits(B) counts padded leading zeros, X has exactly v trailing 9s and repeated binary block requires first v+1 overlap carries 1, remaining r-1-v overlap carries 0, last overlap carry1. This is a genuine physical two-burst pattern except v=r-1, where all overlap carries persist.

Write b_i for padded B digits. For first v+1 overlap carries the initial raw sum and the trailing9 digits of X force 1. At overlap i=r+v+1 (if v<r-1), raw X_v + b_(v+1) plus incoming1 equals b_(r-v-1)+b_(v+1). Every later overlap before final has raw b_(r-i)+b_i (i offset1..r-1); zero carry holds iff these <=9. The omitted pairs with i<=v have b_(r-i)=0, so the exact criterion is b_i+b_(r-i)<=9 for ALL 1<=i<r. The last overlap has top X + 8 (plus previous carry), hence initiates or retains 1; pure X tail gives exactly v carries and clears. When v=r-1, X top=B units and all preceding 9s persist, then top<=8 clears; same criterion automatic. Consequently
 E=(R+1)(R-10^(r-1-v))/9.
Padded rev_r(X)-B=1+R-11*10^(r-1-v), also valid for v=r-1 by direct digits. rev_r(B+1)=V+R/10. Reversing the X|8|B+1 blocks gives
 rev(H1)-H1=11(R-10^(r-1-v))=99E/M.
Therefore whenever retention occurs, T(M H1)=2M H1, i.e. M H1 IS A PALINDROME. Conversely palindrome implies retention. Thus for units1..8 the first full-spill branch cannot retain the plus rank twice while safe. It either loses rank or already hits palindrome, despite allowing variable nonuniform carry length and independent stock.

## 5. Next task
The surviving units9 full-spill branch has H1 units0 and often width2r+2. It is not covered by section4. Direct spot checks B=129 and B ending9 with all preceding digits1 or2 give safe second retention at r=3,4,7 (exploratory only; not certified all widths). Derive exact carry-block law including third high bit of E, zero trailing digits, and actual growth. Seek safe return to a higher signed factor through a longer overlap, or a same-next representative; no new grid. In particular the full-spill result makes literal one-clock +1 impossible and rules out short positive-rank carry renewal in ALL j species. An all-time construction still needs a different width regime or delayed transition.

Evidence: run6_check.py 100 selected original integer checks (5 r values, 14 threshold/exit examples and 6 second retention examples each), all passed. SHA256 6eaa44f84d8456b68547454b3141dfbb05f52f4642d64c60c8d9efeadff10aae. First test initially had overly narrow quotient width assertion (2r+1 only); corrected to 2r+1 or 2r+2 and reran successfully. No Lean executable (command -v lean empty), no compilation or axiom audit; all mathematical statements paper-only, P196 unresolved.
