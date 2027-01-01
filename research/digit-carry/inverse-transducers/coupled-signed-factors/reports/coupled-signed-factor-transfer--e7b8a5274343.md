# Coupled signed-factor reversal, asymmetric transfers, and forced-palindrome barriers
2027-01-01 | Independent paper proof and exact integer regression; NOT Lean-checked. No existence claim.

Let rev be ordinary decimal reversal, rev_w padded reversal of exactly w digits (rev_0(0)=0), T(n)=n+rev(n). All widths below are physical unless explicitly padded. No changes to original dynamics.

## 1. Global signed-product identity
Let F(x)=prod_j (x^{k_j}+s_j), k_j>=1, s_j=+1 or -1, K=sum k_j, sigma=prod s_j, c>0, n=F(10)c. Let C(x) be the decimal digit polynomial of c, with low digit first. Normalize the integer coefficient polynomial F(x)C(x) at base ten with actual signed carries u_i, u_0=0, d_i=a_i+u_i-10u_{i+1}, 0<=d_i<=9. Take L=max(len(n),K+len(c)), e=L-len(n); u_L=0 by equality of numeric values. Let B=sum_{i=1}^{L-1}u_i 10^{L-1-i}, signed, not a freely chosen carry word. Reciprocal evaluation at x=1/10 gives exactly
  10^e T(n)=F(10)[10^e c+sigma rev_{L-K}(c)]-99 B.
Proof: d polynomial=F C+(x-10)sum_i u_{i+1}x^i; F reciprocal has sign sigma, and 10^(L-1)(1/10-10)=-99*10^(L-2). Padding on left adds exactly e trailing zeros to true reversal. This accounts for leading zeros, all carries, all centers, and actual growth. Thus gcd(F(10),T(n))=gcd(F(10),99B), because F(10) is coprime to ten. A lost factor proves the source nonpal. For one factor the carries are in {0,s}. For nested factors the normalization polynomial U_total=U_outer+F_outer U_inner (using consistent zero padding); reversed signed carries combine as B_total=B_outer+s_outer F_outer(10) B_inner. This permits exact cancellation in mixed-sign products, not independent carry constraints.

## 2. Complete overlap barrier for equal-exponent sign acquisition
Q=10^k, P=10^h, 1<=h<=k, J exactly h digits. Plus: n=(Q+1)c, c=JQ+D, 0<=D, D+J<Q, X=D+J. Minus: n=(Q-1)c, c=JQ+D+1, J<=D<Q, X=D-J. Physical digits are respectively J|X|D and J|X|(Q-1-D), padded low/middle k. Let b be the reversed interior binary carry/borrow word of D+sJ (absolute signed carries, not the full product carries). Then 0<=b<=(Q/10-1)/9 and exactly
  T(n)=(Q+s)A-s*99 P b,
  A_plus=c+P rev_k(D)+rev_h(J),
  A_minus=c+P(Q-rev_k(D))-rev_h(J).
Derive rev_k(X)=rev_k(D)+s*(Q/P)rev_h(J)-s*99b by telescoping normalization. Outer plus modulus is retained iff b=0; minus iff b=0 or k even and b=(Q-1)/99. Reason: gcd(99,Q+1)<=11, gcd(99,Q-1)=9 for k odd, 99 for k even; compare the possible multiples with the displayed bound.

For b=0 write X=UP+V (U padded k-h, V padded h). In plus case c+rev(c) modulo Q-1 is X plus its cyclic reflected digits (reflection i -> h-1-i mod k), so T(n) divisible Q^2-1 iff X=Q-1 (already divisible) or U,V both digitwise 9-complement antipalindromes. The latter follows from sum Q-1, whose all-nine output cannot start any carry. In minus case T(n)/(Q-1) modulo Q+1 equals
  P(U-rev_{k-h}(U)-1)+V+rev_h(V)+1.
Its absolute value is <Q+1; zero iff U is a padded palindrome and V is a 9-complement antipalindrome. For the productive plus and minus cases respectively, T(n)=(Q^2-1)m with
  m_plus=J-rev_h(J)+P-V;
  m_minus=J-rev_h(J)+V+1.
In both, E=m-1 is an h-digit 9-complement antipalindrome: if W=P-1-V in plus or W=V in minus, the digitwise no-carry/borrow condition gives j_i<=9-w_i=w_(h-1-i). Then E's unnormalized digits w_i+j_i-j_(h-1-i) lie in 0..9, sum to nine across the reflection, and E>=J. Hence 10^(h-1)<m<P and target literally E|9^(2k-h)|rev_h(E), a palindrome. These productive switches cannot be safe. In the exceptional alternating borrow case b=(Q-1)/99, initiation of the last borrow from zero forces h>=k-1. Substituting rev_k(D)=rev_k(X)+(Q/P)rev_h(J)-(Q-1), the quotient modulo Q+1 is now
  P(U-rev(U)-2)+V+rev_h(V)+1.
If h=k-1, U one digit, expression strictly between -(Q+1) and 0. If h=k, only possible multiple is -(Q+1), requiring V+rev_k(V)=Q-2, impossible mod 11 since k even. Thus no productive safe acquisition of the opposite equal-exponent modulus while retaining the source modulus anywhere in these overlap charts.

## 3. Safe asymmetric transfers in BOTH directions
These escape the preceding equal-exponent barrier, and have exact variable exponents. For k>=2, l>=k+1, Q=10^k, R=10^l, d=l-k, set n=(Q+1)(11R-2). The physical decimal word is
  11|0^(k-2)|10|9^(d-1)7|9^(k-1)8.
Reversing this literal word gives rev(n)=90QR-20R-99Q+11, hence
  T((Q+1)(11R-2))=(R-1)(101Q-9).
Source head 1/last 8, target head 1/last 9, and target grows exactly one digit (length k+l+3). Both nonpal. This is a genuine larger minus modulus, not a relabeling: source mod R-1 =9(Q+1), strictly between 0 and R-1 for l>=k+1, k>=2.

More generally h>=2, H=10^(h-1), k>=h, l>k, u,v>=1, u+v<=9, a=uH+v, b=u+v:
  T((Q+1)(aR-b))=(R-1)([(11-v)H+v]Q-v(H-1)).
Proof: source is [aQ+(a-1)]R+(10^d-b-1)Q+(Q-b). Reversal evaluates to (11-b)H QR-bH R+Q(rev_h(a-1)-10H)+rev_h(a). Collect terms; a+rev_h(a)=b(H+1), rev_h(a)-rev_h(a-1)=H.

Opposite direction: h>=2, k>=h, l>k, a=uH+v+1, b=u+v+1, u,v>=1, u+v<=8:
  T((Q-1)(aR+b))=(Q-1)(R+1)[(10-v)H+v+1].
Proof: source=[a(Q-1)]R+(b-1)Q+(Q-b). Its reverse is (Q-1)[(11-b)H R+10H-rev_h(a-1)], since rev_k(Q-b)=(11-b)Q/10-1 and rev of the head a(Q-1) equals (Q-1)(10H-rev_h(a-1)). Collect and use (a-1)+rev_h(a-1)=(b-1)(H+1).
In particular k>=2, l>=k+2:
  (Q-1)(12R+3) -> 92(Q-1)(R+1) -> 173(Q-1)(R+1).
Both transitions are literal original clocks; source head1/last7, first target head9/last8, next target nonpal by the nested complement criterion below (D=172 has odd width). Larger plus factor R+1 newly acquired: source mod R+1 = -9(Q-1), nonzero. The target is a real mixed-sign stock state.

When (Q-1)m<R and 1<m<=Q, disjoint plus geometry n=(R+1)(Q-1)m duplicates the short quotient with intervening zeros. True reversal and palindrome test reduce exactly to the short quotient. Write D=m-1, w=len D. Then
  T(n)=(R+1)(Q-1)[m+10^w-rev(D)].
The state is pal iff D's true digit pairs sum to nine. Thus both factors persist through this chart with exact endogenous cap growth; m strictly increases, so a finite disjoint chart is not an all-time invariant. From m=92 the first cap update is 173. These two asymmetric macro families are not yet composable at increasing scales. For the first plus->minus family with l>=k+3, next two caps under the disjoint minus recurrence (while within the chart) are 1001Q+990, then 1111Q-11. They do not supply a return.

## 4. No upward plus acquisition anywhere in disjoint minus chart
For n=(10^K-1)(D+1), 0<D<10^K=Q, physical reversal gives T(n)=(Q-1)c', c'=D+1+10^w-rev(D), w=len D. In particular c'<=2Q-1 and c'==2 mod9. Suppose 10^L+1 divides T(n) for L>K. Let g=gcd(K,L), P=10^g. Standard Euclid identity gcd(10^K-1,10^L+1) is P+1 if K/g even and L/g odd, otherwise 1. Gcd1 is impossible by size. Else (10^L+1)/(P+1) divides c'; size implies L=K+g (if L-K>=2g the quotient exceeds 2Q). Set F=(P Q+1)/(P+1), which exceeds 0.9Q and is 1 mod9. Hence c'=2F; w=K by size; and
  D-rev_K(D)=2F-1-Q=(P-1)(Q-1)/(P+1).
The explicit D0 with decimal word (9^g 0^g)^(K/(2g)) realizes that difference, with every reflected digit difference equal to +9 or -9. It is the ONLY possible D: subtract the two antisymmetric coefficient polynomials of the same difference. Their coefficient magnitudes are <=18; if nonzero with root10, antisymmetry gives root1/10, hence integer polynomial divisibility by (x-10)(10x-1)=10x^2-101x+10 (Gauss lemma). At a largest absolute coefficient M>=1 of the quotient, the corresponding central convolution coefficient has magnitude >=81M, contradiction. Thus all reflected digit differences are fixed at +/-9 and D=D0. But D0 is 9-complement antipalindromic, so the source n literally D0|rev(D0), a palindrome. Therefore no nonpalindromic source in the disjoint minus chart can acquire ANY larger plus factor in one genuine clock, even using cyclotomic factor sharing. D=0 also already pal.

## Status / next obligation
A coupled system must leave disjoint minus geometry, or exploit a new modulus via cancellation between signed carry stocks, before growing its plus exponent. Equal-exponent overlap acquisition is also blocked as proved above. The two asymmetric safe transfers and the exact mixed-sign carry polynomial give an explicit alternative to the direct native m/J sign switch or inverse skip; they do NOT produce an inductive return. Next target: overlap cap relation with unequal exponents and a carry-word congruence that maps the asymmetric target into a new safe larger plus chart. No arbitrary clock or externally selected carry is admissible.

Executed independent exact-integer tests: 5,400 arbitrary-width one-factor telescopes/gcds; 800 mixed signed multi-factor telescopes/gcds; 6,000 block identities/retention checks (5 productive random same-exponent cases, all pal targets); 1,680 constructed same-exponent pal targets; 28 forced alternating-borrow cases; 406 literal asymmetric plus->minus cases; 377 minus->plus plus next-step cases; 546 variable internal-gap identities; 99 cyclotomic forced-pal controls. These are regression checks, not proofs of induction. Reproducer verify.py is adjacent. No Lean/lake executable available locally; issue 962/964 and lean-toolchain content calls returned 404, but repository metadata, current commit search and commit diff worked. Main intake commit 7ce73ce168e8fa5f5412cb043f487e778e17c67d explicitly reports no accepted all-time certificate. No claim of Lean verification, no axiom additions, no admitted theorem, no existence proof.
