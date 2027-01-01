# Five-clock nonuniform payload: synchronized plus/minus overlap and variable-degree defect
2027-01-01. Paper proof and exact symbolic coefficient checks; no accepted Lean result or Lychrel existence claim. Distinct from the native direct canonical-Delta cap return, N3 split gauge, and static modular support: this packet follows the ORIGINAL decimal orbit through a synchronized physical contact between two different factor scales. No scheduled tasks or task-slot changes.

## 1. Arbitrary variable cap degree: exact synchronized correction

Write P=10^L, D=(P-1)(P^2+1), Phi=P^2-P+1. Take K=aP+b with 1<=a<b<P, e=digits(a), T=10^e, U=b-1. In the subtraction U-a let beta_i be the genuine binary decimal incoming borrow at index i (least significant first), beta_0=beta_L=0, and W=sum_{i=1}^{L-1} beta_i 10^(L-1-i). Define J=K+TP-T R_L(U)-R_e(a), with R_j padded decimal reversal. This is the scalar complement-piston coefficient K+10^digits(K-1)-rev(K-1), whether or not the subtraction borrows. Then the exact ORIGINAL physical identity is

    F(D K) = D J + 99 T W Phi.                         (1)

Proof: C=(P-1)K=a| (b-a-1)_L | (P-b)_L, true width 2L+e. Write C=aP^2+x, x=(b-a-1)P+P-b. Since a<b, x+a<P^2 and its low L digits are the complement of U-a; there is no carry outside that block. Thus DK=(P^2+1)C=a|(x+a)_(2L)|x_(2L), true width 4L+e. Signed normalization of U-a gives Delta=R_L(U-a)-R_L(U)=-(P/T)R_e(a)+99W: each borrow contributes 99 times its reflected place. Direct reversal of the first three-block numeral gives F(C)=(P-1)J+99TW. Direct reversal of the second gives F((P^2+1)C)=(P^2+1)F(C)-99TPW, because adding a to the complemented low block has the identical carry tape with opposite sign. Combining proves (1), including physical leading widths and center. This applies to many independent borrow markers and e growing as far as L, not just a scalar one-digit contact. W=0 gives actual factor retention even through overlap; W>0 gives a signed Phi defect, not a quotient-only recurrence.

For a single digit a, if the subtraction borrows across t trailing places, 99TW=11(P-10^(L-t)). At a synchronized first exit K=P+1+y (0<y<P-1), t=v10(y). In particular if y has nonzero units, the first overlap still retains D. At the next clock independent borrow bits can appear.

## 2. A nonuniform five-clock source that actually enters this contact

Fix Q=10^6, B=Q^2, Delta=244558, K0=11 Delta=2690138, K3=19209872, C0=(Q-1)(Q K3+99Q/10). For every k>=1 use the pal binary base-Q word w=(10)^k 11 (01)^k, m=4k+2, V=w 00 w, U=w Q^(m+2), and L=12(k+1), P=10^L. Interpret all these words in base Q. The two copies and the two-block central gap are literal; V=(P^2+1)w, and U+R_Q(U)=V with disjoint supports. Take actual positive seed n0=(Q-1)(Delta U+1).

First two clocks (not assumed from the pending native packet). For H=Delta U, each active base-Q block contributes precisely one p=6 digit borrow interval in multiplying (Q-1)(H+1); the first run is separated from the low end, the last borrow clears at the high tail. The reversed borrow contribution is 99W_b=(11Q/10)(Q-1)R_Q(U). Delta+rev_6(Delta)=11Q/10. Hence n1=(Q-1)(Q^(2m+2)+Delta V+1). This has one extra true decimal digit. The low singleton active block now emits no borrow; every other active block emits the same interval, and the extra high digit shifts the reflected tape by one. Thus the new correction is 11Q(Q-1)(V-Q^(2m+1)), while rev(H1)=10 rev_6(Delta)V+1 for H1=Q^(2m+2)+Delta V. Substitution cancels the high term and gives n2=(Q-1)K0 V. n0 starts2 ends9; n1 starts12 ends41; both are nonpalindromes.

For n2 through n5 the factor P^2+1 is disjoint and actual F commutes with it: a cap C of width <=2L has literal repetition C|0^(2L-digits(C))|C, so rev((P^2+1)C)=(P^2+1)rev(C). Here the inner caps have the following exact decimal templates, interpreted as prefix, block^(k-1), middle, block^(k-1), suffix:
```
2 | 690135309864 | 690135309864690137999997 | 309864690135 | 309864690135309862
5 | 379170620829 | 379170620829379175999994 | 620829379170 | 620829379170620824
9 | 659431340568 | 659431340568659440999990 | 340568659431 | 340568659431340559
192 | 098626901373 | 098626901373098719999807 | 901373098626 | 90137309862690128
```
The actual widths are 24k+19,24k+19,24k+19,24k+20, all <2L=24k+24. These four rows are safe by respective first mirrored mismatch at indices 2,0,1,0 (zero-based; explicit fixed outer digit sequences 269/268,5/4,96/95,1/8). The exact template arithmetic is polynomial: set X=B^(k-1), appending a fixed word d of length l sends z->10^l z+value(d), appending a repeated 12-digit block b sends z->Xz+b(X-1)/(B-1). Reversing the entire template reverses every field and their order, retaining internal padding. Coefficient equality in Q[X] verifies each F identity for ALL k, not just sampled k. In the first template the polynomial equals (Q-1)K0 w; in the last it equals (P-1) H0 where
    H0=K3+C0*(B^k-1)/(B-1).
Thus n5=D H0. This is an exact cross-family reembedding of the five-clock gain into two distinct paired factors, one minus at L and one plus at 2L.

## 3. Actual eleven-clock synchronized contact, all k

Let A=H-1. While 0<A<P the scalar update is A'=10^digits(A)+A-rev(A). H starts 2 mod9 and preserves it. The inner C=(P-1)H is nonpalindromic because the reversal coefficient 10^digits(A)-rev(A) is 0 mod9. The outer factor is disjoint while C<P^2. The cap templates (prefix, block^(k-1), suffix) at clocks 0..11 after n5 are
```
19209862      690137309862 690137309871
101319489     580510419489 580510419580
1015405474    494525505474 494525506479
1269350219    549780450219 549780461378
2537709340    090659909340 090659921757
4966409779    190220809779 190220844405
9921929558    270441729558 270441797711
18743958117   541882458117 541882506412
97283429302   970697029302 970696571631
183665859695  050304949695 050304133352
930334456644  453355546644 453345566971
1750668913290 006709993290 006691133932
```
Each is an affine polynomial in X. The same coefficient calculation verifies A0=H0-1 and every one of the eleven scalar identities. Prefix lengths are <=12 through time10, and 13 at time11, so this is exactly the first contact, not an artificially selected clock. A11=P+y with y given by the template (750668913290,006709993290,006691133932), hence y>0, y units2. n16=D(P+1+y) has true width4L+1, leading1 and units7. In (1) take a=1, b=y+1; W=0 since y units2. Therefore n17=D K, K=11P+y-10R_L(y). The first four digits and reversed last four digits of y give 9.3566P<K<9.3577P, and K ends362. Thus n17 starts9 ends8, actual true width4L+1. The next application of (1) has a=9, b=K-9P, U=b-1 ending361, so exactly one outgoing borrow (units1<9, tens6 clears); 99TW=99P/10. Put J=K+10P-10R_L(b-1)-9. The exact true next row is

    n18=D J+(99P/10)(P^2-P+1).

It grows with outer raw sum17, hence leading1 units7 and is nonpalindromic. Both old factors are lost: modulo P-1, after multiplication by 10, the residue is99; modulo P^2+1 the residue is nonzero since gcd(P^2+1,P)=1 and 99 is smaller than P^2+1. This is a real nineteen-row (0..18) all-parameter safe family.

The defect row has no uniform affine-growing signed repunit factor in this parameterization. The U=b-1 template is (357356947289,082710917289,083492473361). Exact coefficient calculation gives K=(9357366304646030000000000000000 X+781556854473362)/1000001 and J=(17723631727093259000000000000000 X+475191818935823)/1000001. The integer quartic f=(1000001/11)n18 reduces modulo13 to 3X^4+3X^3+10X^2+3X+1. It has no linear or monic quadratic factor over F_13 (the companion checks all 13 and 169 possibilities); hence it is irreducible over Q. Its nonzero intermediate coefficients exclude a degree-4 binomial associate. Consequently no 10^c X^j +/- 1 with fixed integer c, j>=1 divides this polynomial. Nor can such an integer factor divide n18 for all sufficiently large k: clear denominators in rational polynomial division and use the strict degree bound on the integer remainder at X=B^(k-1). This does not exclude sporadic numerical divisors, other rank scalings, or later physical recovery.

## 4. Why the most direct regenerative exit is false even at arbitrary cap degree

The variable-degree identity gives a sharp obstruction to jumping straight to the full larger minus factor P^4-1. If W>0, P^2+1 cannot divide F(DK), since gcd(P^2+1,Phi)=gcd(P^2+1,10)=1 and 0<99W<2P<P^2+1 for L>=2. If W=0, divisibility by P^4-1 requires P+1|J.

Write Z=U-a; W=0 means digitwise subtraction, so U=a+Z without carries and R_L(U)=R_L(a)+R_L(Z). Write Z=T z1+z0 with 0<=z0<T, 0<=z1<P/T. Mod P+1 the formula for J becomes
    T(z1-R_(L-e)(z1)-1)+z0+R_e(z0)+1 .
The expression lies strictly between -(P+1) and P+1. Its vanishing forces z1=R_(L-e)(z1) and z0+R_e(z0)=T-1 (the last three terms must sum to T). This includes the empty high block if e=L. Hence z0 is digitwise anti-complement, e is even, and
    J=(P+1)(a-R_e(a)+z0+1).
Put t=a-R_e(a)+z0+1. Since a+z0 is digitwise carry-free, a_i<=9-z0_i=z0_(e-1-i). Thus t-1 has true e-digit width (leading digit >=leading(a)>0) and digitwise complementary mirrored pairs. Therefore the very proposed renewal row F(DK)=(P^4-1)t is a PALINDROME. This excludes the safe direct quadrupling for every cap degree and every borrow tape in (1), not just the sampled p=6 cap.

A strict direct plus factor P^3+1 also cannot appear in (1): modulo Phi the target is -J, and 0<J<2P^2, J=2 mod9. Since Phi=1 mod9 and 3Phi>2P^2 for L>=2, only J=2Phi could work. But J>=2Phi requires K>P^2-2P+2, forcing a=P-2,b=P-1 under a<b<P. Then K-1=(P-2)(P+1) has reversal far too large: J=2P^2-P-1-(P+1)R_L(P-2)<2Phi. This is an obstruction, not a proof of termination.

## 5. Verification and scope

Run python3 verify.py (SymPy). All coefficient equalities, the quartic irreducibility test, and independent exact original decimal replay for k=1,2,3,4,8,16,32,64 through all 18 transitions passed. The all-k statements are justified by the displayed exact polynomial and digit arithmetic, not finite extrapolation. Lean 4.19/lake/lean4checker not present in this runtime. Lean draft, if supplied, is an uncompiled arithmetic certificate, not an accepted theorem. The full five-clock renewal remains OPEN: the new variable-degree synchronized defect would need a later genuinely safe transition into a different live family, not direct quadrupling or the ruled-out affine factor at n18. No finite seed has been proved safe for every clock.
