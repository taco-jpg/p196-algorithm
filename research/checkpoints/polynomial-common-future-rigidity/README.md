# Polynomial common-future rigidity for periodic-stock decimal families

Status: PAPER PROOF with exact executable arithmetic; NOT a Lean kernel receipt and NOT a decimal Lychrel existence proof. Original definitions: lean/P196/Foundations/LychrelDigitSums.lean, reverse10, step, orbit, IsLychrel. No modified reversal, no virtual center, no extra axioms.

## 1. Arithmetic closure for arbitrary finite numbers of growing stocks

Fix p>=1, B=10^p, D=B-1, X=B^k, R_k=(X-1)/D. Let P be a rational polynomial whose coefficients have a common denominator dividing 10^s D for some fixed s, such that P(B^k) is a positive integer for all sufficiently large k.

**Theorem.** There are an effectively constructible rational polynomial Q in the same coefficient class and K such that reverse10(P(B^k))=Q(B^k) for every k>=K. In particular the original step is represented by P+Q, and every fixed finite orbit segment has exact eventual polynomial formulas.

Proof. Multiply by 10^s; decimal reversal is unchanged by trailing zeroes. Write M=10^s P(X)=S(X)/D with S integral. Since X=1 mod D and M is integral, D divides S(1). Polynomial division yields M=C+R_k A(X), with C=S(1)/D integral and A integral. Normalize this expression in base X starting at the low coefficient. Each unnormalized chunk has form a R_k+b, where incoming carry b is eventually constant. Write a=Dq+r with 0<=r<D. Then

    a R_k+b=q X+r R_k+(b-q).

For r>0, the remainder r R_k+b-q lies in [0,X) whenever R_k>|b-q|. If r=0 and b-q>=0, carry q and remainder b-q are correct for sufficiently large X. If r=0 and b-q<0, use carry q-1 and remainder X+b-q=D R_k+(b-q+1). Thus all normalized chunks have form r R_k+t, 0<=r<=D, with fixed r,t and fixed carry. The high carry is a nonnegative constant because M is eventually positive.

Choose j>=1 so 0<=r R_j+t<B^j; such a j exists by the remainder bounds (r=0 requires t>=0, r=D requires t<=0, and 0<r<D has increasing slack at both ends). For k>=j,

    r R_k+t = r R_(k-j) B^j + (r R_j+t).

The canonical decimal word therefore consists of fixed literal strings and finitely many repetitions, each with exponent k-j, of a fixed p-digit word. Every nonleading chunk is padded to exactly pk decimal digits. Remove leading zeros before reversal: a leading zero block can be deleted entirely, and a first nonzero repeated block loses only a fixed initial prefix of zeroes. For k>=j+1 this is well-defined even in the latter case. Reflect the order of all pieces and reverse their digits. Trailing zeros of M become harmless leading zeros. Concatenation of fixed strings multiplies by fixed powers of ten; concatenation of a repeated block of value v and length p(k-j) multiplies by X/B^j and adds v(X/B^j-1)/D. Induction over pieces gives Q with common denominator of the required form. This computes a sufficient K rather than relying on sampled widths. Positivity and integrality transfer to the original orbit; the degree of P+Q equals the degree of P since for every positive n, n<T(n)<11n (reverse10(n)<10n). Q may have lower degree. QED.

For a fixed clock t, write P_t for the orbit polynomial and R_t for its reversal polynomial. Palindromicity on sufficiently large k is exactly P_t(B^k)-R_t(B^k)=0. If this polynomial vanishes identically, the clock is eventually bad; otherwise a rational Cauchy root bound makes it uniformly safe for all sufficiently large k. This includes every clock through a shared endpoint, not merely a selected macro boundary.

## 2. Rigidity of bounded clocks, variable offsets and variable stride

Let P be nonconstant and eventually positive integral. Suppose infinitely many k admit safe common-future equalities

    T^a(k)(P(B^k)) = T^b(k)(P(B^(k+d(k))))

with d(k)>=1 and 0<=a(k),b(k)<=H, safety through the endpoints. Then some fixed a,b,d satisfy the exact polynomial identity

    P_a(X) = P_b(B^d X).

Proof. Let m=deg P and c>0 be its leading coefficient. For all sufficiently large k, uniformly for d>=1, P(B^(k+d))/P(B^k) >= B^(md)/4. On the other hand equality of the endpoints gives P(B^(k+d)) <= 11^H P(B^k). Thus d is bounded. Infinite pigeonhole gives one triple a,b,d with infinitely many k. Eventual polynomial closure makes the displayed identity an equality of rational polynomials, since their difference has infinitely many distinct roots. Each of the finitely many required safety differences must be nonzero as a polynomial, since it was safe at infinitely many k. Root bounds therefore certify the whole collision for all sufficiently large k.

Moreover a>b: if a=b, eventual strict increase of P_a with X contradicts equality; if a<b, T^(b-a)(P_a(B^d X))=P_b(B^d X)=P_a(X) for large k, contradicting positive rank growth and P_a(B^d X)>P_a(X). Consequently the common-future certificate is an actual directed return on the later phase:

    T^(a-b)(P_b(X)) = P_b(B^d X).

This is an equality of true canonical integers on all large k, with every intervening clock safe. Hence it would prove Lychrel existence. But bounded variable temporal offsets in a fixed polynomial family are not a genuine escape from directed renewal: they reduce to one fixed directed return.

Finite-phase extension: let a finite list of eventual polynomials have the same positive degree, with positive strides between successive parameter values and bounded clocks. A proposed infinite chain has a bounded stride by the same leading-coefficient comparison (take min and max across the finite list). There are finitely many edge types (source phase, target phase, a,b,d). Discard types occurring only finitely often; every remaining type is an exact eventual polynomial identity with eventual safety. Along an infinite tail, a phase repeats, giving a finite cycle of positive total stride. Compose two successive edges by advancing each shared endpoint to the maximum of the two clocks on the intermediate phase. The newly traversed segment is safe because it is one of the two given intermediate paths. This composes the shifts additively and preserves the safe common-future identity. The cycle becomes the one-phase identity above, hence a directed return. Changing digit splits is allowed insofar as the actual common-future paths start at the first positive rank clock, which depends only on the folded raw sums. This theorem does not cover unbounded clock offsets, unbounded phase alphabets, different degrees with growing reparameterizations, or arbitrary nonpolynomial stocks.

## 3. Explicit adjacent-width collision control

For k>=0 let u_k be the word 11 followed by 2k+2 copies of 9 followed by 000. Let v_k be 998 followed by 2k copies of 9 followed by 012. Then both are nonpalindromic and

    T(u_k)=T(v_k)=x_k=1210000*100^k-1089
         = decimal word 120 followed by 2k copies of 9 followed by 8911.

For example, u_0=1199000, v_0=998012, x_0=1208911. This exact identity follows by ordinary decimal concatenation/reversal, or raw coefficient vectors (most significant first; symmetric) for u and v respectively:

    (1,1,9, 18^(2k+1), 9,1,1)
    (11,10,8, 18^(2k), 8,10,11).

Here exponent denotes repetition, not numerical exponent. The center is genuine (18, hence digit 9) in the odd-width first seed; the second seed is even-width. The nonpalindromic common target has first/last digits 1 but its second and penultimate digits are 2 and 1. These collisions have equal rank at a fixed k; they do not connect distinct k.

The repository already has cross-width collision classification (lean/P196/CrossWidthCollisionStates/Classification.lean and related modules), so this control is not asserted as a new classification.

**Exact computed all-width obstruction for this specific x family.** Run polynomial_collision.py. The common stabilization threshold for clocks 0..1000 is k=352. All 1001 palindrome difference polynomials are nonzero, and their root bounds are below 100^352. Each orbit polynomial is affine A_t X+C_t. Normalize each by the unique power 100^e such that A_t/100^e is in [1,100); the 1001 normalized keys (C_t,A_t/100^e) are distinct. Let L=lcm of the denominators of all A_t, and M=max |C_t|. The script verifies 100^352>2LM. For any integer d>=1 and k>=352, a numeric collision would satisfy

    (A_a-100^d A_b) X=C_b-C_a.

A nonzero leading difference has magnitude at least 1/L, contradicting X>2LM. If it is zero, equality requires equal constants and equal normalized keys. This forces a=b, then d=0 by positivity. Thus no shared future with both clocks <=1000 exists for k>=352, **any** positive stride d. This is not a general obstruction to longer clocks.

Local Python execution of equivalent source: 3,600 exact reversal controls on 1,200 random signed rational polynomials (including terminating-decimal coefficient denominators); all passed. Example: threshold 352, 1001 distinct keys. This is rational computation plus the paper closure proof, not native_decide or Lean verification.

## 4. Search and next target

Additional actual-integer exploratory tests used ordinary right-to-left carry normalization and stopped at the first palindrome. 20,000 random single-stock templates (stock length k=14, stride 1..3, clocks <=100), 3,652 admissible mirrored signed-carry stock extensions (clock <=120), 40,000 random multi-stock templates (2..4 stocks, k=12, stride 1..2, clock <=100): no candidate joining three successive parameter values. A separate 60,000-template variable-clock experiment started at k=2, used strides 1..2 and horizons 250/350/450; four safe first-pair collisions but no three-member chain. These are finite negative tests, not exhaustive results; only the symbolic computation in section 3 proves an all-width claim.

The original task's supplied SHA 83286bdeb9134ba56ccadc4f75a8a432d84a570d returned GitHub 422 and issue 967 returned 404 through this session. The prior stated native result was not independently verified; no claim is made about its scope beyond the prompt. Main README explicitly describes existence as unresolved. Lean/lake were not available in the local runtime, so no kernel receipt is claimed.

Next substantive escape: use unbounded clock offsets after actual stock contact, or a nonpolynomial/variable-degree arithmetic family. A common-future chain must connect different parameters rather than merely exhibit unbounded separate equal-rank pairs. No existence theorem, finite Lychrel seed, or infinite connected safe component has been established.
