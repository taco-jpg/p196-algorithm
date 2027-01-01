# Nonuniform time-skew descent: nine-shift block role switches

2027-01-01; Serotine researcher 1128. Distinct from the fixed 11-multiplier lane.
Status: exact paper algebra, finite executable corroboration, uncompiled Lean draft. No closed selector or decimal Lychrel existence proof.

## 1. Weighted unequal-clock selector

Let F(n)=n+rev(n), with actual integer reversal (leading zeros of reversed integer discarded), and P(n) the original palindrome predicate. Suppose C is nonempty and r:C->Nat. For each x in C find y in C and nonnegative integers a,b satisfying
- F^b(x)=F^a(y);
- F^i(x) is nonpalindromic for 0<=i<b;
- a+r(y)<b+r(x).

Then every x in C is Lychrel. Proof by strong induction on k+r(x): if k<b, use the safe prefix; otherwise F^k(x)=F^(a+k-b)(y), with strictly smaller index plus rank. This permits zero or negative clock skew on some edges when compensated by the rank; no uniform multiplier, clock, or width is assumed. The common image need not be independently proved safe: the induction proves it using y. If using first-hit time instead, safe prefixes of both representatives are needed for the exact equality h(x)-h(y)=b-a. The direction is from the longer prefix to the shorter prefix when b>a. The proof includes the starting numeral and therefore excludes zero automatically.

## 2. Decimal scaling identity and exact obstruction

Define C9={n>0: rev(F(n))=9n}. Then F^2(n)=10n+rev(n)=F(10n). If n and F(n) are safe, this is a 2-to-1 coalescence. The target 10n is not in C9 because a positive integer's reversal never ends in zero. More generally F^2(n)=F(10^j n), j>=1, implies rev(F(n))=(10^j-1)n, and only j=1 is possible. For width d and leading digit H of n, F(n)<2*10^d and has width at most d+1. For j>=3 the right side exceeds 10^(d+1). For j=2, if F(n) has width at most d the right side exceeds 10^d. Otherwise F(n) starts 1, so n ends 9 by the units equation; F(n) ends H-1 and rev(F(n))<H*10^d, whereas 99n>=9.9H*10^d. Contradiction.

## 3. Arbitrary nonuniform payload: exact 3-to-1 macro

Set B=10000. Write [prefix | blocks | suffix] as literal decimal concatenation with each block padded to exactly four digits. Choose any nonempty palindromic finite list A=(a_1,...,a_k), a_i in {5,6,7,8}. Define block tables:

| a | b | f | g | h | d |
|---|---|---|---|---|---|
|5|5490|1494|6435|1782|2079|
|6|6390|1575|7326|3564|4059|
|7|7290|1656|8217|5346|6039|
|8|8190|1737|9108|7128|8019|

N(A)=[90 | b(A) | 9], M(A)=[99 | d(A) | 99].
Exact actual clock rows:
F(N)=[18 | f(A) | 18];
F^2(N)=[99 | g(A) | 99];
F^3(N)=[199 | h(A) | 98]=F(M).

Proof: b=900a+990, rev4(b)=990-9a; palindromic A means reverse block order restores A. In B-polynomial notation N=900 B^k+10 sum b_i B^(k-i)+9 and rev(N)=900 B^k+100 sum rev4(b_i)B^(k-i)+9. Therefore F(N)=1800 B^k+100 sum f_i B^(k-i)+18 where f=81a+1089. The table gives rev4(f)=9b/10, hence rev(F(N))=9N. Adding gives g=f+9b/10=891a+1980. Each g+rev4(g)=9999+h, h=1782(a-4), with carry 1 from the terminal 99+99 and through every block. The leading 99+99+1=199. Similarly d=D0(9-D)9 for D=2a-8, so d+rev4(d)=9999+891D, proving F(M)=same target. Finally 1000 rev4(h)-900 d=999900=100(B-1) for every row, so summing the geometric telescoping identity proves rev(F(M))=9M, including the asymmetric 199/98 caps. Thus N,M in C9 for EVERY such palindromic payload, with true widths 4k+3 and 4k+4 respectively. N,F(N),F^2(N),M,F(M) are all nonpalindromic: the caps or the differing first block versus its own reversal establish this (A is palindromic). If finite, h(N)=h(M)+2.

## 4. Second role: exact carry defect and two uniform renewals

Restrict D_i=2a_i-8 to {6,8}, still a palindromic list; arbitrary mixtures allowed. Put E_i=D_i+D_(i+1)-10 (2,4,6). A bracket below means literal concatenation with the two-digit chunks padded.
Define X(6)=76, X(8)=32; H(6)=56,H(8)=78; Z(6)=65,Z(8)=87.
Actual F^2(M) in base-100 chunks is
[10, 89+D_1, 109-2D_1, E_1, 109-2D_2, E_2, ..., 109-2D_k, D_k, 89].
Derive it from F^2(M)=F(M)+9M=100[1090 B^k+sum (9801D_i+891)B^(k-i)+9]+89. In each block the carry from 9801D+891 is D-1 and its remainder is 9697 or 9299. The base-100 addition to its low chunk generates exactly E_i, or D_k at the end.

Let T=F^3(M)=F^5(N). Adding F^2(M) to its genuine reversal yields
[109 | H(D_1), X(D_1), 11E_1+1, X(D_2), ..., 11E_(k-1)+1, X(D_k), Z(D_k), 90].
The initial 109 is three digits; all later chunks are two digits. This is a genuine overflow and ends in zero. Derive by adding mirrored base-100 chunks: 97+79=176 or 93+39=132 produces the carry into each E chunk; E+rev2(E)+1=11E+1. At the low cap D+rev2(89+D) gives Z(D), and 89+01=90. The high cap produces 109 and H(D).

The only possible C9 representative p with F(p)=T is P=rev(T)/9. It is always integral and has the exact literal form
[10D_1 | w_1,...,w_k | 989], where the initial 10D_1 denotes three digits, and
w_i=1979D_i+D_(i+1)-8910 (i<k), w_k=1979D_k-8901.
Indeed the four internal block types are 2970,2972,6928,6930 and terminal 2973 or 6931. Multiplying P by 9 from the right gives terminal 901 and carry 8; the internal blocks of the product are 6732,6754,2354,2376 according to (D_i,D_(i+1)), and terminal block 6765 or 2387. Product carries are 2 for D=6 and 6 for D=8, giving the prefix 956 or 978. This is exactly the true reversal of T, whose leading zero is dropped.

The exact, nonnegative defect is
F(P)-T = 9900000 * sum_(2<=i<=k, D_(i-1)=6, D_i=8) B^(k-i).
Proof: put A6=2970,A8=6930, delta_i=D_(i+1)-D_i and delta_k=9-D_k. Then w_i=A(D_i)+delta_i. The reversal of a four-digit block is rev4(A(D))+1000 delta except for D=8,delta=-2, where it is 9900 larger (rev4(6928)=8296, rev4(6930)=396). Palindromic D sends this exceptional reversal exactly to positions i with previous D=6 and current D=8. All other raw block sums agree with T, including terminal carry 1 from 989+rev3(10D_1)=990+100D_1. More explicitly, T's normalized block i has leading digit D_1 for i=1 and E_(i-1)+1 otherwise, middle pair X(D_i), and last digit E_i for i<k and D_k otherwise. The uniform baseline raw block sum A(D)+rev4(A(D)) is 3762 or 7326; its shifts match these normalized blocks with the boundary modifications above. Every exceptional reversed block adds 9900 in that base-B position, shifted by the 3-digit suffix. Summing gives the displayed exact difference; no cancellation is possible.

Consequently the second 3-to-1 C9 role switch M->P is valid iff D is constant, because a palindromic binary list with no 6->8 transition is constant. For uniform D=6 or 8 and ANY k>=1, F^3(M)=F(P), and P,F(M),F^2(M),F(P) are safe by leading/trailing digit comparison (P starts1 ends9, F^2(M) starts1 ends9, T starts1 ends0). Thus the two macros imply h(N)=h(P)+4 for hypothetical finite first-hit times. This is an exact family of multi-role chains, NOT all-time renewal. For example a=8,k=1 hits a palindrome after 8 physical steps from N. A nonuniform payload cannot close by insisting P be a C9 member at this exact clock, but the explicit carry-defect sum gives a possible signed-debt state for a different selector. Do not present a finite chain as existence.

## 5. Independent exploratory computations and next obligation

Exact folded carry generator for C9 assumes a genuine growth row: addition and multiplication-by-nine carry pairs plus the one-column offset due to overflow. C9 must grow: if F(n) retains width d, 9n<10^d forces head of n=1; rev(F(n)) starts9, so n ends8, F(n) starts2 (units of 9n) but n+rev(n) >=9*10^(d-1), contradiction. At growth n ends9. Use actual center tests. Local Python enumeration: 7079 C9 numerals of width <=10, brute agreement through width6. Reachable folded states 1140, edges 8400; 732 live states in one SCC. A sampled search over 5000 short-cycle lasso families at exponent 8 through 150 actual clocks found no same-template positive-exponent return; 58 had one C9 return and two had two. This is a bounded search, not an exclusion theorem.

Next: enlarge class from C9 to C9 with a signed carry-debt payload, exploit the exact positive defect in Section 4 to choose digit-valid same-next representatives of T. Seek a variable-clock weighted selector returning from P/debt states to N/M with a rank gain. Do not repeat finite uniform lasso scans. A complete proof must instantiate nonempty C and all-time selector inequalities, exact physical carries/center and safety. The companion Lean draft only formalizes the abstract conditional criterion and is not kernel-checked here.
