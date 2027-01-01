# Exact earlier auxiliary genealogy of erased-palindrome rank contact

Let F be ordinary reverse-add, Q=10^r and D the disjoint minus-factor coefficient (n=(Q-1)(D+1)). When D<Q, its genuine width d gives the exact coefficient map Phi(D)=10^d+D-rev(D), as already known from the disjoint factor identity. The constructions here lead to the independently verified erased-pal-T rank+1 alias, not an all-time recurrence. They provide actual earlier disjoint ancestry at a smaller **coefficient width**, not a recursive descent of the complete seed's original rank.

## 1. No-borrow retained overlap inverse

Write an overlap coefficient as C=AQ+B with 1<=A<=9, B>A, D=B-1=10X+d (0<=d<=9), X padded to r-1 digits. Suppose d>=A, so subtracting A from D uses no borrow. Reversing the literal split n=A|D-A|comp_r(D) gives

    F(n)=(Q-1) C',
    C'=(A+10-d)Q+10(X-R_(r-1)(X))+(d+1-A).

If X-RX<0 put beta=-1, otherwise beta=0. Its normalized leading cap coefficient is A'=A+10-d+beta, and the new Dlow units are d'=d-A. For the erased-pal target C'=uQ+10T+u, v units=u, matching u with d+1-A forces 2(d-A)=9+beta. Thus beta=-1, d-A=4, u=5, T=10^(r-1)+X-RX. A padded palindrome T of this form cannot end zero: the signed anti-skew difference X-RX would have matching vanishing outer coefficients, so T would be close to 10^(r-1) with a nonzero leading digit. Hence j=1 for this route.

If a preceding overlap step was also no-borrow, write z=d-A>=0. For another no-borrow step, z'=2z-10-beta. Starting from a first disjoint overlap A=1, z<=8. Backwards from z'=4 the only predecessor is7 (beta=0), then8 (beta=-1), then9 impossible. Thus the three possible signed modular reverse-subtract histories from first overlap to erased-pal T are

    initial E units5:  (negative)
    initial E units8:  (nonnegative, negative)
    initial E units9:  (negative, nonnegative, negative).

In each case the first overlap is D_full=Q+E where E=D0-R_r(D0)>0 for an actual disjoint predecessor coefficient D0. Put X=E div10. Each subsequent signed difference X-R_(r-1)(X) is normalized modulo 10^(r-1). These formulas include actual head choices because the literal source and factor-preserving reversal identity are used, not arbitrary selected G/F clocks.

The first and third cases have scalable literal families; the second has no path in the exact inverse product below. For the first take E=5(10^(r-1)-1), r>=3. Then X=5·10^(r-2)-1, RX=10^(r-1)-6, and T=5·10^(r-2)+5. For the third take E=15·10^(r-2)-51, r>=5; with P=10^(r-3), X0=15P-6, RX0=50P-59, X1=65P+53, RX1=35P+56, X2=30P-3, RX2=80P-8, X3=50P+5. Thus the same erased T=5·10^(r-2)+5 is produced. These are the same known sparse rank+1 target but distinct actual genealogies.

## 2. Earlier actual Phi ancestry of the two scalable families

The signed anti-skew coefficients of D-RD are unique: an outer coefficient difference between two realizations is a multiple of ten by the units congruence; if nonzero its top mirrored coefficient has magnitude at least ten and dominates the entire possible inner offset. Strip and repeat. Thus E5 above forces outer skew 5 and a palindromic interior, while E9 forces outer skew1, next inner skew5 and then a palindromic interior.

For a same-width genuine Phi image D=a·10^(r-1)+10X+b <10^r, its negative skew D-10^r has units b. The previous coefficient's outer signed difference must be -b (if b=0 the corresponding difference is0). Stripping the mirrored outer mismatch leaves
    (a+b-10)·10^(r-2)+X
as the inner anti-skew. Its absolute value is strictly less than 10^(r-2), so a+b is9 or10; in these cases the interior X is respectively the normalized negative modular RS result or the nonnegative RS result. A width-dropping prior, in contrast, is possible only for target leading1; the remaining digits must be an actual positive anti-skew of the shorter width. These exact facts give the following complete small outer ancestry alternatives for our two specific E patterns, if a sufficiently deep earlier Phi history is sought.

For E5, same-width Phi source D0 must be 7|P|2, P padded pal. Its previous outer difference -2 requires, if previous is a just-grown source, 1|X|3 (initial skew units3 and negative RS). Otherwise the prior same-width outer sum10 forces 4|X|6. The next previous can be a just-grown 1|Y|7 (initial units7, positive then negative RS), or staying in width gives 2|Y|8; the earlier 1|Z|9 must have come from smaller width, giving units9 and positive,positive,negative RS. The exact inverse product admits only the middle case as a nonempty language.

For E9, same-width Phi source D0 must be 5|X|4, X outer skew5 with pal interior. X is itself a padded negative RS result, so the same outer sum rule forces X=7|P|2. A preceding just-grown 1|Y|5 allows units5 and one negative RS to that near-pal target. If not, the prior same-width sum10 gives 3|Y|7; earlier 1|Z|8 could just grow (units8, positive,negative RS), or have same-width ancestry from 1|W|9 just grown (units9, negative,positive,negative RS). Only the first case is nonempty.

### Explicit all-parameter productive earlier sources

For k>=0 let r=5+4k (first route). Write repeated strings as powers. Take
    D_old = 39 (09)^(2k) 00       [width r-1]
    E_old = D_old-rev(D_old) = 38 (18)^(2k) 07.
Let X=E_old div10. Positive modular RS yields Y=2 9^(r-4) 7. Negative RS then yields P=5 0^(r-4) 5 (width r-2). For the same rank Q=10^r, the three successive actual disjoint Phi coefficients are
    1|X|7, 4|Y|6, 7|P|2.
The last D0 has skew E5. It now takes three more actual original reverse-add clocks to the erased-pal common next of the rank+1 canonical target.

For k>=0 let r=7+4k (third route). Take
    D_old = 522 (02)^(2k) 000      [width r-1]
    E_old = 521 (81)^(2k) 775.
With X=E_old div10, negative RS gives 7|P|2, where P=5 0^(r-6) 5 (width r-4). The two successive actual disjoint Phi coefficients are
    1|X|5, 5|7 P 2|4.
The last D0 has skew E9, leading to the same rank+1 common next after five more actual original clocks.

The string subtraction identities follow directly from the indicated alternating decimal borrow intervals; the displayed two repeats can also be obtained by repeating a single exact two-pair loop in the full inverse product. The checker verifies all formulas and true integers for independently varied k=0..40.

For either source, the initial **actual** integer is (Q-1)(D_old+1). Its complete actual common future is
    target = (10Q-1)(Q-1)/9,
    common = F(target) = 11 Q^2 - 11 Q/10.
The first route takes 6 actual clocks, the second 7. The target is a larger-rank literal factor, not the exact earlier source form.

### Actual safety

For the initial disjoint cap, the outer digit sums of D_old are respectively3 and5, so D_old+rev(D_old) cannot be its all-nine word; the disjoint n is not a palindrome. All subsequent disjoint Phi caps are 1 mod9, so their sum with their padded reversal cannot equal an all-nine word (2 mod9 rather than0). In the overlap history n=A | (Dlow-A) | comp_r(Dlow) with the no-borrow condition, its endpoints differ unless A+d=9. If they are equal, palindrome would require X+R_(r-1)X=10^(r-1)-1, impossible in our equal-head cases: initial d8 implies X≡1 mod9 since E≡0, a previous negative modular RS gives X≡1, and the final pal T has T≡1. The canonical target is nonpal (its disjoint cap D=1...10 is not complementary to its reverse), and common has leading1,last0. Thus every stated actual transition and endpoint is safe. This is not an assertion of safety after the common future.

## 3. Exact finite digit inverse product

A padded subtraction A-R(A) has independent decimal borrow bits at the forward low cut and reverse high cut. For a mirrored input pair (a,b) with delta=a-b, low raw delta-l yields emitted digit (delta-l) mod10 and outgoing borrow [delta<l]; high raw -delta-s uses the guessed inward high borrow s, and the computed outgoing borrow must match the already entered high-cut value. This is enumerated exactly. For the first actual skew E choose delta in -9..9 (each realizable by decimal digits). Its initial low/high borrows are 0/0 (positive subtraction), force first low emitted digit d0, and delta negative (so genuine leading digit possible). For each RS history prescribe the final high borrow 0 or1 and initial low borrow0.

The one-digit drop X0=E div10 is handled by delaying the previous high emission of E: at each next E ordinary pair, the current low emission and previous high emission form the next ordinary X0 pair. Compute all the successive RS output pairs with independent physical borrow fields. In the final target palindrome require equal digits on each pair and a nonzero first digit; in the near-pal target require first low/high 2/7 and all further pairs equal. For Eeven, X0 is odd with a genuine single center, each RS center subtraction delta=0 and outgoing equals incoming borrow; for Eodd, the E center delta=0 supplies the final low digit paired with the last delayed high emission of E and X0 is even. Terminal requires exact equality of each low/high borrow boundary. Thus the product covers arbitrary widths and both genuine parity centers, no finite-width scan.

The checker enumerates the finite reachable graphs, with arc counts and coaccessibility (states, arcs, terminal receipts, live-to-terminal states):
    erased first overlap, pal: signs1 units5 8/9/7/5; signs01 units8 2/0/0/0; signs101 units9 132/236/30/59.
    prior E5, pal: signs1 units3 2/0/0/0; signs01 units7 66/142/8/47; signs001 units9 2/0/0/0.
    prior E9, near: signs1 units5 26/68/8/26; signs01 units8 2/0/0/0; signs101 units9 7/5/0/0.
The two productive earlier genealogies above use actual cycles of the corresponding coaccessible graphs; no source cap width was selected by a horizon scan.

Reproduce: node erased-pal-prior-overlap.js . Expected 82 independent rank cases, 533 actual safe steps including 205 disjoint predecessor clocks. This packet is mathematical/computational, not Lean.

## Scope

The d5 immediate rank bridge is the previously known sparse N0=(15P-4)(10P-1) contact, with new actual inverse ancestry and a same-next canonical repunit representative. The d9 route gives another time-skew genealogy. Neither gives the needed recursive lower-rank selector: the rank+1 target has a different coefficient shape, and the earlier D_old forms have alternating skew payloads rather than the canonical sparse cap. Do not infer Lychrel existence.
