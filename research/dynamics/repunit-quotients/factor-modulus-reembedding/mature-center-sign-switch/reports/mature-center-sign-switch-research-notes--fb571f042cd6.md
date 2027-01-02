# Mature center-switch: exact signed selectors, safe 3h→4h leap, and overlap barrier

2027-01-01, Serotine researcher 1113. PAPER DERIVATION + exact Python diagnostics, NOT Lean-checked. No Lychrel existence claim. Original operation Lychrel196.step = n + reverse10(n), source observed at lean/P196/Foundations/LychrelDigitSums.lean blob 8a865176625283648a8a20dd2411ed77670eb0a2. README and current state report unresolved. Issue #964–966 reads returned 404; novelty relative to their unavailable details not asserted.

## Exact factor selectors

For canonical width 2k or 2k+1, let q_i in [0,18] be exterior-to-interior reflected digit sums, q_0>0, d the actual center digit if present. Q=10^k, S=sum q_i*10^i, T=sum q_i*10^(k-1-i), t_i=q_i+q_(k-1-i). F(n)=QT+S (even) or 10QT+S+2dQ (odd). S,T are positive and at most 2(Q−1); S−T is divisible by 9.

Reflection injectivity: distinct symmetric coefficient words of fixed length with coefficients in [0,36] cannot evaluate to the same integer in base ten. For their difference e, the least and greatest nonzero indices l,r reflect; the low coefficient e_l must be a nonzero multiple of 10 and thus |e_r|>=10, while all lower contributions have absolute sum <4*10^r. The same argument works for antisymmetric differences of bounded coefficients. Thus S=T iff q is PAL; full symmetric raw coefficient evaluation is also injective at fixed source width.

Even selectors: Q+1 divides F(n) iff S=T (the only other possible residual multiples ±(Q+1) violate mod 9); Q−1 divides F(n) iff t_i=9a constant, a=1,2,3,4, by comparing symmetric t against the constant word.

Odd selectors: 10Q+1 divides F(n) iff d=0 and q is PAL. Residual S−T+2dQ is between −(10Q+1) and 2(10Q+1); equality to 0 forces d=0,S=T, equality to 10Q+1 forces d=5,S−T=1, impossible mod9.

10Q−1 divides F(n) iff:
* d=9, t_i=18 constant; quotient T+2.
* d=4, k≡3 mod4, t_i=19,8,19,8,...,19; quotient T+1.
Indeed S+T+2dQ is positive and below 3(10Q−1); equality to one or two times the modulus forces respectively S+T=2Q−1,d=4 or S+T=2Q−2,d=9. The former cannot have even k (mod11). For odd k, the alternating symmetric word 19,8,...,19 evaluates to 2Q−1. Its true middle must be even, forcing k≡3 mod4. Uniqueness in both cases follows by symmetric coefficient injectivity. Mature n divisible11 has n mod11=S+(-1)^k d; folded-PAL even k forces d=0, odd k forces S≡d mod11.

## First true plus-block overflow

For P=10^j and 0<B<P, N=B(P+1) repeats B separated by zero padding. R(N)=R(B)(P+1), F(N)=F(B)(P+1); N pal iff B pal. At first overflow C=F(B)=P+u, 0<=u<=P−2, N'=C(P+1) has canonical word 1 | padded_j(u+1) | padded_j(u). Let y_i be the low-to-high digits of u. If y_0<=8 then d=y_0+1, q_0=d, q_i=y_i+y_(j−i) for 1<=i<j. If y_0=9 then the original outer B sum is 9 with high incoming carry 1, y_(j−1)=0, d=0, q_0=10, q_(j−1)<=9 (j>=2). Thus the next adjacent plus factor 10P+1 is impossible. For y_0<=8, the symmetry q_i=q_(j−i) implies PAL reentry has q=d constant. The adjacent minus selector d=9 implies q=9 constant (hence odd j for mature n). The d=4 case would force q_1=q_(j−1)=15 and q_1+q_2=8, impossible. Larger rank jumps are not excluded.

If y_0<=8, exact padded reversal of 1|u+1|u gives
R(N')=(P+1)(10 R_j(u)+1),
F(N')=(P+1)(P+u+10 R_j(u)+1).
This is literal overlap arithmetic.

## Explicit safe all-even-h rank leap

For every even h>=2 set A=10^h, Q=A^3, P=A^4, J=10^(h/2)−1,
B=(A−1)A²+JA+(A−1), X=B(Q+1), u=Q−A²+A−2.
B has blocks 9^h | 0^(h/2)9^(h/2) | 9^h. Its middle block plus padded reversal equals A−1; B is nonpal. Hence F(B)=Q+u and F(X)=(Q+1)(Q+u), a true odd-width row with exterior 1/8. Here u has blocks (A−1),0,(A−2), so R_(3h)(u)=(9A/10−1)A²+(A−1). Substituting into the exact overlap identity yields
F²(X)=(Q+1)*11(A−1)(A²+1)
      =11(A²−A+1)(P−1)=Y.
Thus a real plus-to-minus rank increase 3h→4h, not a fictitious carry or same-next reembedding. Example h=2: 990999990999→1990099990098→10891099891089. All three are nonpalindromes (target safety below). No return is proved.

## Variable-duration safe minus sector through first overlap

p=4h, P=10^p, Y=(P−1)(H+1), H=11(A²−A+1)−1. Initially 0<H<P and H≡10 mod99. For any positive H<P with b canonical digits, N=(P−1)(H+1) has word H | 9^(p−b) | comp_b(H). Therefore R(N)=(P−1)(10^b−R(H)), and exact physical quotient update H'=10^b+H−R(H). N pal iff H+R(H)=10^b−1, forcing H≡0 mod9; but H'≡1 mod9 and initial H≡1. For even b, H'≡1+2H mod11, and for odd b H'≡−1; H≡−1 mod11 is invariant. Thus H≡10 mod99 throughout disjoint evolution and at its first overlap. Strict growth ensures exit; b can grow by at most one per clock, so at least 2h−1 clocks are required.

At first overlap H=P+V, 0<=V<P, V≡9 mod99, so V>0. The true integer is 1|padded_p(V−1)|comp_p(V). Palindromicity would force units V=8 (last digit 1), so no higher subtraction borrow, and v_i+v_(p−i)=9 for 1<=i<p. At i=p/2 impossible. Thus safety includes first overlap, with no fixed clock length.

More general one-digit overlap, p multiple4, H=KP+V≡10 mod99, 1<=K<=9, 0<=V<P: N pal iff V<K and K+V=10. For V>=K, canonical word K|V−K|comp(V); palindrome forces v_0=9−K. No higher borrow contradicts the p/2 reflection. If higher borrow, let t be first nonzero higher V digit. At p/2 reflection forces t>=p/2, and t>p/2 contradicts the equation at t. At t=p/2, v_t=5, all other higher digits zero, giving H≡14 mod99, contradiction. For V<K, canonical word (K−1)|P+V−K|comp(V), with K=1,V=0 ruled out by residue; all noncentral pairs agree iff K+V=10. These terminal traps prevent a residue-only all-time claim.

## Disjoint-minus obstruction to same-width plus coalescence

In N=H|9^(p−b)|comp(H), first b folded sums U are antireflected: U_i+U_(b−1−i)=18. Odd physical width has center9, excluding a same-width nonoverlapping plus representative (center0). Even width 2k=p+b, g=k−b, folded word q=U++18^g. Positive zero-gap length in a plus representative would require trailing folded zeros, impossible if g>0. For an equal-block plus representative q must be PAL. Combining with antireflection yields q_(i+g)=18−q_i; if g>0, backward induction from last g entries 18 forces every coefficient 0 or18, so actual N itself pal. If g=0, q PAL implies q=9^b and next is pal. If g=0 and a plus representative has positive zero gap, q=p'++0^a with p' PAL. Antireflection and prefix reflection give q_(i+a)=18−q_i, forcing extremes by backward induction, again actual N pal. Thus no safe same-width nonoverlapping plus reembedding in the disjoint minus phase. Fixed-width raw evaluation injectivity binds the actual source and representative. This does NOT exclude adjacent-width aliases, overlapped plus representatives or overlap-exit renewal.

## Diagnostics (not proofs)

Exact Python integer execution:
- all folded q_0>0, k<=4, all centers: 130,320 even and 1,303,200 odd selector rows passed;
- one-digit overlap p=4: 909 residue-compatible rows, exactly four palindrome traps, classification passed;
- all even h=2..40: exact two-clock bridge and disjoint-to-first-overlap checks; 250 original clocks from first overlap showed no palindrome and no literal divisor 10^r±1 for r>4h (not a coalescent search);
- h=42,60,80,100,200 also checked through first overlap, durations 198,276,370,466,943 minus clocks.
Lean 4.19 is unavailable in this runtime. No new compiled or accepted endpoint. Remaining obligation: an overlap-exit map to renewed stock or independent invariant through factor loss, not additional bounded prefix checking. Unbounded safe-prefix duration over a varying finite seed family does not imply any single seed survives forever.
