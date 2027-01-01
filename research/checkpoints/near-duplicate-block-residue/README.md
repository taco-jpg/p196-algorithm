# Small signed half-block residues: all-clock obstruction

Status: mathematical proof in prose, not a Lean kernel certificate or an existence proof. This excludes all-clock near duplication, not sampled variable-time returns permitting large excursions. The cited packet 0cc8017013a0b832ea30c3f3e7da3c91477fd4ce was unavailable through the commit endpoint, so the proof is independent.

## Exact arithmetic

Use original T(n)=n+reverse10(n). For B=10^m, write even n=BA+C, odd n=10BA+Bd+C with true center d, B/10<=A<B, 0<=C<B. R=R_m is reversal of exactly m digits, E=C-A, r=R(C)-R(A), x=A+R(C), y=C+R(A). These block formulas include terminal zeros without introducing any virtual leading digit into T.

Flat: t=floor(y/B), h=t at even length, h=floor((2d+t)/10) at odd length. Output halves x+h,y-tB, odd center (2d+t) mod 10. Thus E'=E-r-tB-h (1).

Odd-to-even growth: h=floor(d/5), A'=x+h, C'=2(d mod 5)B+y, since 0<=y<2B. Growth iff A'>=B. Thus E'=2(d mod 5)B+E-r-h (2).

Even-to-odd growth: t=floor(y/B), U=floor((x+t)/10), d'=(x+t) mod 10, V=y-tB; the actual result is 10BU+Bd'+V. Growth iff x+t>=B. When A=C, growth forces t=1, and with e=V-U we have 9U=B+e+1-d' (3).

## Carry-chain rigidity lemma

Fix k>=1, W=10^k, L=m-2k>=2, M=10^L, B=W^2 M. Suppose 0<|E|<W and dist(r,B Z)<W. After exchanging A,C if necessary, assume E>0. Then only:

* ordinary: E=11*10^i, r=11*10^j;
* wrapped: E=1, r=-B+11*10^j.

Here i,j are nonnegative, displayed small powers <W, and the central L digits of A are all 9 and of C all 0.

Proof: write A=WM a+W b+c and C=WM a'+W b'+c' with a,a',c,c' in [0,W), b,b' in [0,M). The forward quotient difference floor(C/W)-floor(A/W) is 0 or 1; zero makes r a multiple of WM, and distance <W to B Z would force r=0 (since |r|<B), contradicting injective fixed-width reversal. Thus b'=b+1 mod M. Choose delta in (-W,W) congruent to r modulo B; it is nonzero. The reversed upper quotient difference modulo WM is 0 or sign(delta). Zero forces the reversed upper quotients equal, and E a multiple of WM, impossible. Thus R_L(b')-R_L(b) is sign(delta) modulo M.

If b<M-1 has s trailing nines, R_L(b+1)-R_L(b)=-M+11*10^(L-s-1). Modulo M this is neither +1 nor -1, because L>=2 (the nonzero residue is 11 or divisible by 10). So b=M-1,b'=0, sign(delta)=+1. The forward quotient increment forces a'=a+1<W. The reversed quotient increment modulo WM forces R_k(c')=R_k(c)+1 modulo W. If this increment does not wrap, the same increment formula gives E=W+c'-c=11*10^i and r=W+R_k(a+1)-R_k(a)=11*10^j. If it wraps, c=W-1,c'=0, E=1 and r=-B+W+R_k(a+1)-R_k(a)=-B+11*10^j. This proves the lemma, with both signs recovered by swapping.

## All-clock theorem

Let K(m)>=0. Assume for all sufficiently large m there is k>=1 with m>=2k+2 and W=10^k>2 max(K(m),K(m+1))+10. This includes every fixed polynomial in m and K(m)=o(10^(m/2)). No positive infinite palindrome-avoiding decimal T-orbit can have |E|<=K(m) at every sufficiently late state, using the equal-width halves and actual odd center. Each such orbit must leave the band infinitely often. No growth calendar is fixed.

Proof: restrict to the hypothesized tail of close states with the width condition. Since T(n)>n for n>0, length is unbounded, and each step grows by at most one digit.

Flat: (1) gives |r+tB|<W. E=0 forces r=t=0, E'=-h. For E!=0 and t=0 the lemma gives E=sigma*11*10^i,r=sigma*11*10^j, E'=sigma*11*(10^i-10^j)-h. For t=1 the wrapped case forces E=1,r=-B+11*10^j, E'=1-11*10^j-h. Hence nonzero close flat inputs have residues 1,2,7 modulo 9. Nonzero unwrapped flat outputs have residues 0 or 8 modulo 9, so cannot start another close flat. A wrapped output has residue 8 if h=0 or is a negative 11 power if h=1; the latter can only start an unwrapped close flat. E=0,h=1 gives -1, also inadmissible as a close flat input. Consequently three consecutive close flat steps force E=0 after the second, including when E starts zero.

Odd-to-even growth: (2) excludes d mod 5>=1 because E'>=2B-K(m)-(B-1)-1=B-K(m)>K(m+1). Therefore d=0 or 5, E'=E-r-h, |r|<W. Nonzero inputs must be signed 11 powers with opposite extreme middle runs. Since r=E mod 9, E'=-h mod 9, so nonzero such outputs cannot start a close even flat. In particular E=-1 at odd length can start neither a close flat nor a close growth.

Even exact duplication: close flats from E=0 preserve E=0. Eventually an even-to-odd growth occurs. Equation (3) with repunit P=(B-1)/9 gives U-P=(e+2-d')/9 and V=U+e. If e=0 then d'=2, U=V=P and the odd output is a palindrome. Otherwise both U,V are within W of P (use the stated K bound), and their central L digits, interpreted as numbers, differ by at most 1 from the middle repunit (M-1)/9. Neither can be all 0 or all 9 when L>=2. Yet the next close step, odd flat or odd growth, requires a nonzero input to satisfy the rigidity lemma and have opposite extreme middle runs. Contradiction. Thus the supposed tail cannot contain an even exact duplicate.

Forced growth pair: eventually an odd-to-even growth occurs. Its even result is not an exact duplicate and has residue 0 or 8 modulo 9; it must grow next, not take a flat. Every growth output starts with 1. For an input starting 1, growth requires last digit 8 or 9. If the first even growth output ends 8, the next growth ends 9, and a further growth is forced (outer digit sum 10), ending 0 at even length. That state is an odd-to-even growth output forced to take a flat (outer sum 1), impossible by the preceding arguments. Thus the first even output ends 9 and the next growth produces an odd state beginning 1 and ending 0.

From outer sum s=1 at least three flat steps are forced: if s<=8, the step is flat and the next outer sum is 2s+c with c=0 or 1; the next two sums are at most 3 and 7. The flat argument forces E=0 after the second flat. The third yields E'=0 or -1, but -1 bars every further close step at odd length. Thus E'=0, t=h=0, and the new center digit is even. Subsequent close odd flats preserve E=0 and double the center without overflow, since -1 would again bar continuation. Eventually odd-to-even growth occurs; its center must be 0 or 5 and is even, hence 0. Equation (2) gives even E'=0, contradicting the even-exact-duplication obstruction. QED.

## Scope and next constructive direction

This all-clock result does not exclude sampled returns with large intermediate residues, unequal weights, or exponential-sized residues. A variable-time renewal must allow excursions and prove their exact closure; no existence conclusion.

## Independent executable checks

Full carry-chain enumeration, padded widths (m,k):
- (4,1): 89,955 positive-difference pairs, 0 ordinary, 0 wrapped.
- (5,1): 899,955 pairs, 0 ordinary, 0 wrapped.
- (6,2): 98,995,050 pairs, 81 ordinary, 9 wrapped.

Separate exact unsigned-integer sampled-return scan: all seeds at even half widths m=2,3,4 with |E|<=m^2, stopping at a palindrome, length >18, or 40 steps. Count later nonpalindromic even-width states satisfying |E|<=m_new^2 at strictly increasing widths, at most one per width:
- m=2: 800 with zero returns.
- m=3: 16,814 zero, 241 one. Example 119125 -> 14251424 at t=5 (E=-1).
- m=4: 294,668 zero, 2,196 one. Example 10050989 -> 6625666256 at t=6 (E=0).

Finite checks are exploratory and not a substitute for the proof. No Lean toolchain was available in the execution environment; no claim of kernel verification.


## Quantitative excursion and polynomial-in-time corollaries

A polynomial bound in clock time is also excluded for the all-clock ansatz. If n has L digits and a nonzero terminal digit, reverse10(n)>=10^(L-1)>n/10, so T(n)>1.1n. If n ends in zero, T(n) ends in the original nonzero leading digit (no carry into units), and hence T(T(n))>1.1 T(n)>1.1n. Monotonicity gives T^2(n)>1.1n in either case. Thus for any fixed seed, clock time is O(decimal length), so a polynomial in clock time is bounded by a polynomial in half width.

For an explicit excursion scale, take K(m)=10^floor(m/2)/1000 and k=floor(m/2)-1 for sufficiently large m. Then m>=2k+2 and 2max(K(m),K(m+1))+10<10^k. Consequently any infinite positive palindrome-avoiding orbit has infinitely many clocks at which |C-A|>10^floor(m/2)/1000. This is a lower bound on necessary excursions, not a claim that a near-duplicate sampled return cannot later recover.
