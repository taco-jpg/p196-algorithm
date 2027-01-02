# Arbitrary trailing-rank swap for the a87even nine-stock mouth

Let (j\ge1), (X=10^4), and use concatenation notation
[
P_j=(8712)^j\,873378\,(2178)^j.
]
Equivalently its palindrome half is (87(1287)^j3), mirrored whole. Then (N_j=100P_j) has exactly the ordinary folded raw word
`[8,7] 9^(4j) [11,10]`, even, with no central singleton. This is the existing a87even role (G from the long a17 source; also the eighth clock of the D7 relay). The identity follows by adjacent lag-two pal digit sums: initial8,7; then repeating p digits1,2,8,7 gives raw9; final integrated digits3,3 give raw11,10 and the true P center matches. The full width is (8j+8).

Write (R_d(X)=1+X+\cdots+X^{d-1}). Expansion of the displayed concatenation, using (873378=100(8712)+2178), gives
[
 P_j=R_{j+1}(X)(871200 X^j+2178).
]
For every (s\ge1) with (2s\mid j+1), put (v=(j+1)/(2s)) and
[
 C=R_s(X) R_v(X^{2s}),\qquad
 Q=C(871200 X^j+2178).
]
The finite geometric identities imply (P_j=(1+X^s)Q).

Both (Q) and (101Q) are literal palindromes. To verify this without extrapolation, (C) is a symmetric base-(X) 0/1 tape (runs of (s) ones separated by (s) zeros). Multiplying by the palindrome (871200 X^j+2178) is carry-free: in the low region the nonzero four-digit blocks are2178; the upper multiplier (871200=87X+1200) gives four-digit blocks0087,1287,1200 and zero only, from consecutive tape bits. The upper/lower regions are disjoint. All digitwise convolution coefficients are valid decimal digits, and reflection symmetry follows from the two palindromic factors. The shift by two digits and sum giving (101Q) is also carry-free. In the low region the two-digit pairs21/78 add to99, and in the upper region pairs12/87 add to99; zero blocks and the 1200/2178 boundary cause no overflow. The convolution is symmetric, so (101Q) is palindromic.

Consequently two positive nonpalindromic literal sources
[
   N_j=100P_j,\qquad M_{j,s}=X^s(101Q)
]
have exactly the same actual next integer:
[
 f(N_j)=101P_j=101(1+X^s)Q=f(M_{j,s}).
]
Both start with8 and end with zeros. Their decimal widths are equal (the factor swap does not change the total factor degree). The admissible trailing rank (4s) is unbounded as j increases. For the special j=2t+1,s=1, (Q=(87120000)^t 8712002178(00002178)^t) and (101Q=(87991200)^t879912219978(00219978)^t).

## Actual next factor

The full raw word of (N_j) has its only high region at [11,10,10,11], followed by the long nine wire. The reflected carry integer is (10R_{4j+4}(10)). Thus the second genuine actual iterate is
[
f^2(N_j)=202P_j-110(10^{4j+4}-1)
 =R_{j+1}(X)(175982400 X^j-659934).
]
This is the known a7odd role, not a new infinite recurrence. Its raw center is4. It does not admit any positive literal palindrome lag: q1=13 excludes lag≥2 and lag1 requires p2=−1.

The rank swap is an exact same-width coalescence, not yet an unbounded undirected component because no link between different (j) has been established. It opens an explicit large-rank palindromic source family attached to the known sparse and nonuniform ancestry relays.

`check.js` independently verifies all j≤30 and 45 admissible divisor pairs using original BigInt reversal/addition. The all-parameter assertions follow from the above concatenation/finite geometric identities and carry-free digit proof, rather than the finite sanity cases.

## Static parity alignment of the other rank-s representatives

The independently derived (X5/X1) rank-s Pal5/Pal1 bridge (peer's high-tail lane) gives reconstructions of the existing high-tail mouth, not a second parameter translation. With (C_s=11(10^s-1)=10\,9^{s-2}\,89), let the palindrome factors be
[
X5(s,g-1)=10^sigl((5C_s)\,0^{g-1}\,(5C_s)\bigr),\qquad
X1(s,g)=10^s\bigl(C_s\,0^g\,\operatorname{rev}(C_s)\bigr),
]
where the parenthesized strings indicate concatenation, and (5C_s=54\,9^{s-2}\,45) is multiplication by5. Direct full folded column sums give:

- g=s−4: X5 odd `[5,4]9^(2s−5)[14,13]`, center18 (old a5HTO v0); X1 even `[1,0]9^(2s−4)[18,17]` (old HTGE v0).
- g=s−3: X5 even `[5,4]9^(2s−4)[14,13]` (old a5HTE v0); X1 odd `[1,0]9^(2s−3)[18]`, center16 (old T4G).

The old phase joins and the rank swaps above should not be counted as two independent stock translations. In particular, all displayed exact same-next factor swaps preserve physical width, even when the trailing rank grows.

Independent exact replay of checker blob `580ac08145ec5f2fbc73b058b33d197d185c094d`: 45 literal divisor pairs passed.
