# Two-clock GF-compatible residue aliases in a long nine stock

This supplement to the constructive residue selector has an actual additional growth predecessor. It does not assert regeneration or existence. The even endpoint in fact reaches a palindrome two clocks later.

Let a folded ordinary raw pair sum be q, and write c for the doubled middle digit (absent at even width). Choose stock length k and fill a tape of length k with independent five-cell blocks GA=(4,9,9,14,9) or GB=(9,4,9,14,9), and intervening ordinary 9 loops. Use the original growth source
[11,9] ++ tape, c=6 (odd), or [11,9] ++ tape ++ [6] (even).
The two exact original clocks are G,F:
* G gives [2,1] ++ A/B/9 tape ++ [16], even in the first case or odd c=12 in the second, where A=(14,14,9,4,4) and B=(9,14,14,4,4).
* F gives [4,3] ++ 9^k ++ [13], even or odd c=6 respectively.

All three literal rows are nonpalindromic: their raw folds contain an odd ordinary pair sum, respectively 11,1,3. Thus safety does not require a simulation or arbitrary digit splitting. The executable checks the literal decimal integers in addition to these algebraic assertions.

Physical seam proof: in G use l=1,h=0 and pending beta=10 at both ends of each GA/GB block. The ordinary G output is alpha_i+beta_prev, where alpha=q-10*l_next+h and beta=q-10*h+l_next. The head [11,9] emits [2,1] and establishes this seam. The terminal odd source uses c=6,l=1,h=0, so the extra ordinary output is c-9h+beta=16; the even source appends q6 with matched00 center and emits16 plus doubled center12. In F each A/B block has cut l=0,h=1 at both ends, the exact emitted low digits differ by (5,-1,5,0,0), and every output pair sum is9. Head and terminal calculations are as displayed. No arbitrary hidden carry is assumed.

The final numerical aliases all share the same literal next value, because their raw folds coincide. Switching a block at ordinary index i changes the numerical result by 495 v_i with v_i=10^i-10^(L-3-i), where L is its final true width. The prior residue-selector proof applies unchanged: v_(i+1)-10v_i=99*10^(L-4-i); insert 110 independent gadgets per residue modulo r=rank, using at most 1000r positions. Let M=10^r-1 and g=99 for odd L and even r, 9 otherwise. Every residue in the coset baseline+gcd(M,495g)Z is attained. The previous construction's uniform coefficient shift and <=10 compatibility correction give actual toggle counts 0..109. Both G and F predecessors are genuine, and the final same-next alias is exact.

Scope: only two physical clocks (three nonpalindromic rows). At even endpoint, the next F gives all-low [8,7]9^k[7], so its following output is palindrome. At odd c6, two further F clocks instead give [8,7]9^k[6],c14 then [16,14]18^k[13],c8, a giant18 finite stock entry, not an all-time recurrence. No bounded-root cover is established.

Checker: gf-residue-selector.cjs, exact blob 9dbd92d5c5d102279bd4d44c204542044acfaf66. Independent root replay: 66 cases, 2 compatibility-correction cases, stock up to22000, both parities, actual G/F and common next all passed.
