# Variable-age 11n coalescent renewal: scoped exclusion

This is an exclusion of one proposed construction, **not** a proof of the decimal Lychrel conjecture or its negation. All steps use original unpadded integer reversal (with zero-padding only inside exact per-column calculations).

## Proposed sufficient construction

Write f(n)=n+rev(n), g(n)=11n, and T(n)=n+rev(11n)/11. Reversal preserves divisibility by 11, so T is an integer and T(n)>n>0. The desired class C would be nonempty, T-closed, and each n in C would have an age a(n)>=1 such that f^a(n)=11n and its orbit has no palindrome through age a(n).

Then 11T(n)=f(11n)=f^(a(n)+1)(n). If T(n) is also in C, its own safe age a(T(n)) gives f^a(T(n))(T(n))=11T(n). For a finite first-hit time h, the nonnegative integer score h(n)−a(n) therefore decreases by one under T. This would force a genuine positive Lychrel seed. The result below proves that this particular C cannot exist; it does not reduce the general conjecture to it.

## Exact finite age and head-type gate

A step raises canonical decimal width by at most one. The multiplier 11 raises width by one or two, since n has width L and 10^L <= 11n < 10^(L+2). Hence any such elapsed path contains at most two growths. A flat clock (F) with outer raw sum q has next outer raw sum 2q+h, h in {0,1}; q>=1 and flat requires q+h<=9. Thus at most four consecutive F clocks occur, giving a<=3*4+2=14, uniformly over all widths.

For leading digit a, units b, q=a+b and possible inward carry h:
- F requires q+h<10 and produces outer digits (q+h,q).
- G requires q+h>=10 and produces (1,q mod10).

Enumerate those head paths of length <=14 with at most two growths. Use exact closed interval overapproximation of mantissas; target 11n must end b and have the selected final width. The provided head source uses integer fractions and comparisons. In original width L, scale x=10n/10^L and every successive actual number by the same factor. At cumulative growth G the state head a bounds that number in [a*10^G,(a+1)*10^G]; its reverse increment is in [b*10^G,(b+1)*10^G], including zero-leading reversed representations conservatively. Propagate feasible intervals max(x+constant,constant) to min(x+constant,constant), intersect each head interval, and demand final 11x. These closed intervals are necessary only, so their use cannot exclude any true path on the basis of a rounding approximation.

Likewise for T, its units are b+A mod10 where A is the final leading digit of 11n. Its original-width scaled value is in x+[b*10^G/11,(b+1)*10^G/11]. Check width scaling by 10^w for w=0,1,2; this contains every actual increasing T transition. The resulting 19 head-types have ages 2,3,4,6. Repeated removal of vertices without any outgoing live edge leaves 14 possible cofinal types.

## Three exact all-spatial-width feedback exclusions

On the 19-type directed graph, three specific vertices can be eliminated by exact original digit-and-carry selectors, not an arbitrary age scan.

1. Age3 P: start lead3,unit3; calendar FGF (010); intermediate heads 6/6 and 1/2; final 11n lead3,unit3. The exact selector has 11 reachable states and 22 arcs, no safe accepting terminal. Without safety there are six accepting terminal types: every one has sourceMismatch=0 and neither first nor third flat step has a high raw pair/center witness (e.g. palindrome303). No allowable safe P source.

2. Age4 A: lead2,unit3; FGFF (0100); heads 5/5,1/0,2/1, final3/3.
3. Age4 B: lead3,unit2; FGFF; heads 5/5,1/0,1/1, final3/2.

The combined exact selector has 29 states,45 arcs, zero safe accepting terminal (A3 states,B26 states).

The selectors process both reflected digit ends simultaneously. A local normalizer takes raw low/high coefficients x,y and inward low carry l, outward high carry h, computes low digit/carry, and tries exactly h' in {0,1} satisfying floor((y+h')/10)=h. This is the original decimal carry relation; no approximation is made. Each original F or G is composed in chronological order; after the middle G a pending high digit (initially the new leading1) aligns the grown row with the next pair. Independently normalize multiplication by 11 of the original n using coefficient convolution with adjacent original digits and true final width L+1, and require exact output digit equality at every column. For even or odd L, the code checks the appropriate actual central carry equality or real center digit, and the new extra ordinary pair when relevant. Every nonpal condition for an F phase with equal outer digits is enforced by existence of a genuine high ordinary raw pair or high true center; under F, an all-low source would produce a palindrome. The other stated phases have unequal endpoints. All input paths are finite words, and reachability until no new state gives all widths.

Delete these three verified types (vertices7,8,9 in the rational source). Iterative removal of vertices without a live successor leaves just types6 and17:
- first-F age2 head1/8 ->9/9 ->1/8 (target11n);
- first-G age2 head9/9 ->1/8 ->9/9 (target11n).
Any infinite T-chain of proposed C must alternate these two.

## Residual exact mixed age2 gate

Write K for the binary reversed carry integer from first reverse-add, with final carry included on G. Direct reversal of normalized symmetric raw sums gives f²(n) = 2(n+rev n)−99K after a first F, or 11(n+rev n)−99K after a first G. Thus the source first-F member of the residual pair has 2rev n−9n=99K. The first-G target must have rev n'=9K and hence all digits 0/9; writing n'=9B for a binary decimal word B, carry out after low column i equals bit b_i. This forces any transition b_i!=b_(i−1) to have new bit b_i equal to its mirrored bit. We only need first-G target ending9 with 11n' same-width relative to f(n') (the residual head type).

If n'=T(n), then f(11n)=11n'=f²(n'). The source widths of 11n and f(n') are both L+1; their same-next raw folded sums must coincide, or directly compare their required output digits. For n' binary B, the raw first-G-output sums are q_i=10(b_(L−1−i)+b_(i−1))−(b_i+b_(L−i)), using outside bit0 at ends. The exact residual mixed selector combines the signed first-F equation, multiplication11 normalization, the binary transition condition and this raw equality, with actual true center and no-growth final addition. It has only 3 states/2 arcs/no accepts. This is conclusive at all widths; both even and odd terminal computations are checked.

Hence the residual two-type cycle is impossible. This exhausts the variable-age 11n score-descent proposal, not other coalescent maps or arbitrary decimal orbits.

## Replay

Run `node verify.js` in this folder. It embeds the exact source bytes (their original Git blob SHA-1 is checked) and replays the finite head graph, three feedback selectors, unrestricted P selector and mixed residual selector. The independent root replay matched the exact 19→14 and deleted→2 rational graph results, 11/22 P and 29/45 age4 exclusions.

Immutable receipts:
- rational head graph: db8d198ac71ca1db1f3161d776dad63ffc25b013
- P safe: 7dd80771ab5f304e99d4cd6b32361ce6d384cf0f
- P unrestricted: 50c5b6035566cdac13075db5cf47e8361b70307e
- age4: 7ef43b91a93ca48e5dd4c428edb91647d76d5d9a
- residual mixed: 66dec20fda20a5f213ef2f890b41a41a5880c2dd

Analytic companion exclusions, not needed for this feedback proof: exact binary-only T renewal, c=9 head-type graph, fixed-offset e=10 and all fixed e nonzero modulo10 (for sufficiently large widths), and pure 11s integer multipliers above 11. These are scoped construction obstructions, not the general problem.
