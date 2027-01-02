# Decorated zero-stock S4 boundary and alternating G ancestry

The previously established homogeneous S14/S4 high-tail coalescence requires a nonempty high tail. At its boundary the ordinary S4 source produces an all-nine raw row and is not a safe continuation. The following genuinely safe decorated replacement reaches the same boundary target after two clocks.

A word here is the exterior-to-center list of ordinary reflected digit sums, with an explicit doubled true center when the actual decimal width is odd. Let a,b be arbitrary natural numbers, and let T be any finite list of pairs (u,v) of natural numbers. Define

    tile(u,v) = [14,14] 9^u [4,4] 9^v
    m = a+b+3+sum_{(u,v) in T}(4+u+v)
    B = [4] 9^a concat_{T} tile(u,v) [14,14] 9^b [4,9]   even
    A = [14] 9^m [4]                                       even
    Y = 9^(m+1) [18]                                       even
    C = [10] 9^m [8], center18                             odd

Then the actual folded paths are B --F--> Y --G--> C and A --G--> [5,4]9^(m-1)[14], center8 --F--> C. Their actual numerical images one further clock later agree. Both origins have width 2(m+2), and C has width 2(m+2)+1.

## All-parameter carry proof

Use the port (l,h) consisting of the low outgoing-to-inner and high inward-from-inner carry at an ordinary cut. The entering flat head of B has carry00 and emits9, reaching opposite port01. At that port a raw nine is a loop with emission9. A double14 from port01 has successive outgoing ports11,10 and emits (9,9); a double4 from port10 has successive outgoing ports00,01 and emits (9,9). Thus every complete tile is a closed exact port01 loop, independently of its two gap lengths. The final double14 reaches port10. The single4 there emits9 and reaches matched00. The true terminal9 at matched00 has both output digits9, hence emits18. The even terminal is exactly matched00. This proves the B flat row Y with the displayed total length.

Y has low carry0 and high carry1 throughout its initial nine stock. Its first G column emits10 and sets delayed high digit0. Each remaining nine emits9 at that same port. The final18 with incoming low0 emits8 and reaches matched11 with delayed high digit9. At the true even terminal the new odd center is doubled9=18. This proves the exact Y growth row C.

For A, its G head14 and subsequent nine stock emit [5,4] and the remaining nines, with the original inward high carry0 and low carry1. The terminal4 is reached with low1, high inward0 and emits14; its high digit4 becomes the doubled true center8. On the next flat row [5,4] emits [10,9] and the ordinary nines emit nines. The terminal14 emits8, with inner low carry1 and high carry0; doubled center8 normalizes to doubled9=18. This proves A's exact GF boundary row.

A shorter third source exists whenever m=2k with k≥1:

    D = [18](9,18)^k, center18       odd width 2(m+2)-1.

Its first actual G emits9 at the head and delayed high digit9. The alternating9,18 pairs remain on matched11, emitting (9,9) with delayed high digits0,9 respectively. Its true odd center18 has output digit9, and the preceding delayed high digit9 yields the final ordinary18 of Y. Thus D --G--> Y --G--> C, with the same true numeric future after one further clock.

Each specified source and each traversed folded row has a strict high coefficient other than11 (in an ordinary cell or the explicitly stated true center). By the original palindrome criterion, every outgoing numerical step along these packet paths is nonpalindromic. Canonical actual representatives can be formed by splitting each ordinary q into min(q,9) and q-min(q,9), and using the real middle digit c/2. All heads are nonzero and all digits legal.

## Verification and scope

`node check.js` checks six independent decorated tile-list instances with widths through1354, and four D cases, with actual integer reverse-and-add, complete raw rows, exact growth masks, safe rows and literal equal next. Immutable checker blob `808d3eef641da0d158007c4d1fc11c67037da2bb` was independently fetched and replayed successfully.

The homogeneous S14/S4 bulk relation is prior work; the contribution here is the safe decorated t=0 replacement, arbitrary tile-list payload and explicit shorter true GG ancestry. These are finite common-future paths, not a regenerative grammar. Varying the payload at a fixed m preserves width; the shorter D source has a fixed one-digit width offset. No second independent parameter-changing link giving positive net width has been found.
