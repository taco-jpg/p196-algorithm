# Exact high-oldest predecessor

Source-only; no Lean invocation or native acceptance.

The target is the SAME actual row [10,14,7,9], width W>=9. Growing is excluded at its second column. Nongrowing inversion retains [5,7,3,9+5e], e<=1, with low carries [0,0,0,0,e] 和 reflected carries [0,0,0,1,1]. The zero/zero third cell permits (3,0,1); no parity exclusion is used.

For e=1, the fourth14 row has no growing predecessor: the Task15 second/third scalars give a fourth output at most11. Its SAME nongrowing predecessor is [2,13,11,6], low [0,0,1,1,0], high [0,1,1,0,1]. The next SAME predecessor is [1,6,15,12], low [0,0,0,1,1], high [0,0,1,1,1]. Both widths equal W. Accepted Task16's actual third15 implication bounds that final fourth by9, excluding e=1.

For e=0, the existing Task15 actual theorem is applied at h=1,b=0,c=1,j=0 to the SAME [5,7,3,9] row. Its NG branch [2,13,11,4+5f] is eliminated by the existing Task17 actual selector, which would force h=0. Its G branch is retained in full: [14,2+9a,1+9v,8+9w], low [0,1,a,v,w], high [1,a,v,w,t]. All four bits remain. The SAME predecessor width L satisfies L+1=W,L>=8,L<W; L=8 forces t=w by the identical carry at position4. Both strict preceding clocks 和 all column joins are part of the public type.

Twenty helper declarations are literal; one new NgCell scalar uses explicit named binary cases. The existing Task15/17 proofs are not reconstructed. Task15 whole genuine is unheld; Task17 retains its known by_contra site. The new complete source is not execution-ready until its import closure passes the required gates.
