# SAME [1,4,6,3] incoming history

Status: SOURCE_ONLY_UNCOMPILED. This packet provides complete Lean statements and proof drafts, not native acceptance or evidence that the prefix occurs in orbit 196.

## Scope and retained conditions

The standalone cover assumes Canonical (orbit 196 k) d W, W >= 9, and the four column sums [1,4,6,3]. The leading column 1 excludes nongrowth: the first nongrowing cell would make the predecessor's outer sum zero, contradicting the positivity field of Admissible. The remaining case is growing.

The SAME predecessor p at clock k-1 has width L with L+1=W and L>=8. It is Canonical and Admissible, and the theorem retains every nextColumns-to-columnSum equality for i<W.

| Data | Complete retained value |
| --- | --- |
| Predecessor prefix | [10,3+9*b,3+9*c,9*e] |
| Low carries 0 through 4 | [0,1,b,c,e] |
| Reflected carries L through L-4 | [1,b,c,e,f] |
| Bit bounds | b,c,e,f <= 1 |
| Coupled guards | e <= c and e <= f |
| Width-eight overlap | L=8 implies f=e |

The fourth-column scalar is new. For bits c,e,f and x<=18, the two equations
e=(x+f)/10 and (x+c)%10+(3+9*c+e)%10=3 imply x=9*e, e<=c, e<=f, and (x+c)/10=e. The Lean proof splits these actual scalar parameters into their binary cases. No external scalar census is run.

If e=1, then c=f=1. This gives the same first four columns [10,3+9*b,12,9] as the older fourth-two family, but the reflected vector here is [1,b,1,1,1], not the older [1,b,1,0,0]. No older fourth-two public theorem is called. If e=0, the conclusion retains b,c,f without eliminating them.

## Conditional exclusion of current width nine

The second endpoint additionally assumes the SAME current row's reflected fourth carry is 1. This is precisely the high-vector field retained in the a1v1 nongrowing branch.

If W=9, the growing predecessor has L=8. Symmetry gives its column 4 equal to column 3, namely 9*e, while low carry 4 equals e. Both central emitted residues are (9*e+e)%10=0. The full join then gives the current middle column sum 0. The current prefix [1,4,6,3] has low carry 4 equal to 0, so low carry 5 is also 0. But the retained high-fourth condition is carry(W-4)=carry 5=1. This is a contradiction.

Consequently W>=10 and L>=9 under that extra condition. The canonical width bound 2*W<=k+7 then gives k>=13. The general endpoint without this extra condition makes no W>=10 claim.

## Full parent extension

The final endpoint extends the complete current NineFourteenTenTwelveReturnFrontier statement. Removing the sole 1014-byte insertion recovers its entire 3921-byte raw type exactly. The initial growing branch and the later growing branch remain literal.

Only the existing nongrowing r branch with r at clock k-3 and prefix [1,4,6,3] is extended. Its original Canonical, Admissible, width equality, low vector, high vector, and all joins remain. The new theorem uses its actual high-fourth=1 field, returns the SAME next predecessor s at k-4, and retains every emitted-column join back to that same r.

The extension records M>=10, original k>=16, strict descent k-4<k-3, and source width N>=9 with N+1=M. Its coupled bit/carry payload is the standalone growing cover. The proof does not replace the original p, q, or r witnesses.

## Dependencies, reuse, and remaining obligations

Fifteen private declarations are copied literally from the separately reviewed complementary fourth-two source. Only Foundation and the current a1v1 parent are imports. The initial shared part of the incoming profile is literal; the fourth-column scalar, its application, the center lemma, and the retained width argument are new.

The parent source has a current whole source/API genuine report; both parent and this new source remain native-pending. Root authored the parent and supplied a limited independent algebra confirmation of the width-nine contradiction after the same argument had been derived here. That consultation is not whole independent review of this packet.

This is a conditional incoming history cover. It leaves both older growth alternatives and the new terminal family open. It does not assert occurrence in the orbit, universal impossibility of [1,4,6,3], a global descending invariant, or resolution of P196. Independent source review and actual Lean compilation are still required.
