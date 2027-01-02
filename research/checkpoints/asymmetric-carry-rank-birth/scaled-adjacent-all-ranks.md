# Scaled adjacent relation at all gaps

The exact boundary diagonal link extends to every a>=b+1, b>=2. With P=10^b, M=10^a-1, the actual two paths are

    9K(a,b)=M(9P-9) -> M(18P-7) -> M(88P+22)
    K(a,b+1)=M(10P-1) -> M(11P) -> M(11P+99)
       -> M(22P+88) -> M(44P+66) -> M(88P+22).

All original intermediate states and the common endpoint are nonpalindromic. The separated case a>=b+2 follows from exact disjoint factor reversal with the physical cap widths b+1 or b+2 and padded cap complement. The boundary a=b+1 uses ScaledAdjacentDiagonal, which proves the true overlapping words, not the separated formula beyond its guard.

Lean ScaledAdjacentAllRanks.allrank_common and allrank_safe quantify all a>=b+1,b>=2. Parent independently verified strict Lean4.19 and official lean4checker, five printed endpoints, only propext/Quot.sound. This is a genuine component edge 9K(a,b)~K(a,b+1), not K(a,b)~K(a,b+1). A reciprocal scaled/unscaled component link and rank drift remain unresolved.
