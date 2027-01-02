# Dilution of cumulative chronological ancestor mass on endpoint states

2027-01-02. Companion to [ChronologicalRootlessRepick](README.md). This is an obstruction to a particular endpoint-state ancestry measure, not an impossibility of summably discounted births, and not a survival theorem.

Let S be any fixed finite cohort of positive decimal roots of widths at most M, with nonnegative finite total weight K. An endpoint y of actual width W>M is *old-rooted* if some s in S has a finite safe original reverse-and-add trajectory from s through y (all rows nonpalindromic). For every k=M,...,W−1 that trajectory has an actual growth source n_k of true width k, because one step increases digit width by at most one. The source and its actual successor are both safe. Apply the universal same-next rootless repick to n_k. The resulting literal positive root z_k is itself nonpalindromic, has no original predecessor, has true width k, and reaches y along exactly the unchanged safe tail. These roots are pairwise distinct because their widths differ. Neither synchrony across k, nor uniqueness of the path, nor control of other ancestors is needed.

Define a concrete *cumulative ancestor measure* of a distinct endpoint y: A_W(y) is the total weight of distinct safe literal rootless G-source ancestors of widths M,...,W−1, together with old-cohort roots reaching y. Count every root at most once; assign root weights consistently if sets overlap. Define O_W(y) to be the weight contributed by those cohort roots reaching y. For arbitrary nonnegative root weights satisfying a lower bound c_k uniform over selected rootless sources of width k, every old-rooted y obeys

    A_W(y) ≥ B_W := sum_(k=M)^(W−1) c_k, 
    0≤O_W(y)≤K.

For endpoints not old-rooted O_W(y)=0. Therefore for any finite set E_W of distinct safe endpoint states of width W, and any B_W>0 and nonzero total A,

    (sum_(y∈E_W) O_W(y))/(sum_(y∈E_W) A_W(y)) ≤ K/B_W.

Indeed each summand obeys O_W(y) B_W ≤ K A_W(y), including when its old mass is zero. This is an endpoint-state statement: each selected root independently reaches that very same actual y, and the argument already groups collisions by distinct endpoint. In particular it remains valid when E_W is chosen to consist exclusively of endpoints genuinely reachable from S, if nonempty.

With unit weights c_k=1, B_W=W−M; with any divergent sum of c_k the normalized contribution of the fixed old cohort tends to zero uniformly in all such endpoint sets, EVEN IF an old cohort root is actually Lychrel. Thus cumulative undiscounted ancestry mass, or a nonsummable per-root lower weight by chronological width, cannot supply a fixed positive lower bound on the old-root fraction. New rootless birth ancestors alone dilute it. This does not assert absence of any actual old-rooted endpoint, and in particular the denominator counts a larger set of ancestors than only those cohort roots.

For summably discounted weights the estimate need not force vanishing. No explicit lower bound on weighted old-root survival or summable first-hit loss is obtained by this argument; such a bound would require independent true dynamics. The source draft `ChronologicalAncestorMass.lean` contains the exact finite pointwise and aggregated natural-weight arithmetic and unit-mass lower bound. The distinct-root and actual safe trajectory adaptation above is paper-only. Strict Lean4.19 and official checker pending unless separately replayed.
