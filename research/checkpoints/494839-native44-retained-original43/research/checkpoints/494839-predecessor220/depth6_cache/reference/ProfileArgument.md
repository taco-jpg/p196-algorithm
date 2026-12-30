# Live118 complete actual profile bridge

Status: source preparation from retained original data. Native verification is pending.

## Public endpoint

The intended endpoint is:

```lean
theorem caps_root118_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw6 : 6 ≤ width)
    (h53 : (rows.getD (b + 53) []).take 5 = [12,14,12,6,9]) : False
```

All memberships, prefixes 和 inlet carries refer to the SAME rows, caps proof 和 base. The statement contains no chosen trajectory, prescribed future carry, CaseFacts, packed code, phase27 guard, phase36 guard, or external forest-exclusion premise.

## Retained data boundary

The exact original-derived profile is dd3087b511867156f3802d60537d805680e99154. It identifies original source 7398f0e7755e93bb0fb54345e3b930c51f8f0b9f, context485, root118, 167 reachable nodes, 28 successful nodes 和 40 successful edges across phases53–69. The original literal draft is 56da8ebd6824e1f13cbcd00d2d47c23fae15f17d.

The Data module preserves all50 literal declarations. Its only draft-text change replaces the historical outstanding-bridge comment. Exact forward/reverse comment replacement is retained separately.

## Finite obligations

For each phase53–68, forwardClaim quantifies c : Fin2 和 every reachable source prefix. A complete partialEdgeB edge plus the actual next-head guard implies membership in the next reachable list.

For each phase53–68, backwardClaim quantifies the same finite inlet universe 和 every reachable source prefix. A complete partialEdgeB edge whose output lies in liveNext implies both source membership in liveHere 和 membership of the entire (source, inlet, output) triple in the saved edge list.

The sixteen forward 和 sixteen backward theorems are divided among four files. Each explicitly unfolds its custom proposition before ordinary decide. There are166 nonterminal reachable records, hence332 source/inlet pairs represented in each direction. Source generation does not execute those decisions.

## Actual transport

caps_forward delegates to LatePrefixTransport.caps_late_guarded_forward_mem 和 caps_late_head_guard. The actual depth is5 at53–56,4 at57–60,3 at61–64,2 at65–68 和1 at69.

caps_backward obtains the full actual edge from caps_late_partial_edge. Its inlet is exactly the omitted-suffix norm exit at absolute row b+s with scalarCarry(b+s). partial_edge_forward bounds that inlet by1 和 identifies the actual destination with partialRaw/drop. The finite backward certificate therefore applies to the actual inlet; it does not introduce an independent bit.

Starting from the given phase53 prefix, the actual proof constructs all17 reachable memberships. The terminal reachable69 list equals live69=[ [12] ]. Backward transport then constructs all16 actual live memberships 和 corresponding saved edge memberships.

The singleton live lists force:
- phase54 take5=[5,10,5,14,9];
- phase55 take5=[7,6,6,10,4];
- phase56 take5=[14,12,13,0,9];
- phase58 take4=[16,14,9,1].

The first five saved edge lists also force the actual omitted-suffix carries at53–57 to1,0,0,1,1. All40 saved edge alternatives remain represented; the proof never selects the original stored witness.

The profile lemma needs only5≤width. The final theorem retains6≤width because the independently reviewed obstruction caps_profile54_58_excluded requires that bound. Its four prefix premises are supplied directly from the actual profile lemma.

## Exact dependency qualifications

The obstruction source is13f64a605c8204ca1e392a0d769214969933967f, with finite supplier c6935d7775701a0c28316de4dc1281d5544c1f39. Its independent source/math/API review bc9041c38a7945e7556bfa9529937e20fa22cb78 closes761 checks. Corrected complete API8ee69cb8d69652253d9421441af99fb8ad4bc926 is independently read back. The obstruction sources remain native pending.

LatePrefixTransport source38c226ac2c25589206660c9cc8fd6ff851f64afc has a reported official process PASS with three audited prints; Runtime retains custody ownership 和 mandatory raw-object verification. That result does not establish native acceptance of the new seven sources or of the two obstruction sources.

The final assembly stops at phase69. No transition across239→0 is used. Original finite/query records are retained as provenance, with no evaluator or transition replay.
