# Sparse unforced third-column increment

The proposed query addresses exactly the 4,332 unclassified initial triples from the saved lookup packet. Its root contract is a fixed phase22 twelve-entry prefix followed by three arbitrary entries in `0..18`. Width at least15 remains explicit. No incoming phase21 preimage, low/high pair, or fixed phase22/23/24 carry code is imposed.

The four roots are `(6,0,0,1)`, `(6,0,0,10)`, `(6,0,5,4)`, and `(14,1,0,0)`, at saved row indices134,143,156,931. The unclassified first extras are respectively `{3,9,12,18}`, `{3,12,18}`, `{0,5,14}`, and `{9,18}`; each is paired with every second/third extra. The other23,104 triples retain their existing negative one-column projections and are never scheduled for a new initial query.

## Mathematical recurrence and reuse

The complete `norm`, `low`, and `update` blocks are copied byte-for-byte from the reviewed third-column source67be. The three extras share nested inward quotients and low carries. The source prefix's saved outgoing edge is selected by the innermost quotient `h0`; the new inward bit after the third extra is `eta`. These are separate actual carries.

The completed124,289 one-column and38,020 two-column classifications are copied into read-only lookup maps. Only their negative projections prune a longer state. Positive shorter paths do not prove a positive longer path, and missing shorter states never trigger a shorter search.

All66,547 completed unforced third-column decisions are imported into a separate immutable map. A matching old decision returns before entering the new recurrence. New completed states are stored only in a disjoint delta. The73,115 old forced-two and66,624 forced-three records are shape-checked and retained by exact input references; they are never consulted by the unforced recurrence. The program has no incoming-image enumeration or forced-code search function.

For a new state, both `eta=0` and `eta=1` are considered until a positive child is found. A negative is committed only after both fail. Phase53 is the sole free terminal. Reaching an inherited positive third memo is also a valid truncated-path witness because its horizon and guards are unchanged. There is no free-live phase22 shortcut.

Saved edge absence remains a computational condition, not an assumption suitable for a final Lean theorem. A later finite certificate must quantify every actual partial-edge successor with the exact guard. Negative dependency references are saved by layer so the exact formalized38,584 one-column and842 two-column states can be reused at their own phases; unformalized negative anchors still require certificates.

## Positive and interrupted outcomes

Every scheduled initial triple is retained in the root result masks. The first positive triple per root and all positive memo witness bits are preserved. Such a positive is a partial path and obstructs unconditional closure; it does not refute the earlier incoming-conditioned exclusion. The incoming-conditioned result is never edited by this program.

On a resource stop, all completed memo decisions remain available and every entered unfinished key is explicit. Uncompleted initial triples stay unknown. A later continuation must import that complete delta under a new reviewed boundary; it must not restart the original67be query or discard completed work.

The budget is at most2,000,000 new entered states,500,000 new memo buckets,4,000,000 new carry attempts, and30,000ms of algorithm time. The separate driver has a60s wall boundary,1536MiB V8 old-space ceiling,2048MiB process RSS boundary, and128MiB result-text ceiling. The algorithm timer excludes immutable input setup; the driver wall limit includes it. A hard stop without a complete result is unknown and must not trigger an automatic retry.

## Lean correspondence

`SparseUnforcedThirdColumnSupport.caps_phase22_three_extra_prefix` is an exact specialization of the existing6f23 actual-row bridge to phase22 and retained depth12. It supplies the three actual extra coefficients, their actual outer carry, the linked inner carries, the full partial edge, and the two shorter projections with their correct distinct carries. It proves no memo exclusion and does not duplicate the parent's new three-depth tree transport.

The companion and its dependency remain source-only. The JavaScript file has passed syntax parsing only. Its mathematical function has not been instantiated or invoked in this lane. The whole18-region source delta reconstructs both old and new bytes exactly; the43-check author comparison binds the complete reused functions, new memo ordering, root scope, and interruption conditions. Independent parent review is pending.

The source and saved-data qualifications reused here are035ea146a5ef7f661430429e7e48965f25abb288,4ff2adf32d661c6b14ce4c39696a68f50ed18105, and5d040052035f2123ed8e32782cf8697f32f1a4e7. No old query or proof is rerun by source preparation.
