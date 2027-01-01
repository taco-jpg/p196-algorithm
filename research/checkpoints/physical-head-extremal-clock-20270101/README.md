# Physical head extremal-clock constraint and asynchronous multiwall contact scout — 2027-01-01

No decimal existence proof. Original ordinary integer semantics; analytical/computational checkpoint, not Lean verified.

Read affine-contact-and-helical-cap-20261231/README.md and latest main results through ba5e43efb3a4743deaba24556896a08a21875e67, including compensated pulse birth e68c2a1e10fdf6257f16b48405bda1650e1babac. The pulse-contact scout below varies genuine interior tile ordering and gap lengths, not the closed P53 T24 or width<=6 cap search. On failure, pivot to the universal exterior clock constraint.

## Exact head projection

For a decimal integer of width >=2k write q_i=d_i+d_(L-1-i) for the first k exterior pairs (units first). q_0 in 1..18, others 0..18. Let a_i be normalized low digits using carry 0 into q_0. For each of the two possible inward-cut high-side carry bits h, normalize q_(k-1),...,q_0 to high digits b_(k-1),...,b_0, with final carry g. Then
* flat (g=0): q'_i=a_i+b_i.
* growth (g=1): q'_0=a_0+1, q'_i=a_i+b_(i-1) for i>=1.

This follows from the actual new leading digit 1 and true alignment of mirrored decimal positions. The center is not chosen in this projection; any genuine integer orbit induces a path, but the converse is NOT implied. This remains valid if width grows. A finite return whose head is unchanged necessarily projects to a closed walk.

Let w=g on each edge. For k=1..4 the exact graph has 18,342,6498,123462 vertices and 27,513,9747,185193 edges respectively. For each cost c=4w-1 and c=1-2w, an integer potential D is constructed and checked on every edge: D(v)<=D(u)+c. Potential ranges are [-4,0] and [-3,0] respectively, for all four k. Telescoping gives, for any T-step actual interval of width >=2k, with G growth clocks:

    T-4 <= 4G
    2G <= T+3.

These weak density bounds are not the principal novelty (related strict bounds exist for literal 3/6 cycles, commit 7f404a15d8aca252db56b4bc6b7b2e763bea10c1). The useful refinement here is the exact three-column extremal clock classification.

For a closed walk with T=2G every edge must be tight for c=1-2w, since the sum of nonnegative edge slacks is zero. At depth 3 the tight graph has exactly one cyclic SCC, an 8-cycle with these exact successive head triples:

    (8,12,9) -> (17,5,0) -> (8,13,5) -> (17,6,11)
      -> (8,14,8) -> (17,8,17) -> (8,16,16) -> (17,13,14)
      -> (8,12,9).

The edges alternate F,G. In particular every extremal half-growth periodic exterior with at least three columns has period divisible by 8 and must contain this cycle, up to phase. This applies to arbitrary deeper bulk and caps, including variable macro constructions returning the same head. At k=4 the tight graph has one cyclic SCC of size 65; it is not asserted to be a single cycle or to admit a true center. Separately, at k=2 the induced subgraph with q0 in {9,18} is acyclic, longest path 4 edges. Thus an actual integer of width>=4 cannot keep its leading pair in {9,18} for six consecutive rows. These are finite computational certificates with a direct mathematical reduction; no Lean theorem is claimed. 50,000 independent integer samples checked every projected edge for k=1..4 (200,000 projection checks).

## Genuine variable-time multiwall scout

Use the two physical pulses A=(6,6,12,12) and C=(6,6,4,6,12,14,12,12) and the exterior/terminal collars extracted from the physical witness in e68c2a1e10fdf6257f16b48405bda1650e1babac. Form actual symmetric full coefficient words using every four-tile ordering, gap lengths 1..16 with three asynchronous offset masks, and 500 seeded random 2..7-tile arrangements with independent gap lengths. Realize coefficients with genuine nonzero-leading decimal digits. Every update normalizes the entire full coefficient word, appends actual carry, compares actual normalized digits with their reverse, and folds the actual new width. Search for repeated canonical full run-symbol shape with all run lengths nondecreasing and strictly increased width; such a hit would still require symbolic affine/variable-time induction.

Result: 1268 cases, 305588 exact transitions (124174 G, 181414 F), no palindrome through 241 transitions and no candidate nondepleting run-shape recurrence among rows 0..240. The first 12 steps of every case independently agree with ordinary integer arithmetic (15216 checks). This does not exclude changing skeletons or returns with temporary depletion, and does not prove any seed safe forever.

Reproduce both lanes with python audit.py (Python 3, NetworkX). The local tests completed; the repository copy combines the two tested scripts. No Lean executable was available. No accepted witness or all-time proof. Next viable exterior lane: extend the unique three-column extremal cycle to a variable-width periodic bulk/center, or relax the clock density and seek a nondepleting contact with changing skeleton. The head graph alone cannot establish true-center compatibility. 
