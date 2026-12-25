# Bounded j = 5 gap review for the accepted actual first-hit collar

## Scope 和 verification status

This is a read-only source/API 和 ownership review for researcher90. It introduces no Lean declaration, no finite census, no native execution, no replay, no source-tree change, 和 no new claim. The accepted sources below were read exactly. Acceptance identities for the 88 consumers were supplied by root; this review does 不 rerun their original verification.

The authoritative empty-collar conclusion is the six-value set {0,1,2,4,5,7}. Root explicitly corrected the earlier shorthand: no separate accepted q5=1 isolation theorem is pinned in the current evidence. The q5=1 item is retained ownership/scope information for 88, 不 a stronger theorem attributed to 0eef.

## Exact sources 和 existing public APIs

1. P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification
   - Source: c15529094cf30ac8e84143c1d015814a6262989e.
   - Accepted commit: 7f077306469e49a3ccb1157b5e81dcfdb1f955f5.
   - Original run: 51680271334; artifact: 17805852894.
   - Accepted key: 1130fda0dce7af0289f7d29afaa8411718e271b66b70652a5841d8d5a5668222.
   - Public endpoints: coupled_neighbours; three_low_columns_exclude; physical_empty_collar_marker_restriction.

2. P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven
   - Source: 108bac9e49fa6aa22a7d59642bb020e2c28b2934.
   - Accepted commit: c7ee5a75fd246f4dff421f56b6671b66ba5e1af7.
   - Original run: 51680795419; artifact: 17806966630.
   - Accepted key: 39f03d95b0c2539212cf9ca154bfdc8c7582538a3882c7dffbff1bca652f4d84.
   - Public physical_marker_ports 和 physical_nonempty_marker_four_or_seven both require 6 <= j. This hypothesis is material.

3. P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions
   - Source read at accepted a270318fb077290b1b1790bc223e51af0c8d1291:
     18df72bbc008004b433b6c36250a613d4e5b7021.
   - Public physical_nonempty_marker_neighbour_restrictions 和 physical_four_marker_next_four both require 6 <= j.
   - Thus their correlated q(j+1)/e(j+1) conclusions cannot directly be applied at j=5.

4. Direct196Nongrowth.ActualFirstHitMarkerTransport
   - Source: 3a993de92577416db66a80c5d71a03a0c5d654c0.
   - Root-supplied accepted commit: 24374f559bbcd2223a9a406a16243761f02ae0cd.
   - Public accepted90_tail_premises_of_four_run transports the SAME supplied four-run into literal nextColumns rows. It retains W90=W, N90=L, all four finite row joins, the three terminal zero carries, 和 the final global-low condition.
   - Its next_columns_eq_upto helper is private. The public transport itself already solves the finite-tail identification needed here; do 不 reproduce it.

5. Direct196Nongrowth.ActualFirstHitMarkerNeighbours
   - Source: 69410ada9b648ff5226d8162fd11b72554e68043.
   - Root-supplied accepted commit: 24374f559bbcd2223a9a406a16243761f02ae0cd.
   - Public actual196_four_run_zero13_ten_marker_neighbours preserves the supplied actual witness 和 concludes j=5 OR the full j>=6 neighbour/correlation branch.
   - Its proof deliberately leaves j=5 before applying the j>=6 physical APIs.

6. Direct196Nongrowth.ActualFirstHitMarkerEmptyCollar
   - Source: 0eef90310ed9d7fa1a77228693808c224d2f6701.
   - Root-supplied accepted commit: f27f1f233d03dd5c7b1c8043a6f570a60f06e45f.
   - Public actual196_four_run_zero13_ten_marker_empty_collar replaces the j=5 alternative by j=5 AND qj in {0,1,2,4,5,7}. Every other witness clause 和 the complete j>=6 branch are retained.

The stale SOURCE_ONLY comments inside some 88 source files describe their draft history; the accepted identities above come from root's current evidence. No stronger acceptance claim is inferred from those comments.

## Literal rows, clocks, 和 the surviving actual branch

To avoid mixing the ordinary digit witnesses with the folded rows, write:

- q := columnSum h U, where the SAME witness h is Canonical (orbit 196 (t-5)) h U.
- G := nextColumns q U; W90 := nextWidth q U.
- E := nextColumns G W90; N := nextWidth G W90.
- H := nextColumns E N; K := nextColumns H N; M := nextColumns K N.

The 88 witness has t>=110, U>=29, U+1=W, W+1=L, 和 finite joins G=columnSum g W on [0,W), E=columnSum e L on [0,L). The accepted transport identifies N=L 和 every subsequent active row. Root's 83 coordination pin6359 identifies value q U with orbit 196 (t-4); it must 不 be silently identified with orbit 196 (t-5).

At j=5 the accepted endpoints give:

- q prefix [9,9,10,9,9,x], with x in {0,1,2,4,5,7}.
- Two actual growths, followed by the same three nongrowths 和 globally low M.
- G prefix [10,9,0,0,9,x+10].
- E prefix [1,0,10,0,10,x].
- No neutral E collar lies between index5 和 the marker: [5,j) is empty.
- E6 和 later E coefficients are 不 assigned the j>=6 neighbour sets by the 88 empty-collar endpoint.

The growth-prefix facts are direct uses of the already accepted
ZeroGapMarkerSecondGrowth.first_marker_two_step_output,
source da26c656778f0fb9840d203bbe777bd7e12ba71f. Its lower-index premise is 5<=j, so j5 is included. The first-growth marker equality is also in ZeroGapMarkerOutput.first_marker_output_strip, source1bc7851ebd208b73d0c59f0039e6eaebaa3109b4.

## The exact existing boundary classification

Additional bounded read:
- ZeroGapMarkerTripleBoundary source95fe9e0b7f20233531477930f7bd4b746509dc5d, read at accepted6b52da02f5a26d103f0ab94d2e08d0446b8c6c44.
- Accepted key cf64e40181295f1284a037f1d491c6d7c760b6949a5d4119c2fb038d720e2966.
- Public empty_collar_exit_iff 和 every_low_marker_has_empty_collar_path.
- Its sole predecessor import is accepted ZeroGapMarkerTripleCollar source7acd5fac2591327dd94f93697860347c145e62c0.

The public BoundaryExitPair definition says exactly:

| Carry state at cut5 | Low marker labels admitted by the SAME connected prefix |
| --- | --- |
| 2 | 0 |
| 6 | 4,5 |
| 18 | 1,2,3 |
| 22 | 4,6,7,8 |

Intersecting this existing statement with c155's physical exclusion of3,6,8 leaves:

| q5 = E5 | Existing cut5 branch | High carries of E,H,K at N-5 |
| --- | --- | --- |
| 0 | state2 | (0,0,0) |
| 1 | state18 | (0,0,1) |
| 2 | state18 | (0,0,1) |
| 4 | state6 OR state22 | (0,1,0) OR (0,1,1) |
| 5 | state6 | (0,1,0) |
| 7 | state22 | (0,1,1) |

All four states have low carries of E,H,K at5 equal to (1,0,0).

This table is a transparent reading/composition of the accepted boundary statement 和 public state definitions. It is 不 represented here as a newly compiled physical endpoint. For formal consumption, use the literal actual profileState3, never an arbitrary existential product-path witness:

- TripleProductProfiles source e020e8c1cb4cfd2df9b2511d21ab009519edffff:
  profileState3, profileState3_left, profile_edgeB.
- Adjacency.Profiles source f9cedf58d7cd1875faebee56400506157d48dd77:
  carryState uses the two actual carries at i 和 N-i.
- TripleProduct source a076f9af8b30d61367b1bdf8b9204eb32411865a:
  pack3_val = a.val + 4*b.val + 16*c.val.

The existing c155 proof already constructs the physical low ports at5, but its actual_tail_low_ports theorem is PRIVATE. Neither its private status nor the boundary's local existential witnesses supplies a public full-neighbour physical theorem automatically.

## What the future E-row branches do 和 do 不 inherit

The accepted j>=6 state22 family has these formal neighbour restrictions:

- marker4: q(j+1) in {5,7,8,14,16,17}, E(j+1) in {4,7,8}.
- marker7: q(j+1) excludes {1,5,10,14};
  E(j+1) in {7,8,9,10,12,13,14,15};
  q(j+1)=9 implies carry q (U-(j+2))=0.
- marker4 with E(j+1)=4 also forces H/K/M at j+1 all9 和 the three inward carries at N-(j+2) all1.

At j5, these are 不 yet public physical conclusions of the inspected APIs. In particular:

1. q5=0,1,2,5 reach states2,18,18,6, rather than state22. Their future E-row branches cannot be sent through the nonempty port theorem.
2. q5=4 has TWO different physical port branches. The state6 branch must 不 be discarded. Consequently the statement E6 in {4,7,8} cannot simply be copied into the entire q5=4 branch.
3. q5=7 is the clean state22 branch. This is the narrowest missing physical application of the existing neighbour arithmetic.
4. In q5=4, the additional actual condition carry K (N-5)=1 selects state22 和 separates it from state6. It could be handled by the same conditional adapter later, but no extra scope is claimed here.

Existing control source6b382f320f878f7d81129d8164208adb7ccd4358 was read only to avoid proposing a false blanket exclusion. Its six_markers_have_physical_controls statement contains complete width30 controls for all six markers, positive11-divisible canonical seeds, the11000 clock, 和 a globally low fifth image. Its literal q5=4 control has E6=9. This review does 不 bind that source's original acceptance receipt or promote its status; it is recorded as preexisting complete certificate source, 不 a new result or new search. It is enough to flag that a state6 q5=4 branch cannot be silently replaced by the nonempty4/7/8 branch.

## One precise missing physical API worth assigning

Proposed obligation, NOT an accepted theorem 和 不 authored here:

physical_empty_seven_marker_neighbours

Given Admissible U q, U>=12, q0=q1=q3=q4=9, q2=10, q5=7, define the SAME G,W90,E,N,H,K,M above. Assume carry E N=carry H N=carry K N=0 和 forall i<N, M i<=9. Prove

(q6 != 1 AND q6 != 5 AND q6 != 10 AND q6 != 14)
AND E6 in {7,8,9,10,12,13,14,15}
AND (q6=9 -> carry q (U-7)=0).

Why this is specific 和 useful:
- It addresses the surviving empty q5=7 branch, without touching88's retained q5=1 scope.
- Its physical cut5 state22 follows from existing empty_collar_exit_iff applied to the literal profile; no graph converse or new transition census is required.
- The scalar neighbour arithmetic 和 two-growth source equations are already accepted in the nonempty module. The missing work is their exact SAME-row physical application at index5, with the actual high ports kept.
- accepted90_tail_premises_of_four_run already supplies the finite transport into88's actual e row. The resulting E6 alternatives would feed the existing future-row branch analysis.
- It is a missing formal physical API, 不 a claim of a new mathematical obstruction, 不 an exclusion of the actual branch, 和 不 a proof of P196.

The broader unresolved question remains actual-history exclusion or further restriction of the surviving states2/6/18 和 state22 branches. A local witness or a complete unrelated numeric control cannot establish occurrence in the orbit of196.

## Coordination 和 ownership boundaries

- 88 owns the SAME actual first-hit transport/caller 和 retains the empty q5=1 scope. Root has no separate accepted q5=1-only theorem pin; no isolation result is claimed.
- 83 supplies actual finite-range/clock transport support (root's pin6359); this is 不 evidence of ownership of all remaining j5 exclusions.
- Root reports85's recovered2/2 queue6385 和 remainingC4 scope as distinct. No missing j5 marker is assigned to85 by this review.
- current_gaps directly confirmed no retained accepted j5 neighbour/port endpoint beyond c155 和 no fresh owner pin for0,2,4,5,7. Its active four-marker E7/E8 continuation is separate 和 retains j>=6.
- Therefore the ownership of each remaining0/2/4/5/7 empty-collar refinement is UNCONFIRMED in the bounded evidence, 不 automatically unclaimed. Root should use the central coordination channel before assigning the proposed q5=7 physical adapter.
- No communication, claim, issue, or ref was created by this review. Only this immutable review blob is published for root's checkpoint.

## Result

PASS for the bounded gap identification. The accepted actual j5 branch remains exactly six-valued, with the four boundary-state alternatives above. The known nonempty future-neighbour results do 不 cover the whole empty branch. The q5=7 state22 physical neighbour adapter is a precise, bounded missing interface that can be stated 和 verified without duplicating88's existing consumer or any accepted finite classification.
