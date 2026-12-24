# Actual escape from the complete saved prefix family

Status: exact finite computation passed; Union Lean source complete, awaiting the parent-owned gate. The earlier six OneCell endpoints passed Gate27 at `e3f41d787a8c4aa1ff236c7262cb512a60bd0bfc`. The accompanying OneCell patch only exports existing helper proofs 和 adds their axiom-audit commands.

## Result

Let `P_i` be the 24 saved 37-coefficient rows. `Family W := ∃ i : Fin 24, P_i.IsPrefix W`. A positive ordinary integer N with pairword width at least 76 cannot remain in this entire family through 14 further steps. A row-zero visit leaves the whole family during steps 1–6. For either established original source family, the 14-step exclusion applies at any later visit, without an extra width premise.

The actual orbit may choose any saved row at each step. There is no prescribed row order, coefficient period, inlet period, or added clock hypothesis. The old four-step row-zero theorem excluded its prescribed order; the new six-step theorem excludes membership anywhere in the family.

## Finite certificate

The state set remains exactly 456 states. The same 912 new-cut branches are checked. All 24 saved rows are distinct. Acceptance against ANY saved row retains 646 edges 和 rejects 266 branches. Correct next phase modulo 8 is verified after matching, rather than imposed as a filter.

The 19 additional edges all go from row 1 to row 10: `(1,9,h=1) → (10,0)`, 和 `(1,x,h) → (10,2*x-19+h)` for `10≤x≤18`. Every possible next coefficient is retained. The union graph remains acyclic, with maximum rank 13 和 row-zero maximum 5.

Rank maxima by row: `[5,4,11,10,9,8,7,6,5,4,3,13,12,11,10,9,8,7,6,5,4,8,7,6]`. Potential cycles of every period are excluded.

## Lean source 和 actual ordinary semantics

Module: `lean/P196/V3ProtectedFront/PostContactUnion.lean`. Six endpoints: `data_checked`, `ordinary_rank_descent`, `ordinary_family_bound`, `ordinary_family_exit`, `ordinary_entry_exit`, `original_family_exit`.

`identify (row i)=some i.val` is kernel-checked for every row, also proving absence of duplicates. Every retained branch decreases rank. The actual rank reads `(sourceWord N).take 37` 和 actual coefficient 37. The complete central word determines the inward carry through the existing `branch_factorization`.

The proof reuses the unchanged compiled `source_extension` 和 `source_fit_orbit` helpers plus `AfterContact.word_iter_actual`. Width is required only initially; ordinary length monotonicity preserves it. The original-source specialization uses its established mirrored prefix of length at least 80 和 `orbit_add`, preserving the same ordinary time `start+t`.

## Scope

Family exit need not move the first defect left. All 15 immediate departures from the prescribed cycle retain first defect 35; one is the internal row-1-to-row-10 jump now included. The result does not assert source reachability, a universal post-contact progress invariant, exclusion of other prefix families, or resolution of P196.

A separately preserved computational observation gives one narrow exit branch with exact first defect `(phase0,34,18,9)` after four further steps. No formal status for that optional branch is claimed.

## Source pins 和 reproduction

Accepted OneCell: `50e5d697f55b0df9a8e144c76c5b02f7a466aca3`. Visibility-only replacement: `6ad46e4a397b5abe90efc99e0b52af3cb2839222`. Union: `8c8d5212f35fefa63906f3ba8e140d7fc303b99e`. Verifier: `5d84da04307396fb0f4c559b084d7e1d898a6c5e`. Complete edge/rank data: `772337ae1269595b8c6fb6f4c494afbeebeae085`. Saved witness: `d0eca3df819a3e40e421a2c0b73c78ce3eb04130`.

Publish the verifier at `calculation/v3_late_refill/verify_post_contact_union.py`, data at `research/checkpoints/v3-post-contact-clock-e764/onecell_union_certificate.json`, 和 this report at `reports/V3PostContactUnion.md`.

From the repository root:
```sh
python3 calculation/v3_late_refill/verify_post_contact_union.py --out /tmp/p196_onecell_union_certificate.json
```
Defaults use the existing consolidated witness 和 branch primitive. This does not rerun the 2048-node diagnostic.
