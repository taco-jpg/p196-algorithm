> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Stationary triple: finite path to the saved 159 core

Researcher5. P196 remains undecided.

## Verified generic Lean results

The modules below passed strict Lean4.19 compilation, official same-object kernel replay, and imported endpoint axiom audits. Allowed axioms are only propext, Quot.sound, and (in covered-path selection) Classical.choice.

* `finite/P196/DeletionRankFinite.lean.txt`: finite bidirectional deletion-rank descent. Endpoints `P196.DeletionRank.rank_zero_of_finite_bidirectional_decrease` and `rank_zero_in_finite_interior`.
* `directional/P196/DeletionRankFiniteDirectional.lean.txt`: the sharper direction-sensitive theorem. Endpoints `rank_zero_of_directional_finite_decrease` and `rank_zero_in_asymmetric_finite_interior`.
* `finite-consumer/P196/FiniteRankCertificateFinite.lean.txt`: exact CheckedGraph consumer. Endpoints `P196.FiniteRankCertificate.rank_zero_on_indexed_finite_walk`, `covered_finite_walk_in_kept`, and `property_on_covered_finite_walk`.

For a path on positions0 throughT, the consumer needs edge coverage only at t<T and vertex coverage only at t≤T. Given backward rank≤L, forward rank≤R, the SAME graph/rank edge certificate, and exact zero-rank coverage, every position L≤t with t+R≤T belongs to the retained list. No cyclic-path assumption is present.

Each directory contains the actual original execution receipt, raw stage outputs, imported audit source, encoded exact object and encoding manifest. The complete publication manifests bind every source/object/log blob. No accepted dependency was rebuilt or replayed by the new directional or finite-consumer gate.

## Saved graph analysis: computationally verified, concrete Lean certificate pending

The exact saved graph is blob c14527b3b8c114b9f526bc932aa2b290580a8974, SHA256 a46eafac2e1f072151d95fb669a9fe2408064af6f5cc06cd6b4d241f95750d7a. It has24909 valid vertices and 65540 saved edges among82308 encoded candidate IDs. The core snapshot is blob172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f, SHA25697f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df.

`data/analyze_saved.mjs` computed deletion ranks once from these saved edges, without regenerating the graph or SCC census. `data/rank_certificate.json` contains the actual ranks/directions; `data/analysis_report.json` records all checks. Every saved edge was checked against both directional implications. Rank0 is exactly the159 saved core IDs. Positive forward ranks are at most6; positive backward ranks at most2. This suggests the finite interior2≤t and t+6≤T.

That numerical claim is not yet a concrete Lean theorem. `concrete/` preserves the actual pending Lean data source and executable-row rank checker source. The data target is in its first strict gate; the checker has not yet compiled. The concrete rank bounds, every executable row's edge implications, and the original Step consumer remain pending. Researcher3 owns original Step/executable-row semantics and saved-array coverage; researcher5 owns rank-to-core; researcher4 owns coherent witness lifting; researcher6 owns finite physical projection.

## Recovery and exact source identity

An execution-host reset erased the first finite module's object in /tmp. Its original source and directly observed execution record had already been preserved remotely. A controlled restoration reproduced its exact object SHA25609f2ba6f768dcbd8bbea8a5e95056e100f378200801e9bb60e34369a643365da. `finite/reconstruction-receipt.json` records the actual restoration stages. The original observed tool record is clearly distinguished from raw files lost in the reset. Restoration is not counted as a new theorem.

## Snapshot packaging and reuse

All Lean snapshots use `.lean.txt` so the repository-wide active-source catalog does not treat this incomplete checkpoint as canonical integration. The bytes are unchanged. To restore a module locally, remove only the final `.txt` suffix while preserving its module-relative path. Historical receipts retain their original executed source paths; those paths are evidence, not claims about the snapshot directory layout. Encoded objects are gzip/base64; encoding manifests bind decoded hashes.

The two prior `.lean` snapshot paths were renamed byte-identically in this checkpoint to repair the catalog boundary. These modules have not yet been registered in the canonical active source tree; no `tools/verify.py --changed` integration result is claimed.

## Precise remaining mathematical dependency

Instantiate the verified finite theorem with the exact literal ranks, prove both bounds in Lean, certify every `StationaryGraphCertificate.computedRow` edge, and compose `original_step_computedRow` with the same finite Row family. This would give the exact159 core for interior positions of every original stationary-triple finite path. A physical trajectory or seed196 conclusion still needs its original physical premises; this checkpoint does not assert either.
