# Spatial-three band: exact228 return is impossible for every finite right cap

Current verification: the [completed canonical union report](../../../reports/verification/integration/spatial-bulk-and-cap-gluing/verification.json) and [current source binding](../../../docs/audit/current_intake_binding.json) include this package. The final paragraph below preserves the intake's earlier requirement for that union gate; it is no longer a pending verification task. The exclusion remains limited to the stated spatial-three family and exact return period.

P196 remains UNDECIDED. This result excludes one precisely specified cap family.

`N228SpatialThreeBulk.no_right_caps228` proves that the historical spatial-three band has no finite physical RIGHT cap stream returning after exactly228 original-clock steps, at any spatial cut. Empty caps are included. No repeated114-half assumption, chosen root coefficient, fixed width bound, or nonemptiness premise is added.

The proof derives the cap-mass recurrence from original physical acceptance. Its checked228-step arithmetic advances mass by3 modulo9, contradicting exact return. `no_independent_cap_pair228` and `no_checked_cap_data` transfer the contradiction to the corresponding paired-cap and finite-checker interfaces. The result does not exclude arbitrary longer return periods or other bulk families.

Earlier positive assembly, spatial-cut alignment and conditional decimal-construction theorems remain unchanged. Their accepted-cap premises are not witnesses. The left-cap argument separately rules out repeating one114-step block twice.

The original source is retained byte-for-byte from [the checked owner commit](https://github.com/taco-jpg/p196-algorithm/tree/11ebe0a704032335ad923a54fc8c1afb23370cd1/lean/P196/N228SpatialThreeBulk). Its original hosted gate was [run51531891759](https://github.com/taco-jpg/p196-algorithm/actions/runs/51531891759). The reviewed intake manifest has SHA256 `fc81e93442ed70addbb9c72577ea165fca50fc234224a616ea5d607a991829f6`.

[The registry](../../../lean/registry.d/boundaries/seam228/spatial-three-bulk/N228SpatialThreeBulk.json) maps 37 endpoints across 11 active modules. [MassObstruction.lean](../../../lean/P196/Boundaries/Seam228/SpatialThreeBulk/MassObstruction.lean) supplies `no_right_caps228` for every finite width and spatial cut; [PeriodObstruction.lean](../../../lean/P196/Boundaries/Seam228/SpatialThreeBulk/PeriodObstruction.lean) gives the distinct left-cap 114-period obstruction. The earlier conditional construction is retained in [Caps.lean](../../../lean/P196/Boundaries/Seam228/SpatialThreeBulk/Caps.lean).

The original intake required its own unchanged union gate. The [f86 checkpoint](../../../research/boundaries/periodic-caps/spatial-bulk-integration-20261224/README.md) preserves that history; its sources are now present at `cfa00c67e5e1b5a1f9fb4f27080346676916f114`. [Current exact-source coverage](../../../docs/VERIFICATION.md#current-active-verification) records the current union separately. Historical owner receipts do not stand in for that record.
