# Spatial-eight B: root charges, peeling and half-period covariance

Current verification: the [completed canonical union report](../../../reports/verification/integration/spatial-bulk-and-cap-gluing/verification.json) and [current source binding](../../../docs/audit/current_intake_binding.json) include this package. The final paragraph below preserves the intake's earlier requirement for that union gate; it is no longer a pending verification task. The original source identities and the conditional peeling obligation are unchanged.

P196 remains UNDECIDED. All sources here retain their previously checked bytes.

The historical spatial-eight band is `[16,5,6,2,14,1,16,0]`, with the selected original-clock profile starting `[15,5,3,17,14,12,16,14]`. The cap interfaces retain all228 independent physical rows and the true227-to-0 closing edge.

`N228SpatialEightB.rightCaps228_root_charge` gives

`alternatingSum (R 0) % 11 = 4 - 2 * paritySign (R 0).length`

for the stated original RIGHT cap interface at spatial cut1. The charge is2 at even width and 6 at odd width. The corresponding LEFT cap theorem at cut5 gives

`alternatingSum (P 0) % 11 = 2 + paritySign (P 0).length`,

so its charge is3 at even width and 1 at odd width. These are necessary consequences of complete acceptance, not cap constructions.

The peeling interfaces preserve actual physical acceptance with their stated hypotheses. `no_right_caps228_of_peeling` requires both a proof excluding every returning right cap of root width less than 8 (`hshort`) and a proof that every such cap of root width at least 8 has the required `BulkHead228` (`hforce`). Neither hypothesis is supplied by the conditional theorem. Therefore this package does not yet give a general all-width right-cap exclusion.

The covariance theorem reindexes the independent cap rows by114 original-clock steps and changes the spatial cut by4. It does not identify row0 with row114 or require the two temporal halves to be equal. Spatial cuts can also be reduced modulo8 with the checked interface.

[The registry](../../../lean/registry.d/boundaries/seam228/spatial-eightb/N228SpatialEightB.json) maps 19 endpoints across 10 active modules. [Peeling.lean](../../../lean/P196/Boundaries/Seam228/SpatialEightB/Peeling.lean) records the two missing exclusion premises; [RootCharge.lean](../../../lean/P196/Boundaries/Seam228/SpatialEightB/RootCharge.lean), [RootChargeLeft.lean](../../../lean/P196/Boundaries/Seam228/SpatialEightB/RootChargeLeft.lean) and [Covariance.lean](../../../lean/P196/Boundaries/Seam228/SpatialEightB/Covariance.lean) give the exact other correspondences. Conditional ordinary Lychrel assembly retains both counters at least 2 and requires an accepted cap certificate.

Sources are retained from [the original checked source commit](https://github.com/taco-jpg/p196-algorithm/tree/11ebe0a704032335ad923a54fc8c1afb23370cd1/lean/P196/N228SpatialEightB). The original [hosted gate51531891759](https://github.com/taco-jpg/p196-algorithm/actions/runs/51531891759) is historical evidence. The source-stage integration is present at `cfa00c67e5e1b5a1f9fb4f27080346676916f114`; [the intake checkpoint](../../../research/boundaries/periodic-caps/spatial-bulk-integration-20261224/README.md) preserves the separate union-gate history. [Current exact-source coverage](../../../docs/VERIFICATION.md#current-active-verification) is recorded independently of the owner gate.
