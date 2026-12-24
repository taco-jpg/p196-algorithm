# Spatial-eight B: root charges, peeling 和 half-period covariance

Current verification: the [completed canonical union report](../reports/research/F86SpatialBulk/verification.json) and [current source binding](../docs/audit/current_intake_binding.json) include this package. The final paragraph below preserves the intake's earlier requirement for that union gate; it is no longer a pending verification task. The original source identities and the conditional peeling obligation are unchanged.

P196 remains UNDECIDED. All sources here retain their previously checked bytes.

The historical spatial-eight band is `[16,5,6,2,14,1,16,0]`, with the selected original-clock profile starting `[15,5,3,17,14,12,16,14]`. The cap interfaces retain all228 independent physical rows 和 the true227-to-0 closing edge.

`N228SpatialEightB.rightCaps228_root_charge` gives

`alternatingSum (R 0) % 11 = 4 - 2 * paritySign (R 0).length`

for the stated original RIGHT cap interface at spatial cut1. The charge is2 at even width 和6 at odd width. The corresponding LEFT cap theorem at cut5 gives

`alternatingSum (P 0) % 11 = 2 + paritySign (P 0).length`,

so its charge is3 at even width 和1 at odd width. These are necessary consequences of complete acceptance, not cap constructions.

The peeling interfaces preserve actual physical acceptance with their stated hypotheses. `no_right_caps228_of_peeling` is conditional: the remaining peeling obligation has not been supplied merely by registering that theorem.

The covariance theorem reindexes the independent cap rows by114 original-clock steps 和 changes the spatial cut by4. It does not identify row0 with row114 or require the two temporal halves to be equal. Spatial cuts can also be reduced modulo8 with the checked interface.

Sources are retained from [the original checked source commit](https://github.com/taco-jpg/p196-algorithm/tree/11ebe0a704032335ad923a54fc8c1afb23370cd1/lean/P196/N228SpatialEightB). The original [hosted gate51531891759](https://github.com/taco-jpg/p196-algorithm/actions/runs/51531891759) is historical evidence. A separate canonical gate is required on the complete current-main union; its exact source bundle 和 report are preserved by the f86 spatial-cap workflow.
