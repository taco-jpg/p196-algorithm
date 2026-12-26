# Good-label N12 certificates for phases 27 through 30

The four modules prove the exact `treeStepClaim` for each phase from 27 through 30, using the original compiled `Terminal22N12GoodElevenTrees` definitions. Each list is partitioned into at most eight-state literal pieces. Every piece quantifies the omitted carry as `Fin 2`, retains the exact `partialEdgeB` condition and target guard, and proves destination-tree membership by `decide +kernel`. The final theorem rewrites the full literal partition and combines all piece results.

The complete partitions match the in-order members of the retained literal source trees. This packaging check reads saved lists only; it does not enumerate transitions. The original source-state counts are 125, 246, 142 and 278, with destination counts 246, 142, 278 and 221.

Before the first invocation of any of these four modules, the sole source correction added `PrefixWindow45 ExceptionalPrefix` to the existing `open PrefixTreeMembership` line. Every declaration type and proof body is byte-identical to the generated original. All four changed sources passed their first qualified local invocations under 1200 seconds and 6 GiB. The 100 finite pieces report no axioms; the four aggregate endpoints report only `propext`. The reported Lean 4.19 distribution is not independently authenticated, and these checks do not constitute official canonical acceptance.

Original object bytes remain in the shared root library. Root owns the single coordinated CP113 compression and publication; this packet records their exact identities and locations without creating a second raw-object package. The four full original logs, run records, source-before/after identities, runner snapshots and uninvoked generated originals are retained.
