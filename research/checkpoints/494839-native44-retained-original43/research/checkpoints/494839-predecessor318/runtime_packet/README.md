# Exact Actual-provider restoration

The core manifest restores 52 accepted objects (21,629,640 raw bytes) and selects two new Actual sources: Root 7ddd4fc9 and Semantic 2046322b, with seven audit endpoints. The earlier 51-provider count excluded the then-pending Root PURE repair. Its accepted 5db55fee original is now included as a copy-only provider.

The extended manifest restores 54 accepted objects (21,844,752 raw bytes). It adds accepted Semantic PURE 502b7246 and accepted Root PURE 10f7a533, then selects corrected Actual 11b33849, Root Actual e174bb82, and current Clean 36742512 after the two core Actuals. There are five new Actual subjects and seventeen audit endpoints. The dependency order is explicit in the subjects array.

## Restoration

Use the official Lean 4.19 archive, executable hash, original partial artifact, and limits already pinned in each manifest. The core object sources are 34 authenticated original archive members, 10 exact zlib transports, six retained gzip transports, and two direct accepted Git objects. All accepted objects are restored read-only. No accepted source is selected for compilation.

RESTORE_EXTENSION.py is an unexecuted integration draft for Root's controller 2ae2ddc08f99561a2d3a34833ae0f1666857b4b9. It adds exact JSON payload-key selection, direct Git object restoration, explicit candidate_object/adoptable_object receipt handling, two retained hosted-receipt formats, and a manifest-pinned provider count. Existing runtime installation, legacy archive handling, network authorization, activation guards, original limits, source invocation, and output collection are not changed by this helper. Root must integrate it into the current owned controller and retain its exact inverse before activation.

The MovingColumnTrap historical raw/gzip IDs are content identities, not available remote blobs. Its exact published two-part gzip carrier is used instead; both carrier texts were fully read and checked against their retained SHA256 pins. ColumnNormalization, ActualPrefixForward, IncomingTrap, and WholeIncomingDefs use their original authenticated text envelopes. All recent source/object pairs are bound to their original PASS receipts.

## Boundaries

Root alone stages, activates, invokes, and collects originals. This preparation performed no host probe, artifact acquisition, compiler invocation, proof predicate evaluation, accepted replay, or branch mutation. The physical Actual b5b89bbc has a larger separately prepared cone and is outside these two selections. Root's rejected 764db352 and Semantic's rejected eb33 predecessor are retained history; neither is a selected source. The uninvoked e4ab predecessor is replaced by corrected 11b33849 in the extended selection.

All complete source and provider identities, archive trace identities, receipt locators, and object transport pins are in the manifests. CROSSCHECK.json records the bounded source/transport checks and the recovered historical carrier qualification.
