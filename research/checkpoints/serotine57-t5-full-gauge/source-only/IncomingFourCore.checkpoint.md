# Original T4 full-fibre incompatibility: core split

Status: SOURCE_ONLY. Source `IncomingFourCore.lean.txt`, SHA256 `b46aa0cc4562310093ac5ee9741d94b1d3faa23442ca4de9e714f08b24be3cab`. Two public theorem endpoints; compilation, official replay, 和 imported audit are pending. Original97bca28e static review passed (review_incoming_four_core.md, SHA f5cd8590b9aded7c4b80a8c405ca24b62e0acf3e000805588c276bc1491731be). Current minimal proof-script repair static review passed: review_incoming_four_core_repair.md, SHA ba3c4bed71e6dd5c3b65a193a95708d6c3d6a4281013ae13d9c04e2fcac68b6d. Native verification remains pending.

The only imports are new `CommonExitWord` at5a0252a4 和 accepted `X07FourStep.Complete` at source32a9d19b. The original `FourFamilySource` definition is copied byte-for-byte, retaining the same family Bool, parameter m, entire literal signed word, numeric quotient, originalWidth, 和 guard. `original_four_signed_prefix` is also byte-identical. `next_exit_no_four_family_source` retains its exact original theorem statement; its proof now consumes the core complement-prefix theorem with width bound4 instead of the old LiteralPrefix bridge with bound6.

The numeric conclusion remains: whenever `originalWidth family m = h+1`, the actual common-exit quotient `88*10^(h-1)+22` cannot lie in that original T4 full signed-word fibre. Family false has prefix[7,9]; family true has[5,-5]. Both differ from the actual complement prefix[7,6]. No T4 dynamics, predecessor graph, or ordinary orbit is recomputed.

## Exact dependency scope

`IncomingFourCore.dependencies.json`, SHA256 `9f09efb3e1888bc3987dc8411d1d314f34a1159bc54801c5717dabe734916b40`, records the recursive import closure, actual source paths, hashes, 和 original acceptance references. It contains52 accepted existing modules plus2 new source modules (CommonExitWord 和 IncomingFourCore), with Std as the only external import. None of the earlier54 missing canonical imports is in this closure.

The52 existing modules comprise fresh38, the four accepted initial FullGauge modules, 和 researcher19's ten separately accepted modules: `X07FourStep.Source`, `Templates`, `Dynamics`, `Terminal`, `Complete`, plus root modules `EndpointAContinuation`, `EndpointFactorRigidity`, `LeadingResidue`, `EndpointANoReturn`, 和 `EndpointAMinimal`.

This is a source dependency inventory, not a merged acceptance ledger. The previously checked researcher19 receipts remain separate from the fresh38 ledger; twelve shared modules have matching source bytes but different accepted object bytes. No contextual object interchangeability is asserted, no object was rebuilt or replayed, 和 no ledger was mutated. Researcher19 retains recovery ownership.

## Preserved originals 和 excluded wrappers

The frozen `IncomingFour.lean.txt` remains untouched at d240dca6. The core file intentionally preserves its existing public names; the two files must not both be imported. The original `three_return_no_four_family_source` 和 `familySource_no_four_restart_at_nine` physical wrappers remain excluded, since they require the separate accepted NextExit/Continuation layer. No result about an actual time-nine ordinary state is newly claimed by Core.

The same-width numeric obstruction is prepared for verification without those unrelated missing imports. Textual checks found no sorry/admit/custom axiom declaration; these checks give no native acceptance credit. Parent coordination controls publication 和 hosted verification.

The actual Common1 gate exposed an unreduced congrArg lambda before a prefix rewrite. The same pattern occurred in this uncompiled consumer, so its equality now has an explicit take/take type. The public predicate, both theorem statements, 和 original_four_signed_prefix proof are unchanged. The historical97 source, freeze, inventory, 和 checkpoint are preserved. Current dependency hashes bind the repaired Common5a source; the54-module graph 和 twelve distinct accepted object variants are unchanged.

After the scratch-directory loss, the current source, historical source, both inventory versions, source freeze, 和 earlier checkpoint were recovered with exact pre-loss SHA256 matches. The narrow review checked only the typed-he source delta 和 the two changed source rows; it gives no native acceptance credit.
