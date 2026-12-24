# Original T4 full-fibre incompatibility: core split

Status: SOURCE_ONLY. Source `IncomingFourCore.lean.txt`, SHA256 `97bca28eded332bf8d0e5f762f55532ba1a137bf1607d25ff459975ab2962ff1`. Two public theorem endpoints; compilation, official replay, 和 imported audit are pending. Static review is pending.

The only imports are new `CommonExitWord` at75d896e7 和 accepted `X07FourStep.Complete` at source32a9d19b. The original `FourFamilySource` definition is copied byte-for-byte, retaining the same family Bool, parameter m, entire literal signed word, numeric quotient, originalWidth, 和 guard. `original_four_signed_prefix` is also byte-identical. `next_exit_no_four_family_source` retains its exact original theorem statement; its proof now consumes the core complement-prefix theorem with width bound4 instead of the old LiteralPrefix bridge with bound6.

The numeric conclusion remains: whenever `originalWidth family m = h+1`, the actual common-exit quotient `88*10^(h-1)+22` cannot lie in that original T4 full signed-word fibre. Family false has prefix[7,9]; family true has[5,-5]. Both differ from the actual complement prefix[7,6]. No T4 dynamics, predecessor graph, or ordinary orbit is recomputed.

## Exact dependency scope

`IncomingFourCore.dependencies.json`, SHA256 `f8b8eb26d02200b6c61f165a07fc4ba482d36fd013701acc835295da2911519a`, records the recursive import closure, actual source paths, hashes, 和 original acceptance references. It contains52 accepted existing modules plus2 new source modules (CommonExitWord 和 IncomingFourCore), with Std as the only external import. None of the earlier54 missing canonical imports is in this closure.

The52 existing modules comprise fresh38, the four accepted initial FullGauge modules, 和 researcher19's ten separately accepted modules: `X07FourStep.Source`, `Templates`, `Dynamics`, `Terminal`, `Complete`, plus root modules `EndpointAContinuation`, `EndpointFactorRigidity`, `LeadingResidue`, `EndpointANoReturn`, 和 `EndpointAMinimal`.

This is a source dependency inventory, not a merged acceptance ledger. The previously checked researcher19 receipts remain separate from the fresh38 ledger; twelve shared modules have matching source bytes but different accepted object bytes. No contextual object interchangeability is asserted, no object was rebuilt or replayed, 和 no ledger was mutated. Researcher19 retains recovery ownership.

## Preserved originals 和 excluded wrappers

The frozen `IncomingFour.lean.txt` remains untouched at d240dca6. The core file intentionally preserves its existing public names; the two files must not both be imported. The original `three_return_no_four_family_source` 和 `familySource_no_four_restart_at_nine` physical wrappers remain excluded, since they require the separate accepted NextExit/Continuation layer. No result about an actual time-nine ordinary state is newly claimed by Core.

The same-width numeric obstruction is prepared for verification without those unrelated missing imports. Textual checks found no sorry/admit/custom axiom declaration; these checks give no native acceptance credit. Parent coordination controls publication 和 hosted verification.
