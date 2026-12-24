# FullSeam preparation recovery after host reset

The original FullSeamExtraction source remains pending Lean verification. This recovery establishes byte identity for saved preparation artifacts; it establishes no new theorem, compiler result, kernel replay, or axiom audit.

## Recovered records

The published FullSeam mathematical source 和 source-review records were recovered from commit `dce1b61745688fe82a543d27f6127c2fa459dcbe`. The published arena64 controller, plan, 和 independent controller review were recovered from commit `7d26394c8b436315e47299c63e32e11ac477e02b`. All nine downloaded text inputs matched their recorded SHA-256 values after removing the single terminal newline added by the local patch transport.

The archived one-module controller, plan, dependency receipt, preparation receipt/output, planned commands, 和 controller diff were regenerated from those exact inputs 和 the complete prior preparation logic. Every result matched its pre-reset SHA-256. The original preparation script was then restored from its complete authored text; its 16,404 bytes match `80d7f31e691486921bcd153304a48897b60c84e07fe539bca4836ccee9bd1aa9`.

The reconstructed historical preparation receipt 和 log retain their original successful static-check status. They refer to the actual pre-reset preparation command, which exited zero. They are **not new-host verification** of the original dependency files. The new archival regeneration process executed Python text/hash checks only; neither controller nor Lean was imported or launched.

## Scope 和 limitations

The immutable historical plan covers 94 accepted input pairs, one FullSeamExtraction module, 和 five exact endpoints. Its source hash remains `2596b7cb58bc586369261b7f1f3cf115d71183c185b5aa446081ff15613eacc3`. Its original limits remain 2 GiB, one CPU, 1,200 seconds per stage, 和 3,600 seconds overall, with `MIMALLOC_ARENA_RESERVE=64M`.

The old runtime 和 accepted object files were lost with the execution host. They have not been restored here. The original absolute paths are retained inside the historical plan for byte identity; the recovery directory does not make that plan runnable. It grants no queue lease or launch authority.

The prior independent FullSeam native-packet reviewer reported PASS, but `ENOSPC` prevented a valid receipt file from being saved. That reported outcome is separate from the already published mathematical source review. No missing peer-review receipt has been invented. FullSeam itself had no native attempt before the reset.

The 11-file `github_payload.json` is frozen. `github_payload_addendum.json` supplies the subsequently recovered original preparation script 和 this explicit recovery record. No remote mutation was performed by these recovery scripts. P196 remains unresolved.
