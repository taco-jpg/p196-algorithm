# Actual836 acceptance: run51674846975

**All three modules passed their actual strict compilation, official replay, 和 imported audit.** Independent intake confirms836 ordered endpoints, with only propext 和 Quot.sound in the actual axiom records. Source bytes remain unchanged from checkpoint1d395f76.

[Original run51674846975](https://github.com/taco-jpg/p196-algorithm/actions/runs/51674846975), job159735781862, attempt1, executed exact candidate c663a3bc77ca72bc082c93c6e25c93373595d8e2. The job completed22:09:36UTC on2026-12-24. Its original artifact17803668607 contains130 members, with129 payload hashes recorded in artifact_manifest.json.

## Actual stage outcomes

All module names below share prefix P196.FoldedDFAMonitor.Native22Refutation.

| Module | Endpoints | Compile | Same-object replay | Imported audit |
|---|---:|---:|---:|---:|
| SavedRup20104_20167Local |256|9.743742s|0.871929s|1.219437s|
| SavedRup20104_20167GlobalBindings |515|139.118569s|6.481379s|102.627829s|
| SavedRup20104_20167Global |65|37.699148s|1.219855s|15.450384s|

Every stage returned exit0. Each module retained the same regular, nonempty output object through replay 和 imported audit. Global's two newly accepted prerequisites were bound to their actual source/object pairs, all six preceding stage receipts, 和 original raw logs.

## Exact accepted pairs

| Module suffix | Source SHA256 | Output object SHA256 | Object bytes |
|---|---|---|---:|
|SavedRup20104_20167Local|7d9cb933c9b0f2684ad41adc74343b9b89e28376b617162142a984e43296e994|56e633f727ae93b8ca43a8599bab2aa1732d10496f80fc80366ce9246c523429|3539688|
|SavedRup20104_20167GlobalBindings|730d42b340d285f5c309b168b91386a50ef5dbf0ef485c891daa3407cfec58ef|4d21703f60b96fcbb8fae171b7ebe04b373e2f9ffce0e5d23159b069bca2ff51|2292536|
|SavedRup20104_20167Global|b424f597405608e41a05cbd5341c66bdb869212ce5eb43b5ddeb9b1d1109e4a4|73a2523df53e1d0ed7463709ee549a7ca59ed4cca4e01c6159d013189b362172|4514168|

## Mathematical scope

The accepted modules cover saved action IDs20104..20167, corresponding to learned ordinals641..704. Their aggregate is Agent104.DFASafety.Native22Refutation.SavedRup20104_20167Global.owned_local_claims:

    theorem owned_local_claims (j : Fin 11649)
        (hl : 641 ≤ j.val) (hu : j.val < 705) :
        CNF.Unsat
          ((SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause ++
            negUnits (SavedTraceAccess.learnedClause j))

The imported full-type output retains both bounds. All836 check records 和 all836 imported axiom records match the frozen ordered inventory; all836 compilation axiom records also match. Missing, duplicate, reordered, extra names, sorryAx, 和 other unapproved axioms were absent. This completes the stated64-step local consequence packet. It does not establish the complete11649-action refutation or decide P196.

## Original evidence 和 preservation

[original_artifact.zip](original_artifact.zip) is the original GitHub ZIP, downloaded exactly once:3828860 bytes; SHA256 **6b167719a1e56ef5ac3118f1d34c61fde7265604d32f8ab9abb647e6a58539ff**. Its confirmed immutable Git blob is **0b5753fbe586332254123a92f232c467b5ab3eb7**. Full binary bytes are also preserved in functions storage. No repack substitutes for the original ZIP.

The ZIP includes exact controls, three sources, three objects, nine stage receipts 和 raw logs, three imported audit sources, the result/acceptance records, 和 original input/runtime evidence. Gate result SHA256:1f6fba9b7ac5d5cada16fbfe90e8004f64607a79b1baba6f0e2768e333d95377. Acceptance map SHA256:d69bd97114657ca042b7bf8168b346088b950b2a14012d515471375da1b20566.

Independent data-only checks passed:392 artifact/member/receipt/log checks plus48 provenance/prerequisite checks. [independent_report.json](independent_report.json) records every accepted pair, actual stage timing, receipt hash, log hash, exact aggregate type, controls, runtime pins, 和 limitations. [artifact_audit.json](artifact_audit.json) 和 [provenance_audit.json](provenance_audit.json) retain the detailed checks.

## Dependency 和 runtime boundary

The run reused107 accepted source/object pairs: the exact original99 plus eight accepted additions. The before/after receipts retain their pinned identities. No inherited proof was compiled or replayed. The original734 source430dd036 is preserved only as packet provenance; the accepted734 theorem was not rerun or used as a new target.

Local37 donor acceptance is inherited from its original receipt cd4921af36a4a313d173dabaaaf52e1fa7e1a65e16630cb07e38f5fa58683f83, whose exact source/object bindings were checked. No accepted dependency object was separately downloaded by this independent intake.

Runtime provider51633588102 remains an overall failed workflow; its separately preserved original tool-export result is PASS_TOOL_EXPORT. The actual compiler was Lean4.19.0, commit6caaee842e94. The fixed official checker source commit is e11f65c651edd58d68ba260015d2bfde5102cd7f. Their exact hashes agree across export evidence, runtime readiness, actual version receipt, 和 every proof-stage receipt.

Each native stage retained one CPU,8GiB address space,64MiB process stack, Lean-j1/-s65536, strict warnings-as-errors, 和1200-second wall/CPU limits. The version probe was separately bounded at30seconds.

This independent intake made zero native calls, zero solver calls, one original artifact download, 和 one authorized binary-blob creation. It made no tree, commit, ref, workflow, or source mutation.
