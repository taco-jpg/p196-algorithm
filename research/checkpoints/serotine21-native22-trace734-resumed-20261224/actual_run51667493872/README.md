# Actual hosted734 failure intake

Run [51667493872](https://github.com/taco-jpg/p196-algorithm/actions/runs/51667493872), job159711435502, exact candidate `4b0d88bf7a5f57563233c53427da2748ae4d2b7a`, completed with failure. Strict compilation returned1 after139.42644934799998seconds. No target object was produced; replay 和 imported audit were not started. There are0new accepted endpoints 和 no P196 verdict.

## Original diagnostics

The unchanged620934-byte source has SHA256 `430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771`. Its original compiler log records193errors:64dotted-constructor pattern errors,64inaccessible-pattern errors,64dependent rewrite failures, 和 one parser error at5745:85. The first error is at29:10 in the `.addRup` match. The separate parser error follows a declaration doc-comment immediately before `open SavedTraceAssembly SavedHintOrder`.

Failed elaboration printed734axiom records in the expected order, including128records containing `sorryAx`. The source contains no literal `sorry`, `admit`, or `axiom` token; those output placeholders do not establish accepted declarations. The734-check imported audit did not execute. Both aggregate source statements retain `65 ≤ j.val` 和 `j.val < 129`.

## Evidence integrity

The original513241-byte artifact17801767667 has SHA256 `a39228a98cec09eeffa965938925ce194f76fa67d10821c279a9a5009d665f1f`. All36members were preserved, with35file identities matching its original manifest. Total uncompressed size is4388362bytes; there are no inherited or target objects.

Actual before/after receipt hashes for all99reused source/object pairs match the frozen plan. No accepted proof was rebuilt or replayed. Compiler/checker/version pins match. The actual compile receipt records8GiBaddress space,64MiBprocess stack,1thread/CPU, 和1200-second CPU/wall limits. The separate runtime-provider tool export was `PASS_TOOL_EXPORT`; its whole provider run remained `failure`.

## Files

- [independent_report.json](independent_report.json): focused independent intake, identities, bounds, scope limitations.
- [original_artifact.zip](original_artifact.zip): unchanged original GitHub artifact.
- [compile.json](artifact/logs/SavedRup19528_19591OriginalTrace/compile.json): original failed compile receipt.
- [compile.log](artifact/logs/SavedRup19528_19591OriginalTrace/compile.log): full original Lean diagnostics.
- [GATE_RESULT.json](artifact/GATE_RESULT.json): original failed gate result.
- [diagnostics.json](diagnostics.json): parsed errors 和 compile-output axiom records; no acceptance inferred.
- [job_log.log](job_log.log), [run.json](run.json), 和 [artifacts.json](artifacts.json): original primary metadata/logs.

This intake ran no Lean, checker, version probe, or native verification. It made no source/controller change or remote write. Root retains repair 和 publication ownership.
