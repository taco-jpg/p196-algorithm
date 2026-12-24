# Isolated carry-prefix verification

Status: SOURCE-PREPARED. Canonical compilation, official kernel replay, 和 endpoint audits remain pending for this branch. P196 remains unresolved.

Base commit: `cfa00c67e5e1b5a1f9fb4f27080346676916f114`. The exact manifest covers84 imported P196 modules:74 existing main modules 和10 additions. The additions contain the pending original-prefix174132,174133, 和87 lane, plus three previously published dependencies at their original module paths.

The closure retains the current main `N76WidthFourExclusion.WidthFourFrames` proof split. Its definitions, imports, 和 public statements match the legacy local version; the current source hash is explicit. No existing main source is replaced.

The verifier, support, toolchain, Lake configuration, 和 axiom policy remain unchanged. The workflow runs `python3 tools/verify.py --changed cfa00c67e5e1b5a1f9fb4f27080346676916f114`, including strict compilation, official `lean4checker` replay, 和 exact endpoint audits. Each process receives8GiB address space 和1200 CPU seconds, with one Lean worker 和 one replay worker. An incomplete run remains incomplete in its source-bound receipt.

Catalog inputs are five registry fragments 和 this checkpoint. The unchanged catalog generator runs in write/check modes, followed by the existing local-reference checker. Generated catalog files become artifacts; the workflow never commits them or pushes a branch.

`D64CarryPrefixGateDependencies` groups three missing published dependencies only for this isolated verification. It claims no new theorem 和 preserves every canonical module path. Final main integration remains with the existing main publisher.

The exact branch push trigger uses read-only repository permission. An always-uploaded run-specific artifact preserves canonical reports, process exit, source snapshots, object/trace hashes, the official replay ledger, catalog output, 和 diagnostics. A passed receipt is explicitly changed-only.

Main15678 和 fork2541 remain parked. This CI job contains no original construction query. No duplicate local gate should run for these exact pending sources while this isolated attempt is active.
