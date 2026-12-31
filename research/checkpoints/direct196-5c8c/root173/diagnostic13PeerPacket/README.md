# Diagnostic-only controller: distinct source and metadata review

The selected preparation is commit b4a4c981d8ae38dd4937543c74a16fdc0f2a4d26, tree d4ce1a14b130b89264923e91ee662d1b044d9ffe, sole parent 7feadee7413e13b89e1b0fdcb0c8e2247c650328. The detached activation is 5cf32e8e7e02ce629f759a7f4431354f64da2664 and deliberately retains PENDING until Root binds this completed review. A same-tree, same-parent successor preserves the measured checkout depth 13.

Actual independent V8 checks passed 906/0: controller/delta 301/0, exact historical declaration inventory 562/0, and canonical Git tree identities 43/0. Sixteen substantive assessments are in report.json. This is a source/metadata review; Python, maintenance and native actions were not executed. The original frozen44 path collisions remain real failures. Later required gates remain NOT_RUN after the first real fail-fast failure. Native is disabled in both guard and workflow.

The reviewer authored the B3410 helper/original fixture and retained public-export helper. Those bodies are not independently re-reviewed here; their distinct Root peers are bound in the report. Root's one-line B3410 fixture default and six-line dispatcher adaptation are separately reviewed here.

## Exact reproduction

Load the UTF8 files into a mapping keyed by their paths. Then call new Function(files["reproduce.js"])()(files). The wrapper invokes only the three saved pure JavaScript checkers and the pinned checksum helper. It does not call tools, run Python or download anything. Expected selected totals are 906 passed and zero failed.

inputs/controller.json contains all 20 selected whole source bodies, originals, exact activation, actual commit/compare, original ancestry and independently acquired tree-path inventories. inputs/metadata.json contains all complete original manifest bodies used to derive 21 bindings, 256 references and 55 commits. inputs/git_trees.json contains every actual fetched nontruncated tree metadata body used for canonical identity verification. Metadata references to object carriers are only references; no carrier payload is included or newly acquired.

## Preserved history

history/original_controller_review.js and history/original_controller_result.json retain the reviewer's actual 300/1 result caused solely by a source-string check spelling inspect_snapshot_reuse instead of the already-defined inspect_git_snapshot_reuse. The exact two-literal checker correction is preserved. This was not a candidate source defect or Python/native failure. Original preparation/API corrections and Root's fixture correction are preserved inside the complete controller inputs.

The genuine selected source-readiness findings DIAG-TEST-01 and DIAG-TEST-02 are resolved by exact frozen successors. Env's independently found exporter API fixes are attributed separately. No previous run, receipt, provider acceptance or unknown execution status is upgraded.

The reproduction wrapper is supplied for convenience and was not separately executed; its three component checkers were executed with the exact saved inputs, as recorded above.
