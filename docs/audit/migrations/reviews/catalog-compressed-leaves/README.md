# Catalog compressed-leaf repair

This component bounds ordinary compressed-leaf decoding, preserves exact inventory rows for valid inputs, 和 rejects damaged trailing streams. Valid XZ padding is handled explicitly. Apply its exact changed paths to the combined migration; its parent is the existing tooling component.

The [author review](author-review.json) records 68 passing maintenance tests. The [independent review](independent-review.json) records 120 passing synthetic cases, four existing archive/status tests, bounded reads, 和 allocation scaling. Exactly 21 behavior changes are declared: 18 malformed-input rejections 和 three valid-padding corrections. Valid ordinary rows, legacy empty controls, 和 buffered Lean/nested-archive controls retain their expected contents.

[Source edits](source-edits.json) provide seven exact forward/inverse UTF-8 substitutions. The [evidence packet](evidence.zip) preserves source snapshots, deterministic fixture generators, original failures, the rejected first candidate, raw logs, format references, 和 a member manifest. Actual research archives were neither changed nor rescanned by this component.

The original catalog SIGKILL/137 cause remains UNKNOWN. This component does not establish that the full catalog failure is resolved. Full repository gates, fresh native compilation/replay/axiom checks, independent final-tree review, 和 main publication remain separate requirements. Organizer103's decoded-text-cache release is a separate source edit.
