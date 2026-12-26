# D4 split32 collector metadata diagnostic01

Source-only, unactivated successor of the preserved metadata failure. The original collector stopped before its base-tree assignment; the saved failure receipt contains no artifact, file, upload or tree records. The historical request path 和 HTTP status were not recorded.

This workflow embeds the exact standalone Python source, so it needs no checkout. Its permissions are contents:read 和 actions:read. It admits at most eight one-shot metadata GET requests: diagnostic run/history guards, the fixed failed collector run/history, the original native run/jobs, the failed collector Git-commit metadata 和 its fixed job. Redirects, retries, artifact/log endpoints, Git-object bodies 和 all uploads are absent.

Each request prints its fixed path before opening the connection. HTTP status 和 selected numeric rate-limit headers are printed before failure handling. Response bodies, exception text, tokens 和 arbitrary headers never reach the output. The existing 1GiB / 600CPU / 1200wall resource limits, 45-second request timeout 和 30-minute workflow job bound remain fixed.

All original failure/source records are preserved in history. Exact source 和 workflow inverses are supplied; they establish complete byte derivation, while the separate lexical/control checks cover the complete resulting source. No Python or YAML parser, project helper, proof or runtime was invoked during authoring.

A successful future diagnostic would establish a new metadata observation, not retrospectively identify an unrecorded historical HTTP failure. Original native acceptance 和 artifact collection remain root-owned.
