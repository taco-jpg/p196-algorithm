# Core8 original result collector — source-only candidate

This candidate preserves the original terminal-success native run 51761569115, job 160017773661, attempt 1. It is based directly on the original native head `c69c9f562eabc9bb9fa1fa83c93b1a06d7b7e9db` and does not activate a branch or workflow.

The exact b334 collector and 6dc7 workflow are retained in `history/`. The only changes are observed identities, artifact byte descriptors, the success conclusion, source and accepted-parent pins, and dedicated collector paths. Complete reversible replacements and diffs are included. The archive and member-preservation blocks, API method restrictions, caps, first-attempt checks, receipt handling, and failure policy remain unchanged.

The original output and companion artifacts are not downloaded during preparation. A future root-authorized collector downloads each original archive once, preserves opaque 4 MiB raw-archive parts before member processing, and preserves every regular member either directly or as exact 4 MiB original-member parts. A parts manifest explicitly records an absent logical whole member; no archive is recompressed or recursively expanded. Unknown member sizes or expansion limits may still reject processing under the unchanged bounds after raw archive custody.

`original_native/original_job.log` reuses root's existing Git blob `571c68399d9017b24dbe77c388d13acf9d59b8dc` without fetching or reuploading its body. The supplied length and SHA256 remain attributed to root's original custody record. Other source and metadata body readbacks are independently recorded.

The original scope is 8 scheduled targets and 14 endpoints over the actual 638-pair parent. Provider success is not a substitute for original target receipts or a completed intake. Master, manifest, actual passed order, result-ZIP digest and any later intake receipt remain unknown until the original output is preserved and read. No compiler, checker, intake, proof, helper or ref action occurs in this source-preparation packet.
