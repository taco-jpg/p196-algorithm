# Native34 evidence exporter

Status: SOURCE_ONLY_ROOT_REVIEW_REQUIRED.

The exact source is 8d6fa24a8efa7e0bfddd7d7843a7bf04daf6972c (24535 bytes; SHA256 c85d583ec179ec6994dfc059b0817a2fbf4cdc6cf6182c22db79794f40606a07). Install it at the existing research/checkpoints/494839-evidence-export/export_native30.py path.

The existing workflow .github/workflows/research-494839-evidence-export.yml remains exact9e7e1df4d75c5bce5f27d14f5ac417b7badf6b04. Its legacy Native30 name, upload path, permissions, concurrency group, 和 activation-path trigger stay unchanged. The native workflow remains untouched.

## Frozen original identity

Run52550708305, job162591980168, attempt1, head76dfa1faff77a11b34bf0af697a48059ad677486.
Artifact18156993810, expected name p196-494839-native311-52550708305-1,7740044 bytes, SHA256 d63dd88f51003d3a4bb30ea69b2d92ece417eda1096f77e9f417051733a07e28.
Output checkpoint: research/checkpoints/494839-native34-evidence-52550708305.

## Exact changes 和 review

Baseline current-branch exporter7c0c218dfca8d6ee7c1aa98045d3ab7a758518fb targets Native31. The derivative changes12 literal groups for the original identity 和 evidence labels. EXACT_INVERSE.json restores every baseline byte. Fifteen helper function blocks are byte-identical; publish_checkpoint 和 main differ only in output labels. The historical native311 workflow path/artifact prefix is preserved.

Metadata, full downloaded ZIP SHA256/size, run/job/attempt/head, repository IDs, completed-failure status, archive paths/types/size limits, raw file CRC/byte checks, raw job log, chunk index, complete raw SHA256/Git-blob index, token redaction, 和 sanitized failure headers remain mandatory.

Publication retains all old tree content. It creates one checkpoint commit with the exact activation commit as its sole parent, checks the owned remote head immediately before ordinary non-force push, then reads the published head back. No proof/compiler/provider invocation or source disposition/adoption is performed.

## Root staging sequence

1. Stage the new exporter source plus this packet. Preserve the existing workflow byte-for-byte. Do not stage ACTIVATION_PLACEHOLDER.json at the trigger path.
2. Verify the stage tree/readback. Set the actual activation document status to ROOT_REVIEWED_ACTIVATION 和 expected_stage_parent to that exact stage commit; keep every frozen field exact.
3. Make an activation-only child changing research/checkpoints/494839-evidence-export/ACTIVATE.json. Root alone performs activation.
4. Hold other owned-branch mutations until exporter publication finishes. Review the resulting original receipts/logs separately before assigning mathematical acceptance.

The static review contains16 concrete control checks with0 findings. This preparation did not download the native payload, invoke a workflow, run a compiler, or move a branch. Artifact integrity is checked by the future exporter against the supplied frozen digest; it is not claimed from this source-only preparation.
