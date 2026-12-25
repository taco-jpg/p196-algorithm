# Selected Defs original-byte intake preparation

This packet prepares one independent intake of the six selected original Global2 members. It does not perform a Lean compilation, kernel replay, imported audit, artifact download, or whole-ZIP read.

The exact original source, object, trace, manifest, verification report, and ledger-binding receipt are pinned in the validator. The original Global2 record remains `present_unselected_cache_object`, `selected_by_report: false`, `reported_kernel_key: null`, and `fresh_replay_status: not_claimed`. The separately retained full92 report records the matching source and object/trace/toolchain key; no fresh Global2 acceptance is invented.

The reviewed transport preserves the complete original ZIP, but independently verifies only six selected payloads. This intake recomputes those six CRC32, SHA256 and Git identities. It treats the complete ZIP digest as an observed transport result bound to an immutable Git blob, not as a digest independently recomputed in this intake. Unselected members and raw ledger bytes are not individually read.

The validator is source-only until the actual carrier inputs are supplied. `PREPARATION_VALIDATION.json` records JavaScript parsing and the SHA1 helper check against the actual published source, with zero intake invocations. No mock original-byte fixtures were used. Actual success must be saved separately after the single real invocation.

H2 restoration uses the exact result contract copied here. The raw full92 report has `verification_script_sha256`; the original report is preserved unchanged. The author has corrected the inactive helper lookup at d89d4cce.
