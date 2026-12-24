# Historical source collector follow-up

Status: isolated authoring complete; independent review by 99 or 104 remains pending. Integration 和 authoring checkouts were not changed.

The original collector selected only filenames containing `source_manifest`. The canonical checkpoint auditor also consumes a generic `source_files` map from `manifest.json`, using its top-level `source_commit`. The AAEC RightGate receipt therefore required commit `3f9c7b11fd03445bef34094afc33fdd6512778e1`, which the original collector omitted. Its preservation input is pinned to 168,896 bytes; substituting the 175,164-byte current file cannot satisfy that receipt.

The patch retains existing source-manifest behavior 和 adds the two supported generic source roles: `source_files` with `source_commit`, followed by `sources` with `verified_source_commit`. It honors preceding ordinary file maps 和 known transport/progress metadata consumers. Arbitrary nested commit fields, intake metadata, unrelated JSON, 和 untracked cache files do not add contexts. Physical move records retain selection when an original manifest receives a descriptive filename. Required identities, mapped input presence, path safety, duplicate move paths, 和 symbolic links fail closed.

## Exact application guards

Apply `checkpoint-history-followup.patch` only when both target inputs match these SHA256 values:

| Target | Required input SHA256 | Result SHA256 |
| --- | --- | --- |
| `tools/checkpoint_history.py` | `f145d245cefe782f3b6226e54c2ac6b32c1a13ac9f57419bbcbec9e19d8c3e48` | `998b4958570d6aa574e8c6a677cdf19b2bb28248e5358c09cade35bc663ecd50` |
| `tools/test_checkpoint_history.py` | `4e9eab7514fea121f60f53f75ab51e573f12023628410d450b19d3520914526c` | `1a1468acb6b218b8c4ec6ce42e612544695e7e45d0d3d2c2c7f170c4ebd4ed7c` |

The patch passed `git apply --check --index`, indexed application, all 16 focused tests, reverse checking, 和 exact reverse restoration in a temporary Git fixture. `before/` 和 `after/` retain the complete source files.

## Evidence

- `repair-receipt.json`: exact guards, resulting identities, scope, 和 artifact hashes.
- `evidence/original-aaec-regression.log`: the original collector's reproduced omission.
- `evidence/focused-tests.log`: all 16 focused tests passed.
- `evidence/applied-patch-tests.log`: all 16 tests passed after applying the delivered patch.
- `evidence/aaec-right-gate-original.json`: byte-exact locally recovered Git blob `7f8ef8e73c98555ea4666a1a91e563e7efc5fcfe`.
- `evidence/exact-original-manifest-probe.json`: the complete original manifest contributes the missing context in a synthetic metadata-only fixture.
- `evidence/patch-checks.json`: patch application 和 reversal command results.

The ASTs of `identity`, `write_receipt`, `ensure_commit`, 和 `main` are unchanged. No fetch, native Lean execution, full historical audit, workflow activation, or ref mutation occurred. Research acceptance remains with the canonical audits 和 native verification gates.
