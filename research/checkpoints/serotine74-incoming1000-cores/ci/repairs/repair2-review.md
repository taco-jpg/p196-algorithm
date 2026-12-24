# CoreTwo repair2 static review

**PASS_STATIC_ONLY_UNCOMPILED.** Exact source delta has no blocking static finding. Compilation, canonical kernel replay 和 imported type audit remain unverified.

## Source delta

Exactly two proof-body tactic sequences inside `core_two_finite` changed. Forward replacement 和 reverse replacement recover both complete sources byte-for-byte. Headers, imports, options, definitions 和 five public theorem declarations remain unchanged. No `class`, `instance`, `classical`, `sorry`, `admit`, `axiom`, or `native_decide` token occurs outside comments. Existing `#print axioms` commands remain intact.

- Before: `381f9ff557692e6513c6781a0a4616d461877a560e474472199bba21fa91cae6`, 10985 bytes.
- Repair2: `c1a7b7b5c8315505a1e37cc1b2250e65c480a70b108642a69056384fb2b59326`, 11127 bytes.

Existing finite lemmas force `r = 15` 和 `x = 8 ∨ x = 16`. Unfolding `CoreAlternative`, `EightClass`, `coreValue` 和 `emission` exposes ground equalities/conjunctions/disjunctions before ordinary `decide`; assumptions 和 instances remain unchanged.

| `p` | `x` | `r` | `p / 10` | Emission terms | `coreValue p x` |
|---:|---:|---:|---:|---|---:|
| 8 | 8 | 15 | 0 | `8 + 8` | 16 |
| 8 | 16 | 15 | 0 | `6 + 9` | 15 |
| 17 | 8 | 15 | 1 | `9 + 7` | 16 |
| 17 | 16 | 15 | 1 | `7 + 8` | 15 |

Each is exactly a failed conclusion 和 satisfies the unchanged `CoreAlternative`. This is static arithmetic review, without a Lean acceptance claim.

## Gate scope

Scope remains 4 modules, 23 endpoints, 18 accepted dependencies 和 4 required fresh canonical replays. Registry bindings, endpoint names, dependency products, canonical policy pins, observer, explicit audit 和 resources remain unchanged: 1 CPU, 8388608 KiB virtual memory, combined 1200-second native budget. Dependency reconstruction remains forbidden.

Workflow change: exactly one cache restore key for source `9267a5c93277c07ca5b3e26089585d4f139e4223`, run `51664945422`, attempt `1`. Manifest changes: corresponding workflow hash, CoreTwo source hash/size 和 one appended failed-run history entry.

- Controller: `58ace02afeff6d842c1e4d0ddf4dbe5ef40e18dc8cee300b3320f70bb9e834c6`.
- Imported audit: `238626a33e9b3d83f07522825eedf7e5ddafca00a139cf0f0ef1af5a534398fc`.
- Workflow: `7b96d08bb683696a8ead79de05bd8858e2782a8f741f5d2f788cbe31adace236`.
- Manifest: `d7dfc53c2c1ff31211488ebad4dfe81d3dabe569ef31263eb76aff01f3d5d704`.

## Actual failure evidence

Run `51664945422`: canonical status `failed`, build exit `1`, exactly one observed four-target Lake build. First diagnostic: `Incoming1000CoreTwo.lean:64:32`, missing `Decidable (CoreAlternative 8 8 15)`. Remaining cases: `(8,16)` at `64:32`; `(17,8)` 和 `(17,16)` at `67:32`. Canonical replay 和 imported audit did not execute.

Preserved `dependency-products-after.zip`: exactly 144 unique members, 18 complete source-plus-seven-companion sets. Every member SHA256/size 和 recomputed accepted replay key matches the manifest 和 both receipts; before/after records are identical. No missing, extra, or duplicate member. Repair1 manifest equals the actual failed-run candidate manifest; repair2 preserves every dependency binding.

Observed cache reuse: `8bca6f4eaaf1fad2ac29ab4bd808de79990e9e92-51663620999-1`, `EXACT_CACHE_HIT=false`. Lake cache replay is distinct from canonical kernel replay. Failed-build `sorryAx` diagnostics are error recovery 和 provide no accepted proof evidence.

Evidence: `/workspace/scratch/4181f83a20cc/core_run51664945422/evidence`.

没有 Lean/compiler/controller execution, remote operations, or source/workflow/manifest edits during this review. Review JSON 和 Markdown are the only files written.
