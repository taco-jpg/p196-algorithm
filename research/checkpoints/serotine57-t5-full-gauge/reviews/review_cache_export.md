# Independent cache-export control review

Status: **PASS — static review, no blocking defect found.** Cache restoration, API authentication, export execution, compilation, kernel replay, 和 mathematical acceptance remain unexecuted by this reviewer.

Reviewed immutable byte identities:

| Input | SHA256 |
|---|---|
| `export_cache.py` | `443ccb0b3525f3204552798415600e9ae9d27c1888bb51392b39812c5317b3d5` |
| `input-manifest.json` | `7e789e96a3ef3f37fa883a9961b61617e8b6ccef71b724d2b79ca7f818a36df1` |
| `resolved-workflow.template.yml.txt` | `6f73f18ba664e412f7176df9e214b8d07227ece08cffafc858523a7de6b08fa6` |
| Payload workflow | `6dbb384023b80c771e893fdbed711c1f56f37d24d029a72ba3c259d5becb28e6` |
| `preparation.json` | `29865e314042edcb7b2da69c3f45bbb3d4539978460875255dd155c43b778991` |

## Scope confirmed

The three payload files add only the researcher57 workflow, exporter, 和 input manifest. The push trigger requires `ci/serotine57-t5-gauge`; token permissions grant only `contents: read` 和 `actions: read`. Both checkouts disable credential persistence. The second checkout pins `92af573a93dc23479019fd189ca711318fb086a1`.

The workflow restores the complete existing `lean/.lake` cache into its isolated GitHub runner. It then packages exactly 38 selected P196 source/object/trace triples, the original ledger, toolchain text, 和 evidence. It does **not** export a standalone Lean environment: Mathlib/core/vendor dependencies are outside the selected module packet. Runner checkout/cache restoration 和 own temporary output/artifact writes are expected; source/object/trace inputs are only read after restoration. No shared checkout, peer branch, main branch, source file, cached input, or acceptance ledger is modified by the exporter. No cache-saving action exists.

The exporter has one subprocess form: `git -C <workspace> rev-parse HEAD`. Both inline workflow Python blocks likewise contain no proof process. API requests are restricted to three fixed GitHub GET endpoints: original run, original job, original receipt blob. No compiler, Lean kernel checker, proof verifier, dependency builder, installer, or cache-saving command is invoked.

All 71 inherited workflows at parent review base `5e2c65788a842d3848ce9f3319e04894f2a3d1cb` were read for push triggers. Their push branches exclude `ci/serotine57-t5-gauge`; standard verification is main-only. This trigger observation is scoped to that exact base; a different commit base requires checking any added/changed workflows.

## Binding confirmed

An independent read/hash pass matched the exact 4,009,636-byte original receipt (`SHA256 8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d`, Git blob `fe957dc781a172e73ced728f21e2f10a62d5a337`) to the manifest. All 38 selected source byte hashes, source sizes, direct P196 import lists, transitive closure, topological order, 和 accepted kernel keys matched local accepted source bytes 和 that receipt. The receipt records passed rules/build/kernel/axiom phases, 6,784 selected/replayed modules, 和 zero incomplete replay modules.

Exporter bytes match the manifest seal. Payload exporter/manifest match their prepared originals. Replacing the workflow's unique manifest digest with `__MANIFEST_SHA256__` produces the exact sealed template. The workflow preserves these controls outside the source checkout before switching to the accepted commit. The runtime exporter rechecks its own bytes, manifest digest, source commit, toolchain, source hashes, receipt hash/blob identity, selected source/key bindings, exact cache hit, 和 restored ledger keys.

The original acceptance key formula in `tools/verify.py` is `SHA256(toolchain.strip().encode() || olean_bytes || trace_bytes)`; the exporter uses the same formula with the pinned stripped toolchain text. The original run/job identity, successful proof job, verification/evidence/cache-save steps, 和 expected overall failed workflow conclusion are checked at runtime. This review did not perform those network reads; a missing or changed record causes a failed export rather than acceptance.

Exact cache primary/matched keys 和 `cache-hit == true` are mandatory. A cache miss, prefix fallback, failed binding, failed restoration, byte mismatch, malformed receipt, or changed input cannot produce `EXACT_ACCEPTED_IMPORTS_EXPORTED`. Failure/outcome artifacts remain distinct from a success result. Packaging re-reads its archive members 和 source/cache inputs before writing the success result.

## Acceptance boundary

This packet transports previously accepted dependency bytes. It creates no replay ledger entry 和 confers no acceptance on `X07FiveReturnFullGauge` or the four new source-only modules. Cache availability, actual job completion, artifact contents, 和 subsequent Lean verification need their actual execution receipts. No proof process, network request, Git mutation, or cross-owner write was performed by this reviewer; only this review file was added.
