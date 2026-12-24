# Cache-export workflow repair review

Status: **PASS — static delta review; no blocking defect found in the repair.**

The original workflow was rejected before any job in run `51649808584`; `failed_attempts/run51649808584/failure-evidence.json` preserves the empty job observation 和 failed commit `20cff94e2ca0c3db055038fdea670c1db8b20e4c`. The prior static review missed the unavailable `runner` context under job-level `env`.

The exact workflow delta removes the two job-level `${{ runner.temp }}` expressions 和 adds an initial Bash step that appends task-specific paths derived from quoted `$RUNNER_TEMP` to quoted `$GITHUB_ENV`. Subsequent steps receive the same intended dedicated runner temporary directories. No other workflow body changes occur, apart from the renewed manifest digest.

The manifest delta changes only `workflow_template_sha256`. All 38 accepted import bindings, original source/run/job/receipt/cache pins, exporter bytes, source checkout, proof-execution exclusions, permissions, branch trigger, cache action, resource scope, failure-artifact retention, 和 no-save policy remain unchanged. The added step writes runner environment configuration; it introduces no native proof process, external mutation, shared-cache write, or cross-owner write.

Independently checked renewed seals:

| Input | SHA256 |
|---|---|
| Exporter, unchanged | `443ccb0b3525f3204552798415600e9ae9d27c1888bb51392b39812c5317b3d5` |
| Manifest | `7e42a94b8a299317ff307aeec9f2d32894503649f1904a2801342e56aa22c2bd` |
| Resolved workflow template | `8d856f327bf32b3b217f9227bf5d3bf5c6e6b365cf9ae06905b6e1ebab57e845` |
| Payload workflow | `0f481bc8455a7b76b67f0a1dbf0b79971471cad08d608806dc70b8a91fd06785` |

Payload exporter 和 manifest copies match their prepared originals. Substituting the manifest digest into the resolved template produces the exact payload workflow. Runtime acceptance, restoration, 和 export still require their actual receipts. No network request, native process, Git/ref mutation, or workflow dispatch was performed by this reviewer.

The new isolated proof gate's source-only freeze must pin the renewed accepted manifest. The gate owner was notified; a freeze retaining the previous manifest digest would correctly reject this export.
