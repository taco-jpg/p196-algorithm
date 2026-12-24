# Isolated hosted OriginalThird gate

Status: source preparation only. The hosted gate has not run. Pure input validation passed for the complete frozen archive without extracting objects or starting any subprocess. OriginalThird remains an uncompiled candidate at this checkpoint; P196 remains unresolved.

## Frozen mathematical scope

The only new proof target is `P196.X07FourStep.OriginalThird`, source SHA256 `d67cb86eb367448a6c483bb21a053b4d62570b867d5d333661fb1c73dc2e721b`, 20,689 bytes. Its 25 public endpoints are listed, in order, in `gate_contract.json`. The input reuses exactly 33 already accepted source/object pairs. No dependency proof is rebuilt or credited as a new result.

This target binds the ordinary third iterate of both original X07 families to the existing arithmetic obstruction, excluding every larger repunit factor at that time. The intended theorem has no target `Guarded` premise. Its formal statement, Lean elaboration, kernel replay 和 imported axiom audit still require the actual hosted gate. This finite-time result would not decide P196. The broader first-return consumer is outside this gate.

The original local plan remains unchanged at SHA256 `f5bcfd5342cde74e935cb35ddf4586712498d200bfbc4affc5c2ae5836eda70c`. This packet does not replace a local native reservation or claim the repository's canonical `verify.py` gate.

## Files

| File | Role |
| --- | --- |
| `gate_hosted_third.py` | Input validation, isolated tool setup, strict target compilation, same-object official replay, exact 25-endpoint imported audit |
| `hosted-original-third.yml` | Inactive Actions template, to be installed by the root coordinator as `.github/workflows/serotine19-hosted-original-third.yml` |
| `gate_contract.json` | Frozen target, import hashes, endpoint order, official tool pins, limits |
| `input-manifest.template.json` | Original input-manifest contract; intentionally unchanged after packaging |
| `required-input-paths.json` | All 67 original local-to-archive mappings for 33 source/object pairs plus the target source |
| `input-commit.json` | Root-owned pointer to the already uploaded frozen input commit |
| `reviews/input-validation/attempt001/` | Actual archive validation receipt, literal input manifest, runner/contract snapshots; no proof process |

The contract/template SHA256 is `c07f7344a11e0754019a383884e19bcb1addb1a0e7ac2db4d6c722e3ec9af3b4`. Required proof payload bytes total 39,056,769 before compression. The archive additionally contains 175 evidence files 和 one genuine trace, for 244 regular members including `input-manifest.json`.

## Frozen archive transport

Input commit: `eee09b28acb94114bf04b7c4036b2d666859ec65`.

Both parts live directly under `research/checkpoints/serotine19-x07-hosted-third` in that commit. The bootstrap downloads public immutable raw URLs, verifies each part, concatenates them in the following order, then verifies the whole archive before any extraction.

| Filename | Bytes | SHA256 |
| --- | ---: | --- |
| `OriginalThird_Hosted_Inputs_20261224.tar.gz.part001` | 6,300,000 | `c78bf8b9401a76871c37de6ed020e833bbac77d176708d4245f0d58926da4399` |
| `OriginalThird_Hosted_Inputs_20261224.tar.gz.part002` | 6,766,561 | `acae78f9d2218786030dc4f145b0b8c3cc19f2f294dec77fc46879ed4715e0b0` |
| Reassembled `OriginalThird_Hosted_Inputs_20261224.tar.gz` | 13,066,561 | `d2ea756b3c5023a6f50910a03ce64b040e772d966ae82713ddf90f576912a1f8` |

The literal input-manifest SHA256 is `dc568a432b885eccf702efd3d6024cee7c81b78f7352a369145352831bbce792`.

`accepted_receipts` retains the original provenance-relative paths. Their actual archive copies are the correspondingly named `evidence/<original-path>` files, declared in `evidence` with byte counts 和 hashes. The validation hashes those copies without trying to import them. There is no extra Lean search path for evidence, source provenance, or the checker project.

## Hosted execution boundary

The inactive workflow has a push trigger for exactly `research/serotine19-x07-original-third-20261224`, restricted to this checkpoint prefix 和 the one installed workflow file. A manual dispatch trigger supports later reruns after registration. The coordinator must resolve the external ref-retirement hold before installing/publishing that workflow; creating this template performs no Git mutation or launch. The root coordinator selected this literal push route because a brand-new workflow with only `workflow_dispatch` is not initially available when absent from the default branch. [GitHub's dispatch documentation](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/manually-run-a-workflow) explains the registration requirement.

The workflow has only `contents: read`, no named-secret references, no checkout credentials, no write-back, 和 no inherited proof-process environment. Public source downloads require exact Git commits. Unspecified token permissions are disabled under the explicit permission map. [GitHub's permissions reference](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#permissions) documents that behavior.

The final artifact upload uses the official Node 24 `actions/upload-artifact` source at commit `cf430e030ddbb5b0abf93d22962f4752f3646cd9` (v7.0.2), with `if: always()`, a unique run/attempt name, 和 no overwrite. The [pinned action definition](https://github.com/actions/upload-artifact/blob/cf430e030ddbb5b0abf93d22962f4752f3646cd9/action.yml) was read during preparation. Runtime artifact transport uses the platform's ordinary artifact mechanism; proof processes receive no platform credential variables.

## Tool setup 和 verification stages

The runner downloads the official Linux x86_64 Lean 4.19.0 release. It checks the entire archive SHA256 `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`, archive size 343,842,845 bytes, compiler SHA256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`, 和 exact Lean/Lake version output. The [official release](https://github.com/leanprover/lean4/releases/tag/v4.19.0) supplies the archive.

The checker is built from [official source commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f). The checkout's actual commit, seven exact source/configuration pins, empty package-dependency manifest, resulting executable hash, size, commands, timings 和 raw logs are recorded. No old 147.67 MiB checker binary is packaged. The new binary is **not assumed** to equal the prior accepted executable SHA256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`.

The build command is `lake --no-cache --no-ansi build lean4checker`. Lean 4.19's actual [Lake option parser](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/src/lake/Lake/CLI/Main.lean) has no `-j` option. One-CPU affinity 和 `LEAN_NUM_THREADS=1` therefore control this engineering setup; no unsupported Lake flag is passed. Setup has an aggregate 1,200-second wall deadline. The compiler, replay 和 audit each have separate 1,200-second wall limits. Each child inherits one-CPU affinity 和 a 2 GiB address-space limit per process; CPU limits are also recorded per process. These are process limits, not a claim of an aggregate memory cgroup.

All accepted `.olean` files are restored as regular files alongside their sources in one real `input/lean` directory. `LEAN_PATH` contains that sole project root. The official standard library is located through the pinned `LEAN_SYSROOT`. There is no overlay tree, no namespace symlink, 和 no path containing a competing copy of the target. Hashes of all accepted source/object pairs are checked before compilation 和 after every proof stage.

The proof stages are strict fresh compilation with `-j1 -DElab.async=false -DwarningAsError=true`; the pinned official checker directly replays the exact new object; an importing source runs the 25 explicitly named `#print axioms` commands. Acceptance requires the exact endpoint identities in order 和 only `propext`, `Classical.choice`, or `Quot.sound`. A replay/audit failure cannot become `PASS_SCOPED`.

Every stage persists a RUNNING record before process launch, then saves its exit status, command, limits, elapsed time, raw log hash 和 failure reason. Timeout cleanup terminates the stage process group. Source, contract, manifest, imported audit source 和 any produced target object survive failed attempts in the output artifact. A retained failed object is explicitly marked unaccepted. The final receipt always keeps `canonical_gate: false` 和 `p196_decided: false`.

## Local preparation checks

The saved runner passed Python AST parsing. The workflow passed YAML parsing, literal trigger/permission checks, bootstrap Python AST parsing, 和 runner hash consistency. `--validate-only` passed the real frozen archive with no restoration, tool installation, subprocess, Lean elaboration, kernel replay, or axiom audit. Its terminal status is `PASS_INPUT_VALIDATION_ONLY`, not a mathematical acceptance status.
