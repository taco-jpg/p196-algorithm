# Exact C369 Local3 on an existing local runner

## Viable route

Run the existing **run_gate.py unchanged** in a fresh detached C369 checkout, using the existing exact Lean4.19/checker cache. Keep the controller's preflight, restore, verify 和 collect stages. Replace only the GitHub execution envelope 和 branch publisher with explicit local provenance 和 lossless detached evidence custody. No source, audit, manifest, scheduler, proof limit, original-object identity, or acceptance predicate changes are needed.

This handoff is source inspection only. No Lean process, restoration, executor probe, original endpoint, commit, or ref action was performed. Root retains execution custody; the local owner should reserve this exact three-target attempt before launch.

- Exact source checkout: `1ce9da9cf063584d7947a3a33628f3c7bf1a25a4` (C369).
- Durable preservation descendant: `097abe5dabf207da25d240d54fdc8668a20e2bd6` (C370); use C369 as the actual source identity for this unchanged packet.
- Comparison base required locally: `65c04074009dfc15152cc169b9ed002d34653964`.
- Packet: `research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c364-local148189-three`.
- All **1225 manifest files** must be materialized. A full detached checkout avoids the previous sparse omission. The C369 workflow's additional sibling directory is already exact if sparse checkout is used.
- Cancelled GitHub run52653111016/job162942924621 was closed before Lean. Its IDs must never label the new local execution.

## Exact identities

| Input | Git blob | Bytes | SHA256 |
|---|---|---:|---|
| Manifest | `f7cc9fcd5eb2955cd72f7d4de9857e863e9b4a14` | 516909 | `33937a526e1eb52f779058ee46283ff0d19e74bbc9e241bb49c3329ecc6f4ceb` |
| Unchanged runner | `32644a957cf0927f84571acf2e85bb130071a653` | 55535 | `bb082393b433275abef6f4c4efcd875d7b1a0e69bd8197b73c7cec55392ab437` |
| C369 workflow | `ca9b951836b842b14dea7398b99acb66a99152ea` | 11014 | `b0e01f01d50df8490462503200647d7fed735b941936ad7a63473bc06be5e951` |
| Restore binding | `20d0efa71efe8a01a95f5e71f544f6cd77aa5396` | 24759 | `0079a34b518da46d7d530c537dbd6fdc6da73cf6ebd2b2a92bddc602fed9e4aa` |
| Restore123 provider | `1d5fa1ec63aac25274c8837ecb331a8beae44315` | 2680177 | `3b33af435f77d6fccac89f19597dec25158127cd85b0f835397b1d362ab1f978` |
| Official checker reference | `f7fb47a5ef1acc3dd90ee5b224c48920edca367b` | 233 | `e808b4d29bce71a5a8445968d830c0a92ef3a653c2ea8eca37816f0cb847a9f0` |

| Pending module | Source blob / bytes | Full audit blob / bytes | Endpoints / inputs |
|---|---|---|---:|
| ThreeTwelveNineOneGrowingIncoming | `9bb868437ce5bf1684ec2c6c8dd5fe9ae47067de` / 13082 B | `f0fbe3e171dd960e82739e8f24942ff16c181c69` / 1443 B | 3 / 19 |
| TwelveEighteenZeroSmallFourthExclusion | `58deeb73f83136882e8955410ab378d0b80ef2d1` / 13834 B | `0b4492b991b61229b1d495c0b079186e6f66d851` / 1339 B | 3 / 18 |
| FourteenEightEighteenNineExclusion | `cc832575ab6ce48bcc5d6e9e3b91affbed04582e` / 2545 B | `098cdabcc0e8501d884b031f0b9d230bc22d32d6` / 1799 B | 4 / 20 |

The complete source/audit SHA256 values, paths, full types 和 ordered applications are already in the exact manifest. The binding selects **123 restore-only originals**, **246 exact source/object members**, no traces, one tar.gz archive. Archive bytes **33628123**, SHA256 **6e72e422a20429b5d3704de68959982094c8d1d79e938d197500a8a7b7c533ec**. The exact nine ordered parts are described by `29a7596c41658e8d0b7caa47a0610680d5496bd2` / 3886 B, SHA256 `e6cf44b63e2a70ab44b20196fea5478695cf471fdb032061582e6783c54c69d9`; the member index is `7daa5b1f68517ec0d011384d9c88686a5c993eff` / 63036 B. Their paths are in the binding. They are existing Git-backed files, so restore needs no original artifact endpoint, new legacy decoder, proof replay, or fresh object construction.

The accepted FourteenEightEighteenNineTwoOlderIncoming 和 TwelveEighteenNineTenExclusion objects are among these123. They must not be rebuilt. Pending imports form a chain: ThreeTwelveNineOneGrowingIncoming → TwelveEighteenZeroSmallFourthExclusion → FourteenEightEighteenNineExclusion. The unchanged scheduler preserves failures/skips 和 permits acceptance only after all three exact stages for a target.

## Local execution envelope

Use a fresh detached C369 worktree with the comparison-base Git object available. A named branch is unnecessary. If source objects are absent, fetch only the exact source/base commit SHAs into the existing local repository; do not create or update a remote ref.

The runner supplies a real unique **local** execution token (`local-...`) 和 its actual local attempt number. The executed controller stages use opaque strings. Only the excluded publisher converts run IDs to integers. Never reuse cancelled GitHub run/job IDs.

These compatibility variables do not claim a GitHub execution. Save `local-execution-provenance.json` with `execution_backend:"local"`, `github_run_id:null`, `github_job_id:null`, `remote_ref:null`, `checkout_mode:"detached"`, actual local ID/attempt, exact source commit, observed timestamps 和 operator/cache custody. `GITHUB_REF_NAME` is only the manifest's historical configured label, not a claim of a live ref.

```bash
set -euo pipefail
# Operator-supplied existing paths and actual local execution identity:
: "${P196_LOCAL_WORKTREE:?fresh detached C369 worktree}"
: "${P196_LOCAL_TEMP:?fresh attempt directory}"
: "${P196_LOCAL_EXECUTION_ID:?actual unique local-... identifier}"
: "${P196_LOCAL_ATTEMPT:?actual local attempt number}"
: "${P196_LEAN_SYSROOT:?existing validated Lean4.19.0 root}"
: "${P196_CHECKER_CACHE:?existing complete pinned checker checkout/cache}"
case "$P196_LOCAL_EXECUTION_ID" in local-*) ;; *) exit 2 ;; esac
export GITHUB_WORKSPACE="$P196_LOCAL_WORKTREE"
export RUNNER_TEMP="$P196_LOCAL_TEMP"
export GITHUB_SHA=1ce9da9cf063584d7947a3a33628f3c7bf1a25a4
export BASE_COMMIT=65c04074009dfc15152cc169b9ed002d34653964
export GITHUB_REF_NAME=research/serotine94-ten-seventeen-one-verify-20261224
export GITHUB_RUN_ID="$P196_LOCAL_EXECUTION_ID"
export GITHUB_RUN_ATTEMPT="$P196_LOCAL_ATTEMPT"
export P196_PACKET=research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c364-local148189-three
export P196_EXPECTED_MANIFEST_SHA256=33937a526e1eb52f779058ee46283ff0d19e74bbc9e241bb49c3329ecc6f4ceb
export LEAN_NUM_THREADS=1 KERNEL_REPLAY_JOBS=1 KERNEL_REPLAY_BATCH_SIZE=1 KERNEL_REPLAY_BUDGET_MIN=19
export PYTHONDONTWRITEBYTECODE=1
unset LEAN4CHECKER GITHUB_EVENT_NAME
cd "$GITHUB_WORKSPACE"
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
if git symbolic-ref -q HEAD; then exit 2; fi
git cat-file -e "$BASE_COMMIT^{commit}"
test ! -e "$RUNNER_TEMP/r94-evidence"
mkdir -p "$RUNNER_TEMP/r94-evidence"
```

Run the exact C369 workflow's **Bind controller inputs before executing them** Python block first. It authenticates the manifest SHA, all1225 paths/bytes/SHA, non-symlink status 和 both controller syntax trees. Then:

```bash
python3 -B "$P196_PACKET/run_gate.py" preflight
python3 -B \
  research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c269-legacy-r1-transport-offline-synthetic-tests.py.txt \
  research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c269-legacy-r1-git-blob-transport.py \
  > "$RUNNER_TEMP/r94-evidence/legacy-r1-transport-synthetic-tests.json"
python3 -B "$P196_PACKET/run_gate.py" restore
```

Binding, preflight, fixture 和 restore must all pass before proof launch. Preserve each real return code 和 stdout/stderr. Restore is entirely local from the nine mounted parts; it validates all123 originals before writing the isolated read-only import overlay. It runs no accepted proof.

## Reuse exact tooling

Compiler SHA256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`; shared library SHA256 `2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d`.

Checker **154840392 B**, SHA256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`, source commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`, toolchain `leanprover/lean4:v4.19.0`.

Use the already validated complete cache, including the checker's `.lake/build/lib/lean` library. Retain its existing complete cache manifest/custody receipt. Materialize it at the controller's fixed worktree path:

```bash
export LEAN_SYSROOT="$P196_LEAN_SYSROOT"
export PATH="$LEAN_SYSROOT/bin:$PATH"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean:$LEAN_SYSROOT/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
P196_CHECKER_DEST="$GITHUB_WORKSPACE/lean/.lake/lean4checker"
test ! -e "$P196_CHECKER_DEST"
mkdir -p "$P196_CHECKER_DEST"
cp -a --reflink=auto "$P196_CHECKER_CACHE/." "$P196_CHECKER_DEST"
export LEAN4CHECKER="$P196_CHECKER_DEST/.lake/build/bin/lean4checker"
```

Do not call `run_gate.py official_checker` with that cache mounted: its literal implementation asserts the directory is absent 和 performs a fresh tooling checkout/build. The minimum reuse adaptation is a fresh `official-checker-identity.json`, derived from observed executable bytes/SHA 和 bound to the exact historical four-field identity233B in `evidence/c359-local148189-four/run-52640790880-1/official-checker-identity.json`. The source-commit attribution is inherited from that authenticated identical binary, not an invented new build.

Also write fresh `runtime-identity.json` after verifying both hashes 和 exact version `Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)`. Add `tooling-reuse.json` containing the complete cache custody pin, fresh observations, `download_performed:false` 和 `checker_build_performed:false`. Do not fabricate download/build logs. The unchanged verify function requires the identity 和 actual binary, not a fresh build log; collect's documentary build-log name is explicitly qualified by this reuse sidecar.

## Run the unchanged strict gate once

```bash
P196_VERIFY_RC=0
python3 -B "$P196_PACKET/run_gate.py" verify \
  > "$RUNNER_TEMP/r94-evidence/local-verify-console.log" 2>&1 \
  || P196_VERIFY_RC=$?
P196_COLLECT_RC=0
python3 -B "$P196_PACKET/run_gate.py" collect \
  > "$RUNNER_TEMP/local-collect-console.log" 2>&1 \
  || P196_COLLECT_RC=$?
cp "$RUNNER_TEMP/local-collect-console.log" \
   "$RUNNER_TEMP/r94-evidence/local-collect-console.log"
```

The unchanged runner enforces one CPU affinity, **8 GiB address space**, **64 MiB stack**, **1200 CPU seconds 和 1200 wall seconds per stage**, one Lean thread, `warningAsError`, `autoImplicit=false`, `Elab.async=false`, full imported-type examples 和 exact axiom queries. Existing source heartbeats remain literal. `LEAN_PATH` is the isolated restored-object directory plus the pinned official checker library.

Every accepted target requires compile → same-object official replay → full imported-type audit. The scheduler quarantines failed/partial objects 和 records skipped dependants. Preserve the first exact attempt; never rerun a completed target merely because the batch is incomplete.

## Preserve originals without the finite-branch publisher

Skip `persist.py`: it requires a push event, the live finite ref, same-ref compare/push 和 numeric GitHub IDs. Local3 native success does not depend on that publication mechanism.

After collect finishes, write `local-outcomes.json` with all actual stage return codes, local execution identity, source SHA 和 the observed state. Keep controller-produced receipts byte-for-byte. Do not rewrite their compatibility `run_id` fields, claim a GitHub job, synthesize a publication-success receipt, or turn failed/skipped phases into passed outcomes.

Preserve the **entire** `$RUNNER_TEMP/r94-evidence` directory, including all `target-work/{sources,objects,audits}`, complete control copies, original-transport-history, compile/replay/audit logs 和 JSON receipts, acceptance files, dependency-scheduler, failures/skips/quarantined artifacts, import-intake/postcheck, provenance, tooling-reuse 和 consoles. Existing collect deliberately omits only the duplicate154MB checker binary; retain its exact identity/cache custody externally.

Produce a final exhaustive size/SHA256 index **after** local-outcomes 和 the collect console are added; keep the original controller `SHA256SUMS.json` unchanged. Archive every evidence file with no mathematical omission, hash the archive, 和 split it into bounded parts if required by the existing detached exporter. Preserve the full index, archive parts, all readable original receipts/source/audit bytes 和 an explicit LOCAL_PUBLICATION record in an immutable detached commit through the owner's existing exporter. No branch ref is required. Keep the complete local originals until every remote part/index is read back exact.

New local acceptance intake must recognize `execution_backend:local` 和 the explicit tooling-reuse receipt instead of demanding GitHub run metadata or a fabricated download/build. Its mathematical admission remains unchanged: final ledger target row **ACCEPTED**, `global_integrity_confirmed:true`, no `global_failure`, all three actual stages passed on the same source/object, matching audit/axioms, exact source commit/local attempt, 和 final `import-postcheck.json` passed. A cancelled or incomplete batch is never blanket acceptance.

## Inspected read sites

- Current wrapper32644: environment/bootstrap1–83, preflight249–283, restore410–471, unchanged verify473–711, collect713–742, CLI744–756.
- Inherited core47e9: active-tree45–57; local archive5849–5901; exact dependency check7240–7273; capped process runner7274–7302; runtime7303–7312; fresh-only checker builder7313–7326; isolated proof environment7327–7332.
- Publisher44df: mandatory push/ref checks81–100, integer run IDs130, nonforce push161. It is excluded from the local envelope.
- Actual C369 workflowca9b: complete binding block, exact synthetic fixture, restore 和 proof commands, collection ordering.

Root95's issue505 comment8112003308, observed updated2026-12-30T01:31:49Z, reports functioning exact Lean/checker local custody. Root's comment8105633248, observed updated2026-12-30T01:32:05Z, requests this exact C369 Local3 execution. These are coordination evidence, not a new runtime probe.
