#!/usr/bin/env bash
# Adapted from the original R93 runtime setup; official pinned runtime only.
set -euo pipefail
ulimit -v 8388608
ulimit -t 1200
ulimit -c 0
export LEAN_NUM_THREADS=1
P196_ARCHIVE="$RUNNER_TEMP/serotine5-prior11-lean419-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}.tar.zst"
test ! -e "$P196_ARCHIVE"
test ! -e "$P196_TOOLCHAIN_ROOT"
test ! -e "$P196_CHECKER_SOURCE"
timeout --signal=TERM --kill-after=5s 600s curl --fail --show-error --location --connect-timeout 30 --max-time 580 --retry 2 --retry-max-time 580 https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst --output "$P196_ARCHIVE"
python3 -B - "$P196_ARCHIVE" "$P196_EVIDENCE" <<'PY'
import hashlib,json,pathlib,sys
archive,out=map(pathlib.Path,sys.argv[1:])
digest=hashlib.file_digest(archive.open('rb'),'sha256').hexdigest()
size=archive.stat().st_size
expected='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe'
receipt={'url':'https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst','archive_sha256':digest,'expected_sha256':expected,'archive_bytes':size,'expected_bytes':343842845,'status':'PASS' if digest==expected and size==343842845 else 'FAIL'}
(out/'toolchain-download.json').write_text(json.dumps(receipt,indent=2)+'\n')
if receipt['status']!='PASS':raise SystemExit('Pinned official Lean archive mismatch')
PY
mkdir -p "$RUNNER_TEMP/serotine5-prior11-toolchain-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"
timeout --signal=TERM --kill-after=5s 120s tar --zstd -xf "$P196_ARCHIVE" --directory "$RUNNER_TEMP/serotine5-prior11-toolchain-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"
python3 -B - "$P196_TOOLCHAIN_ROOT" "$P196_EVIDENCE" <<'PY'
import hashlib,json,pathlib,subprocess,sys
root,out=map(pathlib.Path,sys.argv[1:])
compiler=root/'bin/lean'
digest=hashlib.file_digest(compiler.open('rb'),'sha256').hexdigest()
expected='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
version=subprocess.check_output([str(compiler),'--version'],text=True,timeout=30).strip()
expected_version='Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)'
receipt={'lean_binary_sha256':digest,'expected_lean_binary_sha256':expected,'lean_version':version,'expected_lean_version':expected_version,'status':'PASS' if digest==expected and version==expected_version else 'FAIL'}
(out/'compiler-pin.json').write_text(json.dumps(receipt,indent=2)+'\n')
if receipt['status']!='PASS':raise SystemExit('Official compiler identity mismatch')
PY
printf '%s/bin\n' "$P196_TOOLCHAIN_ROOT" >> "$GITHUB_PATH"

export PATH="$P196_TOOLCHAIN_ROOT/bin:$PATH"
set -euo pipefail
ulimit -v 8388608
ulimit -t 1200
git init "$P196_CHECKER_SOURCE"
git -C "$P196_CHECKER_SOURCE" remote add origin https://github.com/leanprover/lean4checker
timeout --signal=TERM --kill-after=5s 180s git -C "$P196_CHECKER_SOURCE" fetch --depth=1 origin e11f65c651edd58d68ba260015d2bfde5102cd7f
git -C "$P196_CHECKER_SOURCE" checkout --detach FETCH_HEAD
test "$(git -C "$P196_CHECKER_SOURCE" rev-parse HEAD)" = e11f65c651edd58d68ba260015d2bfde5102cd7f
cd "$P196_CHECKER_SOURCE"
taskset -c "$P196_RUN_CPU" timeout --signal=TERM --kill-after=10s 1190s lake build Lean4Checker lean4checker 2>&1 | tee "$P196_EVIDENCE/checker-build.log"
git diff --exit-code HEAD --
printf 'LEAN4CHECKER=%s/.lake/build/bin/lean4checker\n' "$P196_CHECKER_SOURCE" >> "$GITHUB_ENV"
python3 -B - "$P196_CHECKER_SOURCE" "$P196_EVIDENCE" <<'PY'
import hashlib,json,os,pathlib,subprocess,sys
root,out=map(pathlib.Path,sys.argv[1:])
compiler=root/'.lake/build/bin/lean4checker'
receipt={'checker_source_commit':subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True,timeout=30).strip(),'checker_binary_sha256':hashlib.file_digest(compiler.open('rb'),'sha256').hexdigest(),'checker_build_log_sha256':hashlib.sha256((out/'checker-build.log').read_bytes()).hexdigest(),'status':'BUILT_FROM_PINNED_OFFICIAL_SOURCE'}
(out/'checker-provenance.json').write_text(json.dumps(receipt,indent=2)+'\n')
toolchain=pathlib.Path(os.environ['P196_TOOLCHAIN_ROOT'])
download=json.loads((out/'toolchain-download.json').read_text())
compiler_pin=json.loads((out/'compiler-pin.json').read_text())
runtime={'schema':'p196-hosted-pinned-runtime-v1','lean_binary':{'path':str(toolchain/'bin/lean'),'sha256':compiler_pin['lean_binary_sha256']},'checker_binary':{'path':str(compiler),'sha256':receipt['checker_binary_sha256']},'checker_source_commit':receipt['checker_source_commit'],'install_provenance':{'release_tag':'v4.19.0','source_git_commit':'6caaee842e9495688c1567e78c0e68dbb96942aa','archive_bytes':download['archive_bytes'],'archive_sha256':download['archive_sha256'],'actual_lean_version':compiler_pin['lean_version'],'actual_lake_version':subprocess.check_output([str(toolchain/'bin/lake'),'--version'],text=True,timeout=30).strip()},'checker_build_log_sha256':receipt['checker_build_log_sha256'],'workflow_commit':os.environ['GITHUB_SHA'],'workflow_run_id':os.environ['GITHUB_RUN_ID']}
path=out/'runtime-receipt.json';path.write_text(json.dumps(runtime,indent=2)+'\n')
with open(os.environ['GITHUB_ENV'],'a') as env:env.write('P196_RUNTIME_RECEIPT_SHA256='+hashlib.sha256(path.read_bytes()).hexdigest()+'\n')
PY
