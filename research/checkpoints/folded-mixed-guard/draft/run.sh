#!/usr/bin/env bash
set -euo pipefail
export PATH="$PWD/../../lean-4.19.0-linux/bin:$PATH"
export LEAN_PATH="$PWD/objects:$PWD/../../decimal-relative/.work:$PWD/../../seed18-work:$PWD/../../decimal-width-five/.proof/objects:$PWD/../../decimal-audit-work/objects:$PWD/../../decimal-relative/lean/.lake/build/lib/lean"
CHECKER="$PWD/../../decimal-relative/.work/lean4checker/.lake/build/bin/lean4checker"
runtimed() {
  python3 -c 'import resource,subprocess,sys,time
resource.setrlimit(resource.RLIMIT_AS, (8589934592,8589934592))
start=time.monotonic()
p=subprocess.run(["timeout","1200"]+sys.argv[1:])
print("exit=%d seconds=%.3f maxRSS_KiB=%d"%(p.returncode,time.monotonic()-start,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
sys.exit(p.returncode)' "$@"
}
TEST=$1
LOG=logs/$2
mkdir -p "$LOG" objects
cp "$TEST.lean" "$LOG/$TEST.lean.in"
{
  lean --version
  sha256sum "$TEST.lean"
  echo "lean -j1 -o objects/$TEST.olean $TEST.lean"
  runtimed lean -j1 -o "objects/$TEST.olean" "$TEST.lean"
  sha256sum "objects/$TEST.olean"
  echo "lean4checker $TEST"
  runtimed "$CHECKER" "$TEST"
  sha256sum "objects/$TEST.olean"
  echo "lean -j1 Audit$TEST.lean"
  runtimed lean -j1 "Audit$TEST.lean"
  sha256sum "objects/$TEST.olean"
} 2>&1 | tee "$LOG/run.log"
