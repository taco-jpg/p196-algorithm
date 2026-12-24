#!/usr/bin/env bash
# Source preparation only; the root coordinator owns every eventual execution.
set -euo pipefail
recovery_runner_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
recovery_cpu="$(python3 -I -c 'import os; print(min(os.sched_getaffinity(0)))')"
ulimit -v 2097152
ulimit -t 1200
export P196_FIXED19_AGGREGATE_GUARD=1200
export PYTHONDONTWRITEBYTECODE=1
exec taskset -c "$recovery_cpu" timeout --signal=TERM --kill-after=5s 1195s \
  python3 -B "$recovery_runner_dir/restore_fixed19.py" "$@"
