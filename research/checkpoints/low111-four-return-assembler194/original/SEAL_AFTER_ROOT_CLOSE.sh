#!/bin/bash
set -euo pipefail
if [ "$#" -ne 6 ]; then
  printf '%s\n' 'Usage: SEAL_AFTER_ROOT_CLOSE.sh SESSION LAUNCH_RECEIPT TERMINAL_RECEIPT ROOT_STDOUT ROOT_STDERR FRESH_OUTPUT_DIRECTORY' >&2
  exit 2
fi
exec python3 /workspace/scratch/uniform-four-unrun-result-assembler194/SEAL_SERIAL_RESULT.py \
  --run-root /workspace/scratch/cap-four-unrun-generic-continuation193 \
  --config /workspace/scratch/uniform-four-unrun-result-assembler194/ASSEMBLER_CONFIG.json \
  --expected-session "$1" --launch-receipt "$2" --terminal-receipt "$3" \
  --root-stdout "$4" --root-stderr "$5" --output-root "$6"
