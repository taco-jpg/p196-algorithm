#!/usr/bin/env bash
# Regenerate a width-K rank certificate with Agent #124's archived gen_code4.py (copied in repro/)
# and install it at the exact destinations in docs/history/physical_migration.json.
# The Short and Final modules of gen_code4.py are not installed: the 196 endpoint used here,
# Sprint.Agent02.no_196_of_entry_long, needs only the long rows (RowsClosed) and the entry check.
# Usage: install_cert.sh K PREFIX[,PREFIX...] TAG NAMESPACE_SUFFIX [adapter options]
#   install_cert.sh 8 2342 S2K8 CertK8
#   install_cert.sh 8 9149,6676 S2K8B CertK8B
set -euo pipefail
HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO="$HERE"
while [[ ! -f "$REPO/lean/lean-toolchain" || ! -f "$REPO/tools/verify.py" ]]; do
  if [[ "$REPO" == / ]]; then
    printf '%s\n' "Repository root not found from $HERE" >&2
    exit 1
  fi
  REPO="$(dirname -- "$REPO")"
done
if [[ $# -lt 4 ]]; then
  printf '%s\n' 'Usage: install_cert.sh K PREFIX[,PREFIX...] TAG NAMESPACE_SUFFIX [--output-root LEAN_ROOT] [--migration-map MANIFEST]' >&2
  exit 2
fi
K=$1; P=$2; TAG=$3; NS=$4
shift 4
ADAPTER_OPTIONS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --output-root|--migration-map)
      if [[ $# -lt 2 ]]; then
        printf 'Missing value for %s\n' "$1" >&2
        exit 2
      fi
      ADAPTER_OPTIONS+=("$1" "$2")
      shift 2
      ;;
    *)
      printf 'Unsupported adapter option: %s\n' "$1" >&2
      exit 2
      ;;
  esac
done
ADAPTER="$HERE/install_generated_certificate.py"
# Reject unsupported configurations or missing maps before expensive generation.
python3 -I "$ADAPTER" preflight --repository "$REPO" --width "$K" --prefixes "$P" --tag "$TAG" --namespace "$NS" "${ADAPTER_OPTIONS[@]}"
OUT=$(mktemp -d)
trap 'rm -rf -- "$OUT"' EXIT
python3 -I "$HERE/../repro/gen_code4.py" "$K" "$OUT" "$P" --tag "$TAG"
# one module per entry (each width-8 entry check needs about 5 GB)
# Split while filenames and imports still have their original generator identities.
python3 -I "$HERE/split_entries.py" "$OUT/A124${TAG}Entries.lean"
python3 -I "$ADAPTER" install --repository "$REPO" --width "$K" --prefixes "$P" --tag "$TAG" --namespace "$NS" --generated "$OUT" "${ADAPTER_OPTIONS[@]}"
