#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SHA256SUMS
: "${CHECKER:?Provide the absolute path of the pinned lean4checker}"
work="$(mktemp -d)"
export LEAN_PATH="$work:$here/../../../lean/.lake/build/lib/lean"
cd "$work"
for name in RelativeMask RelativeProduct InputGuardHorn InputCertificate DirectSafety BucketHorn SparseCertificate; do
  cp "$here/$name.lean.in" "$name.lean"
  cp "$here/evidence/$name/Audit.lean.in" "Audit$name.lean"
  lean -o "$name.olean" "$name.lean"
  "$CHECKER" "$name"
  lean "Audit$name.lean" > "$name.audit"
  diff -u <(sed '1d;/^real[[:space:]]/,$d' "$here/evidence/$name/audit.log" | sed '${/^[[:space:]]*$/d;}') "$name.audit"
done
printf 'Checked sources and logs in %s\n' "$work"
