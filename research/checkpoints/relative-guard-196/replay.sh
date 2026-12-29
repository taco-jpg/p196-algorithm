#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SHA256SUMS
: "${CHECKER:?Provide the absolute path of the pinned lean4checker}"
: "${LOW_PROVIDER:?Provide the absolute path of the checked LowSafety object directory}"
printf '%s  %s\n' 1ffce7048c35be67a2fce4bb7e70b3f1f87042accc0bf77b0d23f7d811612952 "$LOW_PROVIDER/LowSafety.lean" fbc687fdef9f85406f59805f71f8d81295aecd6abbc41ed396b91f2dbcf1e9d9 "$LOW_PROVIDER/LowSafety.olean" | sha256sum -c -
work="$(mktemp -d)"
export LEAN_PATH="$work:$here/../../../lean/.lake/build/lib/lean"
cd "$work"
for name in RelativeMask RelativeProduct InputGuardHorn InputCertificate DirectSafety BucketHorn SparseCertificate LowPropagation LowCertificate; do
  if [ "$name" = LowPropagation ]; then export LEAN_PATH="$LEAN_PATH:$LOW_PROVIDER"; fi
  cp "$here/$name.lean.in" "$name.lean"
  cp "$here/evidence/$name/Audit.lean.in" "Audit$name.lean"
  lean -o "$name.olean" "$name.lean"
  "$CHECKER" "$name"
  lean "Audit$name.lean" > "$name.audit"
  diff -u <(sed '1d;/^real[[:space:]]/,$d' "$here/evidence/$name/audit.log" | sed '${/^[[:space:]]*$/d;}') "$name.audit"
done
printf 'Checked sources and logs in %s\n' "$work"
