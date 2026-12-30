#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SHA256SUMS
: "${CHECKER:?Provide the absolute path of the pinned lean4checker}"
: "${LOW_PROVIDER:?Provide the absolute path of the checked LowSafety object directory}"
printf '%s  %s\n' 1ffce7048c35be67a2fce4bb7e70b3f1f87042accc0bf77b0d23f7d811612952 "$LOW_PROVIDER/LowSafety.lean" fbc687fdef9f85406f59805f71f8d81295aecd6abbc41ed396b91f2dbcf1e9d9 "$LOW_PROVIDER/LowSafety.olean" | sha256sum -c -
: "${SEED_PROVIDER:?Provide the absolute path of the three checked Seed18 objects}"
: "${WIDTH_PROVIDER:?Provide the absolute path of the four checked PhysicalWidth objects}"
: "${JOIN_PROVIDER:?Provide the absolute path of the three checked exact-join objects}"
python3 - "$SEED_PROVIDER" "$WIDTH_PROVIDER" "$JOIN_PROVIDER" <<'PY'
import hashlib,json,pathlib,sys
roots=dict(zip(['seed','width','join'],map(pathlib.Path,sys.argv[1:])))
for name,row in json.load(open("evidence/receipt.json"))["provider_modules"].items():
  path=roots[row['group']]/(name+'.olean')
  if hashlib.sha256(path.read_bytes()).hexdigest()!=row['object_sha256']:
    raise SystemExit(f'Object hash mismatch for {name}')
PY
work="$(mktemp -d)"
export LEAN_PATH="$work:$here/../../../lean/.lake/build/lib/lean"
cd "$work"
for name in RelativeMask RelativeProduct InputGuardHorn InputCertificate DirectSafety BucketHorn SparseCertificate LowPropagation LowCertificate LowProjection Filter18Certificate Filter18Width Filter18Sharp Filter18TagPlan Filter18Ninety Filter18Routes PrefixBank FoldFields OrbitBank Filter18Tail Filter18Cofinal Filter18Eventually Filter18Repeat Filter18Reindex Filter18Window Filter18ActualThreshold Filter18Period Filter18Clock Filter18Sync Filter18Regular; do
  if [ "$name" = LowPropagation ]; then export LEAN_PATH="$LEAN_PATH:$LOW_PROVIDER"; fi
  if [ "$name" = Filter18Certificate ]; then export LEAN_PATH="$LEAN_PATH:$SEED_PROVIDER"; fi
  if [ "$name" = Filter18Width ]; then export LEAN_PATH="$LEAN_PATH:$WIDTH_PROVIDER"; fi
  if [ "$name" = OrbitBank ]; then export LEAN_PATH="$LEAN_PATH:$JOIN_PROVIDER"; fi
  if [ -f "$here/providers/$name.lean.in" ]; then
    cp "$here/providers/$name.lean.in" "$name.lean"
  else
    cp "$here/$name.lean.in" "$name.lean"
  fi
  cp "$here/evidence/$name/Audit.lean.in" "Audit$name.lean"
  lean -o "$name.olean" "$name.lean"
  "$CHECKER" "$name"
  lean "Audit$name.lean" > "$name.audit"
  diff -u <(sed '1d;/^real[[:space:]]/,$d' "$here/evidence/$name/audit.log" | sed '${/^[[:space:]]*$/d;}') "$name.audit"
done
printf 'Checked sources and logs in %s\n' "$work"
