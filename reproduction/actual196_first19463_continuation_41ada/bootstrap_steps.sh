#!/usr/bin/env bash
# Shared restoration-only fragment. The caller pins this file before invocation.
set -euo pipefail
: "${BOOTSTRAP_PACKAGE:?}"
: "${BOOTSTRAP_DOWNLOAD_HELPER:?}"
: "${BOOTSTRAP_ARTIFACT_DIRECTORY:?}"
: "${GH_TOKEN:?}"
test "${GITHUB_ACTIONS:-}" = true
test "${GITHUB_RUN_ATTEMPT:-}" = 1
python3 - "$BOOTSTRAP_PACKAGE" "$BOOTSTRAP_DOWNLOAD_HELPER" <<'PY'
import hashlib,pathlib,sys
if not __debug__: raise RuntimeError('Python optimization is forbidden')
p=pathlib.Path(sys.argv[1]);h=pathlib.Path(sys.argv[2])
pins={h:'849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a',
      p/'restore_bootstrap.py':'130a4d29189ccb4cff8609a8d2d7a6bffdae80c9b6c038fa0177734cb1644aa5',
      p/'restore_completed_increments.py':'6914a27cb3f328e7b0add8b103e414cb0c5c5a4303e412d4fd92e6ea6c2f2637'}
for path,sha in pins.items():
    if hashlib.sha256(path.read_bytes()).hexdigest()!=sha:
        raise RuntimeError('Frozen restoration helper differs: '+str(path))
PY
python3 -E "$BOOTSTRAP_DOWNLOAD_HELPER" --package "$BOOTSTRAP_PACKAGE" --output-directory "$BOOTSTRAP_ARTIFACT_DIRECTORY"
sudo install -d -o "$(id -u)" -g "$(id -g)" /workspace/scratch
python3 -E "$BOOTSTRAP_PACKAGE/restore_bootstrap.py" --artifact-directory "$BOOTSTRAP_ARTIFACT_DIRECTORY" --small-bundle "$BOOTSTRAP_PACKAGE/archives/p196_41ada_pattern24507_bootstrap_imports.tar.gz"
python3 -E "$BOOTSTRAP_PACKAGE/restore_completed_increments.py" --archive-directory "$BOOTSTRAP_PACKAGE/archives"
