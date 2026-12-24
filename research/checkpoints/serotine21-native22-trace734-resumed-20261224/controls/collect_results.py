#!/usr/bin/env python3
"""Retain actual target results on success or failure, never inherited binaries."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import stat

work = Path(os.environ['P196_CI_WORK']).resolve()
results = Path(os.environ['P196_CI_RESULTS']).resolve()
results.mkdir(parents=True, exist_ok=True)
gate = work / 'gate'
for name in ['logs', 'audits']:
    source = gate / name
    if source.is_dir():
        shutil.copytree(source, results / name, dirs_exist_ok=True)
for name in ['GATE_RESULT.json', 'RESTORATION_COMPLETE.json']:
    source = gate / name
    if source.is_file():
        shutil.copyfile(source, results / name)
obj = gate / 'objects/P196/FoldedDFAMonitor/Native22Refutation/SavedRup19528_19591OriginalTrace.olean'
if obj.exists():
    assert not obj.is_symlink() and stat.S_ISREG(obj.lstat().st_mode)
    target = results / 'objects' / obj.name
    target.parent.mkdir(exist_ok=True)
    os.link(obj, target)
records = []
for path in sorted(results.rglob('*')):
    if path.is_dir():
        continue
    assert not path.is_symlink() and stat.S_ISREG(path.lstat().st_mode)
    with path.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    records.append({'path': path.relative_to(results).as_posix(), 'bytes': path.stat().st_size, 'sha256': digest})
report = {'schema': 'p196-r21-trace734-actual-artifact-inventory-v1', 'files': records,
          'proof_acceptance_inferred_by_collection': False, 'inherited_objects_exported': 0,
          'target_object_preserved': obj.exists()}
(results / 'artifact_manifest.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
