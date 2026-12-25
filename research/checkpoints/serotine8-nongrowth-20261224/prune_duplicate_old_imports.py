#!/usr/bin/env python3
"""Remove only exact duplicate old preparation imports, retaining originals."""
import hashlib
import json
import shutil
from pathlib import Path

CP=Path(__file__).resolve().parent
receipt=CP/'duplicate_old_import_cleanup_02.json'
if receipt.exists():raise SystemExit('Cleanup already recorded; do not repeat.')
retained=CP/'standalone_oddcount_staging/preflight/accepted_imports'
old_roots=[CP/x/'accepted_imports' for x in [
 'standalone0110_staging/preflight',
 'standalone1110_staging/independent_preflight',
 'standalone_original1110_staging/preflight']]
deleted=[];unmatched=[];before=shutil.disk_usage(CP).free
for old in old_roots:
    for q in sorted(old.rglob('*')):
        if not q.is_file() or q.is_symlink():continue
        rel=q.relative_to(old); keep=retained/rel
        if not keep.is_file() or keep.is_symlink():
            unmatched.append(str(q.relative_to(CP)));continue
        a=q.read_bytes();b=keep.read_bytes()
        if a!=b:
            unmatched.append(str(q.relative_to(CP)));continue
        deleted.append(dict(removed=str(q.relative_to(CP)),
            retained=str(keep.relative_to(CP)),bytes=len(a),sha256=hashlib.sha256(a).hexdigest()))
        q.unlink()
data=dict(schema='p196-byte-identical-old-preflight-import-cleanup-v1',
    deleted_count=len(deleted),bytes_removed=sum(x['bytes'] for x in deleted),
    retained_root=str(retained.relative_to(CP)),unmatched_preserved=unmatched,
    free_before=before,free_after=shutil.disk_usage(CP).free,files=deleted,
    qualification='Only local byte-identical imported copies were removed. Current preparation, every unique file, all archives, sources, proof receipts and remote originals remain untouched.')
receipt.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({k:v for k,v in data.items() if k!='files'}))
