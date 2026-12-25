#!/usr/bin/env python3
"""Copy exact absent E8 publication bytes into an isolated main worktree."""
import hashlib
import json
import os
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent
SOURCE = Path('/workspace/library-files/.scratch-e8-public-native10-continuation')
DEST = Path('/workspace/library-files/.scratch-e8-main-integration-v1')
COMPARISON = HERE / 'MAIN_PATH_COMPARISON.json'
RECEIPT = HERE / 'COPY_NONWORKFLOW_RECEIPT.json'
assert not RECEIPT.exists()
raw = COMPARISON.read_bytes()
data = json.loads(raw)
assert data['base_commit'] == 'ea8c5207a8efd4a57f02635ca548d110665ac9e3'
assert data['source_commit'] == '8f8cfebc493bf193cd3d1325a00d1729aac4bba4'
assert all(x['status'] == 'absent' for x in data['files'])
selected = [x for x in data['files'] if not x['path'].startswith('.github/workflows/')]
result = {'schema':'e8-main-additive-exact-copy-v1','status':'STARTED',
          'base_commit':data['base_commit'],'source_commit':data['source_commit'],
          'comparison_sha256':hashlib.sha256(raw).hexdigest(),
          'source_root':str(SOURCE),'isolated_worktree':str(DEST),
          'excluded_pending_workflow_review':9,'files':[],
          'proof_calls':0,'ref_mutations':0}
start = time.monotonic()
try:
    for row in selected:
        rel = Path(row['path'])
        assert not rel.is_absolute() and '..' not in rel.parts
        assert row['published']['kind'] == 'blob'
        mode = row['published']['mode']
        assert mode in ('100644','100755')
        src, dst = SOURCE/rel, DEST/rel
        assert not src.is_symlink() and src.is_file()
        assert not dst.exists() and not dst.is_symlink()
        for parent in [dst.parent, *dst.parent.parents]:
            if parent == DEST.parent: break
            assert not parent.is_symlink()
        size = src.stat().st_size
        sh = hashlib.sha256()
        gh = hashlib.sha1(b'blob '+str(size).encode()+b'\0')
        dst.parent.mkdir(parents=True,exist_ok=True)
        with src.open('rb') as fi, dst.open('xb') as fo:
            while True:
                block = fi.read(1024*1024)
                if not block: break
                sh.update(block); gh.update(block); fo.write(block)
        assert gh.hexdigest() == row['published']['git_blob'], row['path']
        os.chmod(dst,0o755 if mode=='100755' else 0o644)
        result['files'].append({'path':row['path'],'bytes':size,
                                'sha256':sh.hexdigest(),'git_blob':gh.hexdigest(),'mode':mode})
    result.update(status='EXACT_ABSENT_PATHS_COPIED',file_count=len(result['files']),
                  total_bytes=sum(x['bytes'] for x in result['files']))
except BaseException as exc:
    result.update(status='FAILED_PARTIAL_COPY_PRESERVED',error=repr(exc))
    raise
finally:
    result['seconds']=time.monotonic()-start
    RECEIPT.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='files'},sort_keys=True))
