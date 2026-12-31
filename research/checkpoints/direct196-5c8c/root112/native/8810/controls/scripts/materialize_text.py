#!/usr/bin/env python3
"""Materialize exact existing text only; no Lean/checker or network actions."""
import hashlib,json
from pathlib import Path
W=Path(__file__).resolve().parents[1]
P=json.loads((W/'input/materialization_plan.selected.json').read_text())
def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def exact(b,row):
    p=pin(b)
    return all(p[k]==row[k] for k in ('bytes','sha256','git_blob') if k in row)
rows=[];missing=[]
for row in P['items']:
    dest=W/row['relative_path']
    assert dest.resolve().is_relative_to(W)
    if dest.exists():
        b=dest.read_bytes()
        if not exact(b,row):
            if b.endswith(b'\n') and exact(b[:-1],row):
                dest.write_bytes(b[:-1]); b=b[:-1]
            else:
                raise ValueError('Existing input differs: '+str(dest))
        rows.append({'relative_path':row['relative_path'],'mode':'EXISTING_EXACT',**pin(b)})
        continue
    found=None
    for candidate in row.get('local_candidates',[]):
        p=Path(candidate)
        if p.is_file() and exact(p.read_bytes(),row):
            found=p;break
    if found:
        b=found.read_bytes();dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
        assert exact(dest.read_bytes(),row)
        rows.append({'relative_path':row['relative_path'],'mode':'COPIED_EXACT_LOCAL','origin':str(found),**pin(b)})
    else: missing.append(row)
result={'schema':'p196.six-continuations.text-materialization.v1','complete':not missing,'written_or_verified':rows,'missing':missing,'native_actions':0,'provider_replays':0}
(W/'input/text_materialization_result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'complete':not missing,'exact':len(rows),'missing':missing}))
