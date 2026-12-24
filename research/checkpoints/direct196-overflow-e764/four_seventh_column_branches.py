"""Fresh width7 targets only. Untrusted until Lean and short-width checks."""
import gzip
import json
import sys
from pathlib import Path
from two_overflow_inverse_branches import probe
sys.setrecursionlimit(30000)
dest = Path(__file__).with_suffix('.json')
if dest.exists():
    raise SystemExit('Saved output exists: resume its frontier; do not rerun roots.')
out = dict(status='COMPUTATION_ONLY', issue_comment=8027228109,
           owner='root/e764', max_new_rows_per_root=10000, probes=[])
for a in (0,11):
    for b in (0,11):
        root = (11,0,11,0,0,a,b)
        p = probe(root)
        out['probes'].append(p)
        raw = (json.dumps(out,indent=2)+'\n').encode()
        dest.write_bytes(raw)
        dest.with_suffix('.json.gz').write_bytes(gzip.compress(raw,mtime=0))
        print(json.dumps(dict(root=root,status=p['status'],rank=p['rank'],
            rows=len(p['rows']),cycle_length=len(p['cycle'])-1 if p['cycle'] else None,
            entry_length=len(p['entry_stack']))),flush=True)
