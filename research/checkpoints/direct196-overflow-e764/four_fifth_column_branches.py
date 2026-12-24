"""Four newly assigned fifth-column targets; existing probes are not rerun."""
import json
import sys
from pathlib import Path
from two_overflow_inverse_branches import probe
sys.setrecursionlimit(30000)
out = dict(status='COMPUTATION_ONLY', prior_issue_comment=8027228109, probes=[])
for root in [(11,0,11,0,0),(11,0,11,0,11),(11,0,11,11,0),(11,0,11,11,11)]:
    p = probe(root)
    out['probes'].append(p)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(root=root,status=p['status'],rank=p['rank'],rows=len(p['rows']),
                         cycle_length=len(p['cycle'])-1 if p['cycle'] else None,
                         entry_length=len(p['entry_stack']))),flush=True)
