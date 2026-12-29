"""Invoke the two immutable peer validators with explicit schema adapters."""
import copy,hashlib
from pathlib import Path
def verify_source_peers(C,W,exact,need):
 W=Path(W)
 for name,want in [('source_peer_four.py','6c9ace52f7a7029a80785cf70a3b5e4677c6de0b6d5e950ddc443ab7d7b77100'),('source_peer_late_early.py','e7727f0ac51672217fb7cfe0274e330e980f3d64e02580d32b6a7624bf690d78')]:
  need(hashlib.sha256((W/'controls'/name).read_bytes()).hexdigest()==want,'immutable complete peer helper '+name)
 need(len(C['targets'])==6,'fixed six target source review')
 from source_peer_four import verify_source_peers as four
 from source_peer_late_early import verify_source_peers as late_early
 a=copy.deepcopy(C);a['targets']=a['targets'][:4]
 for t in a['targets']:
  need(t['theorem_endpoints']+t['definition_endpoints']==t['endpoints'],'complete main theorem/predicate endpoint partition')
  t['theorem_endpoints']=t['endpoints']
 # The original four-target helper calls its all-endpoint field theorem_endpoints.
 # Adapt only this copied schema; main theorem accounting and bytes stay intact.
 four(a,W,exact,need)
 b=copy.deepcopy(C);b['targets']=b['targets'][4:]
 need(all(t['definition_endpoints']==[] and t['theorem_endpoints']==t['endpoints'] for t in b['targets']),'late/early theorem-only endpoints')
 late_early(b,W,exact,need)
