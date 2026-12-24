#!/usr/bin/env python3
"""Replay existing edges; no coefficient census or solver."""
from pathlib import Path
import hashlib,json,sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R/'inputs'))
from window import partial
d=json.loads((R/'inputs/backward_four.json').read_text())
F=json.loads((R/'forward_domains.json').read_text())
stages=[]
for t in range(45,53):
    source={tuple(q) for q in F[str(t)]}
    target={tuple(q) for q in d['domains'][str(t+1)]}
    actual={(q,c,partial(t,q,c)) for q in source for c in (0,1) if partial(t,q,c) in target}
    saved={(tuple(q),c,tuple(z)) for q,c,z in d['edges'][str(t)] if tuple(q) in source}
    assert actual==saved,(t,'saved edge mismatch')
    assert {z for q,c,z in actual}=={tuple(q) for q in F[str(t+1)]},t
    stages.append(dict(phase=t,sourceTuples=len(source),binaryInputs=2*len(source),acceptedEdges=len(actual),targetTuples=len(F[str(t+1)])))
prior=json.loads((R/'inputs/minimal_prefix_results.json').read_text())
for row in prior:
    if row['initial_length']==4:
        for t in range(47,54): assert row['viable_counts'][str(t)]==len(F[str(t)])
out=R/'results';out.mkdir(exist_ok=True)
receipt=dict(status='PASS_RETAINED_EDGE_REPLAY',formal_status='Lean actual-cap forward consumer pending',stages=stages,prior_census_reused=True,new_census=False,new_decisions=0,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
(out/'edge-replay.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
