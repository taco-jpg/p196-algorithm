"""Shorten the saved rejected four-cell prefix certificates.

This evaluates only local certificate predicates. It does not repeat the
original reachability query. Every output predicate still needs Lean proof.
"""
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,'/workspace/scratch/3bf3583add39/p196_alternate_entry')
from prefix_table import load_frames,prefix_step
TABLE=Path('/workspace/scratch/ffba608bf883/native_closing_two_new2_0dj5qdry/work/lean/P196/N76WidthFourExclusion/WidthFourFrames.lean')
frames=load_frames(TABLE)
raw=json.loads((ROOT/'data/rejected_prefix_certificate.json').read_text())
def covered(p,ds):
    return any(p[:j] in ds for j in range(len(p)+1))
def transfers(p,t,ds):
    return all(q is None or covered(q,ds) for q in [prefix_step(p,frames[t],c) for c in (0,1)])
def main():
    out=ROOT/'data/reduced_certificate.json'
    assert not out.exists(),'Retain the already-generated certificate.'
    result=[None]*25
    result[24]={'direct':[],'refresh':[],'combined':[]}
    ds=set()
    for t in range(23,-1,-1):
        states=[tuple(p) for p in raw['sets'][t]]
        candidates=sorted({p[:j] for p in states for j in range(1,5)},key=lambda p:(len(p),p))
        selected=set();direct=[];refresh=[]
        for p in candidates:
            if covered(p,selected):continue
            if transfers(p,t,ds):
                direct.append(p);selected.add(p)
            elif len(p)==4 and all(transfers(p+(a,),t,ds) for a in range(19)):
                refresh.append(p);selected.add(p)
        missing=[p for p in states if not covered(p,selected)]
        assert not missing,(t,missing[:3])
        result[t]={'direct':direct,'refresh':refresh,'combined':direct+refresh}
        print(t,'direct',len(direct),'refresh',len(refresh),'lengths',sorted({len(p) for p in selected}),flush=True)
        ds=selected
    root={tuple(p) for p in result[0]['combined']}
    assert all(covered(tuple(p),root) for p in raw['sets'][0])
    assert not any(covered(tuple(p),root) for p in raw['allowed'])
    out.write_text(json.dumps({'status':'UNVERIFIED_LITERAL_CERTIFICATE','stages':result,'allowed':raw['allowed'],
        'source':'rejected_prefix_certificate.json','minimum_physical_width':5},separators=(',',':'))+'\n')
if __name__=='__main__':main()
