#!/usr/bin/env python3
"""Eight-step prefix propagation after rec0 contact.
COMPUTATIONAL EVIDENCE ONLY; both inward carries retained.
"""
import argparse,json,hashlib
from pathlib import Path
import full_correlated_trace as d
def branch(p,h):
    lo,_=d.norm(list(p),0)
    hi,g=d.norm(list(p)[::-1],h)
    assert g in (0,1) and (g!=0 or hi[-1]!=0)
    hi=hi if g==0 else hi[1:]+[1]
    out=tuple(x+y for x,y in zip(lo,hi[::-1]))
    assert len(out)==41 and all(0<=x<=18 for x in out)
    return out,g
def calculate():
    current=[tuple(d.B(4)+[1,9])]
    levels=[current]; edges=[]; summaries=[]
    for t in range(9):
        mismatch=[next((i for i,(x,y) in enumerate(zip(p,d.B((4+t)%8))) if x!=y),None) for p in current]
        summaries.append(dict(time=t,states=len(current),firstCapMismatches=sorted(set(-1 if x is None else x for x in mismatch)),coefficient38=sorted({p[38] for p in current})))
        if t==8: break
        following=sorted({branch(p,h)[0] for p in current for h in (0,1)})
        lookup={p:i for i,p in enumerate(following)}
        edges.append([dict(source=i,port=h,target=lookup[branch(p,h)[0]],actualPrefixExit=branch(p,h)[1]) for i,p in enumerate(current) for h in (0,1)])
        levels.append(following); current=following
    assert [len(x) for x in levels]==[1,2,4,4,8,9,18,19,38]
    assert d.B(4)[38]==1
    assert all(p[:38]==tuple(d.B(4)[:38]) and p[38] in (0,9) for p in levels[8])
    return dict(status='COMPUTATIONAL_EVIDENCE_ONLY',sourcePin=d.SOURCE_PIN,interpretation='41-cell mirrored prefixes; independent bits overapproximate actual full-word inlets',initialPrefix=d.B(4)+[1,9],levels=levels,edges=edges,summaries=summaries,conclusion='At time8 coefficient38 differs from the phase4 cap for every retained port history.',limitation='No earliest failure at8, future clock failure, palindrome, or P196 claim.')

def lean_data(levels):
    digest=hashlib.sha256(json.dumps(levels).encode()).hexdigest()
    header="import P196.P8SharpShield.Prefix\n\n/-! The exact two-inlet prefix levels after rec0 boundary contact.\nThese supplied levels are checked against branchPrefix in AfterContact.lean.\nNo physical clock is imposed after the contact.\nSource JSON SHA256: db2c7d7c17f3b900f71ea6f16cd353abce63d18f15af4b684411ab3a3ddb5cef\n-/\nnamespace V3ProtectedFront.AfterContact\n\ndef initialPrefix : List Nat :=\n  P8UniversalPump.cap ⟨4,by decide⟩++[1,9]\n\n"
    assert digest in header
    text=header+'def levels : Nat → List (List Nat)\n'
    for t,words in enumerate(levels):
        text+='  | '+str(t)+' => [\n'
        text+=',\n'.join('      ['+','.join(map(str,p))+']' for p in words)+']\n'
    return text+'  | _ => []\n\nend V3ProtectedFront.AfterContact\n'

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--lean-out',type=Path)
    args=ap.parse_args(); result=calculate()
    args.out.write_text(json.dumps(result,indent=2)+'\n')
    if args.lean_out:
        args.lean_out.write_text(lean_data(result['levels']))
    print(json.dumps({'sizes':[len(x) for x in result['levels']],'summaries':result['summaries']}))
