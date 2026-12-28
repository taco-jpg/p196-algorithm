from pathlib import Path
import ast,hashlib,itertools,json,re
ROOT=Path(__file__).resolve().parents[1];OUT=ROOT/'research/phase9_fourth10_moving_result.json'
if OUT.exists():raise SystemExit('Read the retained fourth10 moving query.')
old=ROOT.parent/'checkpoint255/research/phase5_fourth9_fifth_head_query.py';text=old.read_text();s={'Path':Path,'ast':ast,'re':re}
exec(text[text.index('spec='):text.index('cuts=')],s);norm,step,low=s['norm'],s['step'],s['low']
cases=[];surviving={}
for p in range(19):
    good=[];before=[]
    for bits in itertools.product((0,1),repeat=9):
        q=[5,12,14,10,p];gates=[];states={9:q}
        for t in range(9,17):
            c=bits[t-9]
            if t in (11,13,15):
                k,v={11:(3,0),13:(2,0),15:(2,1)}[t];gates.append(norm(q[k:][::-1],c)[1]==v)
            q=step(t,q,c);states[t+1]=q
        gates.append((q[1],norm(q[2:][::-1],bits[8])[1]) in ((0,1),(2,1),(5,0),(7,0)))
        B=states[16];dual=[norm(B,low(16))[1],bits[7],bits[8],(B[3]+bits[7])%10]
        rec={'p':p,'bits':bits,'gates':gates,'dual16':dual,'rows16_17':[B,q]}
        if all(gates):
            before.append(rec);rec['all_rows']=states
            if dual!=[1,0,0,9]:good.append(rec)
        cases.append(rec)
    surviving[p]={'before':len(before),'after':len(good),'suffix9':sorted({r['bits'][0] for r in good}),'first_witness':good[0] if good else None}
ans={'status':'COMPUTATIONAL_FOURTH10_MOVING_PROJECTION','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'definitions_sha256':hashlib.sha256(old.read_bytes()).hexdigest(),'accepted_moving_dual_source':'fcb6b9c920b45743bea0b3894d4288acc1af2697','cases':cases,'surviving':surviving,'original_query_replays':0,'scope':'Three actual future cuts, actual phase17 Selection, no moving16 dual tuple. No caps witness or uncompiled exclusion.'}
OUT.write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({'cases':len(cases),'profiles':{p:{k:v for k,v in r.items() if k!='first_witness'} for p,r in surviving.items()}}))
