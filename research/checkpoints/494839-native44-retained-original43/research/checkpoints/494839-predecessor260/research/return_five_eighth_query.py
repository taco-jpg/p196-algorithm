"""Distinct eighth-coefficient query; earlier seventh results are read only."""
from pathlib import Path
from itertools import product
import ast,hashlib,json,re

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research'/'return_five_eighth_result.json'
if OUT.exists(): raise SystemExit('Use the saved eighth result; no repeat.')
previous=ROOT.parent/'checkpoint256/research/return_five_seventh_result.json'
seventh=json.loads(previous.read_text())
definition=ROOT.parent/'checkpoint255/research/phase5_fourth9_fifth_head_query.py'
source=definition.read_text()
assert hashlib.sha256(source.encode()).hexdigest()==seventh['reused_definition_sha256']
core={'Path':Path,'ast':ast,'re':re}
exec(source[source.index('spec='):source.index('cuts=')],core)
norm,step=core['norm'],core['step']

def five_tail(y,cs):
    a,b,c,d,e=cs
    return ((y==9 and (a,b,c,d,e)==(0,1,1,0,0)) or
            (y==16 and ((b==0 and d==1) or (b==1 and d==0 and e==0))) or
            (y==18 and (b,c,d,e)==(1,1,0,0)))

def closed(n,m):
    return ((n==9 and 9<=m<=14) or
            (n==11 and (m in (3,4) or 7<=m<=18)) or
            (n==12 and m in (3,4,7,8,9)) or
            (n==13 and 9<=m<=18) or
            (n==14 and (m in (0,4) or 9<=m<=14)))

receipts={}
for name,relative in {
    'eleven':'checkpoint259/native/eleven_actual_tactic_repair/RECEIPT.json',
    'twelve':'checkpoint260/native/twelve_closed_first/RECEIPT.json',
    'thirteen':'checkpoint257/native/thirteen_actual_first/RECEIPT.json',
    'fourteen':'checkpoint259/native/twelve_fourteen_actual_tactic_repair/RECEIPT.json',
    'seventh':'checkpoint260/native/five_seventh_actual_zero_repair/RECEIPT.json',
}.items():
    receipt=json.loads((ROOT.parent/relative).read_text())
    assert receipt['status']=='PASS' and receipt['exit_code']==0
    receipts[name]=receipt

cases={}; total=0
for y,zs in seventh['surviving_seventh'].items():
    y=int(y)
    for z in zs:
        for w in range(19):
            survivors=[];rejected={'cuts':0,'shape':0,'closed_sixth':0}
            for bits in product((0,1),repeat=5):
                total+=1;q=[17,3,6,10,5,y,z,w];cs=[];trace=[]
                for t,c in enumerate(bits):
                    i=6 if t==0 else 5
                    cs.append(norm(q[i:][::-1],c)[1])
                    dst=step(t,q,c)
                    trace.append({'phase':t,'src':q,'inlet':c,'dst':dst});q=dst
                if not five_tail(y,cs):rejected['cuts']+=1;continue
                if q[:4]!=[7,10,3,9]:rejected['shape']+=1;continue
                if not closed(q[4],q[5]):rejected['closed_sixth']+=1;continue
                survivors.append({'bits':bits,'actual_cut_values':cs,'phase5':q,'trace':trace})
            cases[f'{y},{z},{w}']={'survivors':survivors,'rejected':rejected}
choices={f'{y},{z}':[w for w in range(19) if cases[f'{y},{z},{w}']['survivors']]
         for y,zs in seventh['surviving_seventh'].items() for z in zs}
answer={'status':'COMPUTATIONAL_EVIDENCE_ONLY','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'prior_seventh_result_sha256':hashlib.sha256(previous.read_bytes()).hexdigest(),
        'reused_definition_sha256':hashlib.sha256(source.encode()).hexdigest(),
        'actual_supplier_receipts':receipts,'new_cases':total,'surviving_eighth':choices,'cases':cases,
        'scope':'Distinct width-eight necessary actual prefix/carry constraints using accepted sixth profiles; no caps existence or global P196 conclusion.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({'new_cases':total,'surviving_eighth':choices}))
