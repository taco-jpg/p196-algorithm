"""New fifth-coefficient necessary-condition query with actual known cut data.
No full caps, physical witness, original graph, or P196 conclusion is asserted.
"""
from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research'/'phase5_fourth9_fifth_head_result.json'
if OUT.exists(): raise SystemExit('Use the original saved result.')
spec=Path('semantic_pending/return_five_six_trap/five_tail_packet/reference/P196/W20ScalarT240/Spec.lean.txt').read_text()
left=ast.literal_eval(re.search(r'def leftRows : List \(List Nat\) := (\[.*?\n\])',spec,re.S).group(1))
def norm(q,c):
    a=[]
    for v in q:a.append((v+c)%10);c=(v+c)//10
    return a,c
def cut(t):return (t+3)//4
def low(t):
    r=left[t%8];return norm(r[:cut(t)%20],norm(r+r,0)[1])[1]
def high(t,j):
    r=left[t%8];return norm(r[j%20:][::-1],norm(r[::-1]*2,0)[1])[1]
def highdigit(t,j):return (left[t%8][j%20]+high(t,j+1))%10
def step(t,q,c):
    lo=norm(q,low(t))[0];hi=norm(q[::-1],c)[0][::-1]
    r=[lo[i]+(hi[i] if t%2 else highdigit(t,cut(t)+19) if i==0 else hi[i-1]) for i in range(len(q))]
    return r[1:] if t%4==0 else r
cuts={5:(4,1),6:(4,0),7:(4,1),9:(3,1),11:(3,0),13:(2,0),15:(2,1)}
prefixes={7:[10,6,8,17],8:[1,13,17,15],9:[5,12,14],10:[11,5,10],11:[1,7,6],12:[3,14,12],13:[8,8],14:[17,16],15:[8,15],16:[17,11]}
cases={}
for n in range(19):
    frontier={(7,10,3,9,n):[]};counts=[]
    for t in range(5,24):
        nxt={}
        for q,path in frontier.items():
            if t in prefixes and list(q[:len(prefixes[t])])!=prefixes[t]:continue
            for c in (0,1):
                if t in cuts:
                    j,v=cuts[t]
                    if norm(list(q[j:])[::-1],c)[1]!=v:continue
                r=step(t,q,c)
                if not r or r[0]!=left[(t+1)%8][cut(t+1)%20]:continue
                if t+1 in prefixes and r[:len(prefixes[t+1])]!=prefixes[t+1]:continue
                nxt.setdefault(tuple(r),path+[{'phase':t,'src':q,'inlet':c,'dst':r}])
        frontier=nxt;counts.append([t+1,len(frontier)])
        if not frontier:break
    cases[n]={'counts':counts,'survivors':[{'last':q,'trace':p} for q,p in frontier.items()]}
answer={'status':'COMPUTATIONAL_EVIDENCE_ONLY','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'spec_sha256':hashlib.sha256(spec.encode()).hexdigest(),'known_cuts':cuts,'known_prefixes':prefixes,
        'cases':cases,'surviving_fifth':[n for n,v in cases.items() if v['survivors']],
        'scope':'Independent actual-prefix inlets plus stated forced cuts; no full scalar/temporal closure.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({'surviving_fifth':answer['surviving_fifth'],'death_phases':{n:v['counts'][-1] for n,v in cases.items()}}))
