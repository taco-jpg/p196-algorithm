"""New bounded DATA exploration; no Lean, no existing enumeration rerun.

All eight rows are kept on the SAME A -> P -> U -> T -> R -> Q -> B -> C
history.  The abstraction uses only the displayed local emission/carry laws.
Actual-history embedding and midpoint conditions are NOT proved by this file.
"""
from pathlib import Path
from itertools import product
import json, time, hashlib

ROOT = Path(__file__).resolve().parent
NAMES = ['A', 'P', 'U', 'T', 'R', 'Q', 'B', 'C']
ROWS = [(9,9,9,9,1,0,0),(11,2,5,11,0,0,0),
        (11,2,6,14,0,1,1),(11,3,7,15,1,0,0),
        (12,4,9,9,0,0,0),(14,9,9,9,1,0,0)]
HIGH = {(x,h):tuple(b for b in (0,1) if (x+b)//10 == h)
        for x in range(19) for h in (0,1)}

def make_state(a,p,q,low,high):
    assert len(low)==len(high)==8
    assert all(x in (0,1) for x in low+high)
    return (a,p,q,*low,*high)

def seeds():
    out={}
    for rowid,(u,t,r,q,hu,ht,hr) in enumerate(ROWS):
        a=u; p=9 if u==9 else u-10; b=q%10
        assert u==(p+1)%10+9
        assert t==u%10+(u+hu)%10
        assert r==(t+1)%10+(t+ht)%10
        assert q==(r+1)%10+(r+hr)%10
        assert (u+hu)//10==1 and (t+ht)//10==0 and (r+hr)//10==0
        for ha,hp,hq,hb,hc,lc in product(HIGH[a,1],HIGH[p,0],HIGH[q,1],(0,1),(0,1),(0,1)):
            c=(b+1)%10+(b+hb)%10
            d=(c+lc)%10+(c+hc)%10
            if d>9:continue
            before=[0,1,0,1,1,0,1,lc]
            values=[a,p,u,t,r,q,b,c]
            low=[(x+l)//10 for x,l in zip(values,before)]
            high=[ha,hp,hu,ht,hr,hq,hb,hc]
            state=make_state(a,p,q,low,high)
            out.setdefault(state,[]).append({'row':rowid,'values':values,'low_before':before,'high_after':high,'D':d})
    return out

def successors(s):
    olda,oldp,oldq=s[:3];lo=s[3:11];hi=s[11:19]
    for a in range(19):
      for ha in HIGH[a,hi[0]]:
       p=(a+lo[0])%10+(olda+hi[0])%10
       for hp in HIGH[p,hi[1]]:
        u=(p+lo[1])%10+(oldp+hi[1])%10
        for hu in HIGH[u,hi[2]]:
         t=(u+lo[2])%10+(u+hu)%10
         for ht in HIGH[t,hi[3]]:
          r=(t+lo[3])%10+(t+ht)%10
          for hr in HIGH[r,hi[4]]:
           q=(r+lo[4])%10+(r+hr)%10
           for hq in HIGH[q,hi[5]]:
            b=(q+lo[5])%10+(oldq+hi[5])%10
            for hb in HIGH[b,hi[6]]:
             c=(b+lo[6])%10+(b+hb)%10
             for hc in HIGH[c,hi[7]]:
              d=(c+lo[7])%10+(c+hc)%10
              if d>9:continue
              values=[a,p,u,t,r,q,b,c]
              after=[(x+l)//10 for x,l in zip(values,lo)]
              highs=[ha,hp,hu,ht,hr,hq,hb,hc]
              yield make_state(a,p,q,after,highs),values,d

start=time.monotonic(); seed=seeds(); states=list(seed); ids={s:i for i,s in enumerate(states)}
parents={i:None for i in range(len(states))}; sample_rows={i:v[0] for i,v in enumerate(seed.values())}
front=list(range(len(states)));layers=[];edge_count=0;self_loops=[];closed=False;limit=None
for depth in range(12):
    new=[];edges_here=0
    for sid in front:
        s=states[sid]
        for target,values,d in successors(s):
            edge_count+=1;edges_here+=1
            if target not in ids:
                tid=len(states);ids[target]=tid;states.append(target);new.append(tid)
                parents[tid]={'from':sid,'values':values,'D':d}
            else:tid=ids[target]
            if target==s and len(self_loops)<12:self_loops.append({'state':sid,'values':values,'D':d})
            if len(states)>=30000:limit='state_bound';break
        if limit:break
        if time.monotonic()-start>20:limit='wall_bound';break
    layers.append({'depth':depth+1,'frontier':len(front),'new':len(new),'edges':edges_here,'total':len(states)})
    if limit:break
    if not new:closed=True;break
    front=new
else:limit='depth_bound'

equal=[i for i,s in enumerate(states) if s[3:11]==s[11:19]]
always_different=[NAMES[j] for j in range(8) if all(s[3+j]!=s[11+j] for s in states)]
always_equal=[NAMES[j] for j in range(8) if all(s[3+j]==s[11+j] for s in states)]
def trace(tid):
    path=[]
    while parents[tid] is not None:
        p=parents[tid];path.append({'state_id':tid,'state':states[tid],**p});tid=p['from']
    return {'seed_id':tid,'seed_state':states[tid],'seed':sample_rows[tid],'steps':list(reversed(path))}
report={'schema':1,'status':'BOUNDED_LOCAL_LAWS_DATA_ONLY','qualification':
    'Conservative seed union; low C is an unconstrained bit. No actual witness, invariant theorem, midpoint join, or contradiction is inferred.',
    'levels':NAMES,'state_format':'A_i,P_i,Q_i, eight low carries at i+1, eight reflected carries at width-(i+1)',
    'initial_six_rows':ROWS,'seeds':len(seed),'states':len(states),'edges_examined':edge_count,'layers':layers,
    'closure_exhausted':closed,'stopped_by':limit,'seconds':time.monotonic()-start,
    'always_opposite_same_level_cuts':always_different,'always_equal_same_level_cuts':always_equal,
    'equal_all_eight_cut_pairs_count':len(equal),'equal_all_example':trace(equal[0]) if equal else None,
    'sample_self_loops':[{**v,'trace':trace(v['state'])} for v in self_loops],
    'native_calls':0,'old_enumeration_reruns':0}
raw=json.dumps(report,indent=2)+'\n'
with (ROOT/'CARRY_CLOSURE_EXPLORATION.json').open('x') as f:f.write(raw)
with (ROOT/'REACHABLE_ABSTRACT_STATES.json').open('x') as f:json.dump(states,f);f.write('\n')
print(json.dumps({k:report[k] for k in ['status','seeds','states','edges_examined','closure_exhausted','stopped_by','seconds','always_opposite_same_level_cuts','equal_all_eight_cut_pairs_count']}))
print(json.dumps({'report_sha256':hashlib.sha256(raw.encode()).hexdigest(),'sample_self_loops':len(self_loops)}))
