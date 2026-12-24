#!/usr/bin/env python3
"""Finite controls for GaugeDraft.EdgeTransport; no cyclic search or solver.
All width1/2 sources, all240 phases, all6 scalar rotations, both shifts.
Larger widths and the full Lean transport remain unproved.
"""
from pathlib import Path
import hashlib,itertools,json,os,resource,time
ROOT=Path(__file__).resolve().parent
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
ROWS=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]]
SCALARS=[8,16,14,10,2,4]
def norm(xs,c):
    ds=[]
    for x in xs: ds.append((x+c)%10);c=(x+c)//10
    return ds,c
def cut(t): return (t+3)//4
def low(t,j):
    row=ROWS[t%8];return norm(row[:j%20],norm(row+row,0)[1])[1]
def high(t,j):
    row=ROWS[t%8];rr=row[::-1];return norm(row[j%20:][::-1],norm(rr+rr,0)[1])[1]
def scalar(r,t): return SCALARS[(r+t)%6]
PARAMS={}
for r in range(6):
    for t in range(240):
        s=scalar(r,t);c=s//10;j=cut(t)+19
        PARAMS[r,t]=(low(t,cut(t)),high(t,cut(t)),c,(s+c)%10,
            (ROWS[t%8][j%20]+high(t,j+1))%10,ROWS[(t+1)%8][cut(t)%20],
            scalar(r,(t+1)%240),int(t%2==0),int(t%4==0))
def next_checked(r,t,src):
    c0,h0,c,sd,vprev,wnext,snext,g,a=PARAMS[r,t]
    lo,ce=norm(src,c0);rv,he=norm(src[::-1],c);hi=rv[::-1]
    if ce!=c or he!=h0:return None
    raw=[lo[i]+(hi[i] if not g else (hi[i-1] if i else vprev)) for i in range(len(src))]
    raw.append(sd+(hi[-1] if g else sd))
    if a:
        if raw[0]!=wnext:return None
        dst=raw[1:]
    else:
        if raw[-1]!=snext:return None
        dst=raw[:-1]
    if any(x<0 or x>18 for x in dst):return None
    return dst
def transform(r,t,src):
    body=[18-x for x in src]
    if t%4 in (0,3):return [ROWS[t%8][cut(t)%20]]+body
    return body+[scalar(r,t)]
start=time.monotonic();checked={1:0,2:0};domains=0
result={'classification':'COMPUTATIONAL_LOCAL_EDGE_CONTROL_ONLY','widths':[1,2],
 'source_coefficient_domain':[0,18],'times':240,'rotations':6,'shifts':[[142,1],[62,5]],
 'counterexample':None,'solver_invocations':0,'cyclic_searches':0,'all_width_claim':'UNPROVED'}
for width in (1,2):
 for r in range(6):
  for u in range(240):
   count=0
   for src in itertools.product(range(19),repeat=width):
    dst=next_checked(r,u,list(src))
    if dst is None:continue
    checked[width]+=1;count+=1
    for shift,delta in ((142,1),(62,5)):
     t=(u-shift)%240;rr=(r+delta)%6
     a=transform(rr,t,src);b=transform(rr,(t+1)%240,dst);actual=next_checked(rr,t,a)
     if actual!=b:
      result['counterexample']={'width':width,'r':r,'u':u,'t':t,'shift':shift,'delta':delta,
       'src':src,'dst':dst,'transformed_source':a,'expected_target':b,'actual_target':actual,
       'old_params':PARAMS[r,u],'new_params':PARAMS[rr,t]}
      result.update(checked=checked,seconds=time.monotonic()-start)
      (ROOT/'LOCAL_EDGE_CONTROLS.json').write_text(json.dumps(result,indent=2)+'\n')
      print(json.dumps(result,indent=2));raise SystemExit(1)
   domains+=int(count>0)
result.update(checked=checked,total_transformed_edges=2*sum(checked.values()),
 nonempty_phase_domains=domains,seconds=time.monotonic()-start,
 script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 lean_statement_sha256=hashlib.sha256((ROOT/'GaugeDraft.lean').read_bytes()).hexdigest(),
 status='PASS finite controls only; physical all-width theorem still unproved')
(ROOT/'LOCAL_EDGE_CONTROLS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
