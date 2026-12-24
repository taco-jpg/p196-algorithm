#!/usr/bin/env python3
"""Complete local prefix enumeration, distinct from the full-cap producer.
Original45..53 indices;5 cells45..48,4 cells49..52,3 cells53. Actual shared
prefixes, original high ports and moving consumed coefficients; independent
binary omitted-suffix inlets. No low scalar exit/deeper temporal closure.
"""
from pathlib import Path
import hashlib,itertools,json,re,time,gzip
ROOT=Path(__file__).resolve().parent
SPEC=ROOT/'Spec.lean.txt'
spec_bytes=SPEC.read_bytes();text=spec_bytes.decode()
m=re.search(r'def leftRows : List \(List Nat\) :=\s*',text)
LEFT=json.JSONDecoder().raw_decode(text[m.end():])[0]
def norm(xs,c):
 ds=[]
 for x in xs:ds.append((x+c)%10);c=(x+c)//10
 return tuple(ds),c
def row(t):return LEFT[t%8]
def cut(t):return (t+3)//4
def low(t,j):
 r=row(t);c=norm(r+r,0)[1]
 return norm(r[:j%20],c)[1]
def high(t,j):
 r=row(t);rr=r[::-1];c=norm(rr+rr,0)[1]
 return norm(r[j%20:][::-1],c)[1]
def hd(t,j):return (row(t)[j%20]+high(t,j+1))%10
PORTS={t:{'low':low(t,cut(t)),'high':high(t,cut(t)),
 'preceding':hd(t,cut(t)+19),'clock':int(t%2==0),
 'advance':int(t%4==0),'consumed':row((t+1)%240)[cut(t)%20],
 'head':row(t)[cut(t)%20]} for t in range(45,54)}
def partial(t,src,c):
 p=PORTS[t];l,_=norm(src,p['low']);h,exit=norm(src[::-1],c)
 if exit!=p['high']:return None
 h=h[::-1]
 raw=tuple(l[i]+(h[i] if p['clock']==0 else p['preceding'] if i==0 else h[i-1]) for i in range(len(src)))
 if p['advance']:
  if raw[0]!=p['consumed']:return None
  dst=raw[1:]
 else:dst=raw
 if dst[0]!=PORTS[t+1]['head']:return None
 return dst
def run(head):
 start=time.monotonic();states={45:set((head,)+r for r in itertools.product(range(19),repeat=4))};edges={}
 for t in range(45,53):
  pairs=[];nxt=set()
  for src in sorted(states[t]):
   for c in range(2):
    dst=partial(t,src,c)
    if dst is not None:pairs.append((src,c,dst));nxt.add(dst)
  edges[t]=pairs;states[t+1]=nxt
  print(json.dumps({'head45':head,'phase':t,'sources':len(states[t]),'edges':len(pairs),'targets':len(nxt)}),flush=True)
 viable={53:states[53]};vedges={}
 for t in range(52,44,-1):
  es=[e for e in edges[t] if e[2] in viable[t+1]]
  vedges[t]=es;viable[t]={e[0] for e in es}
 support={t:sorted(set(q[:3] for q in viable[t])) for t in range(45,54)}
 adjacency={t:{} for t in range(45,53)}
 for t,es in vedges.items():
  for s,c,d in es:adjacency[t].setdefault(s,[]).append((c,d))
 witnesses=[];seen=set()
 for src in sorted(viable[45]):
  if src[:3] in seen:continue
  seen.add(src[:3]);chain=[];q=src
  for t in range(45,53):
   c,d=adjacency[t][q][0];chain.append({'t':t,'src':q,'inward':c,'dst':d});q=d
  witnesses.append(chain)
 payload={'head45':head,'viable_states':{t:sorted(v) for t,v in viable.items()},'viable_edges':vedges}
 with gzip.open(ROOT/f'head{head}_complete_viable_graph.json.gz','wt',encoding='utf-8') as f:json.dump(payload,f,separators=(',',':'))
 (ROOT/f'head{head}_witnesses.json').write_text(json.dumps(witnesses,separators=(',',':'))+'\n')
 return {'head45':head,'forward_counts':{t:len(v) for t,v in states.items()},
 'viable_counts':{t:len(v) for t,v in viable.items()},'viable_edge_counts':{t:len(v) for t,v in vedges.items()},
 'triple_support':support,'witness_count':len(witnesses),'seconds':time.monotonic()-start}
if __name__=='__main__':
 results=[run(h) for h in [4,9]]
 summary={'status':'COMPUTED_EXACT_LOCAL_RELAXATION; LEAN_COMPLETENESS_PENDING',
 'original_spec_sha256':hashlib.sha256(spec_bytes).hexdigest(),'original_spec_commit':'a351479a348b329da35aec31b55f87ca101a9594',
 'head_foundation':'W20ScalarT240.caps_head_domain/caps_head_bulk_except45; checked main3fb3653c',
 'row_indices':list(range(45,54)),'observed_lengths':[5,5,5,5,4,4,4,4,3],
 'scope':'All bounded initial5-prefixes; exact shared partial edges; every actual high port and moving consumed coefficient. No low scalar exit, deeper temporal binding, full return, or period80 identification.',
 'ports':PORTS,'results':results}
 (ROOT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
 print(json.dumps({'done':True,'results':[{k:r[k] for k in ['head45','viable_counts','witness_count','seconds']} for r in results]}),flush=True)

