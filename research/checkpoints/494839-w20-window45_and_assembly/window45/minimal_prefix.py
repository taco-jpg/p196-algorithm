#!/usr/bin/env python3
"""Same local relation at smaller observed widths; no full-cap query."""
from window import ROOT,partial
import itertools,json,time
results=[]
for n in [3,4]:
 for head in [4,9]:
  start=time.monotonic();states={45:set((head,)+s for s in itertools.product(range(19),repeat=n-1))};edges={}
  for t in range(45,53):
   e=[];nxt=set()
   for s in states[t]:
    for c in range(2):
     d=partial(t,s,c)
     if d is not None:e.append((s,c,d));nxt.add(d)
   states[t+1]=nxt;edges[t]=e
  viable={53:states[53]}
  for t in range(52,44,-1):viable[t]={s for s,c,d in edges[t] if d in viable[t+1]}
  r={'initial_length':n,'head':head,'initial_triples':sorted(set(s[:3] for s in viable[45])),
  'viable_counts':{t:len(s) for t,s in viable.items()},'seconds':time.monotonic()-start}
  results.append(r);print(json.dumps(r),flush=True)
(ROOT/'minimal_prefix_results.json').write_text(json.dumps(results,indent=2)+'\n')
