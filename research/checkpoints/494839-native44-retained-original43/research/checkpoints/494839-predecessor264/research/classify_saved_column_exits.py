from pathlib import Path
from collections import deque, Counter
import hashlib, json

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'saved_column_exit_classification.json'
assert not OUT.exists(), 'This saved-arc classification has already run.'
source=ROOT.parents[1]/'checkpoint255/reused_incoming_catalogue/CATALOGUE.json'
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a'
cat=json.loads(raw)
states=cat['states']; arcs=cat['transitions']
assert len(states)==640 and len(arcs)==12160
reverse=[[] for _ in states]
for i,e in enumerate(arcs): reverse[e[1]].append((e[0],i))

def ordinary(s): return s[2]==0 and s[3]==1 and s[5]==1 and s[6]==0
def dual(s): return s[2]==1 and s[3]==0 and s[5]==0 and s[6]==9

goals={
 'shared_B':lambda s:s[2]==s[3],
 'shared_A_B':lambda s:s[0]==s[1] and s[2]==s[3],
}
for a in range(2):
 for b in range(2): goals[f'fixed_A{a}_B{b}']=lambda s,a=a,b=b:s[0]==s[1]==a and s[2]==s[3]==b

results={}
for name,predicate in goals.items():
 terminal=[i for i,s in enumerate(states) if predicate(s)]
 dist={i:0 for i in terminal}; nxt={}; q=deque(terminal)
 while q:
  t=q.popleft()
  for s,e in reverse[t]:
   if s not in dist:
    dist[s]=dist[t]+1;nxt[s]=e;q.append(s)
 bad=[i for i in range(len(states)) if i not in dist]
 groups={}
 for i in bad:
  s=states[i];key=','.join(map(str,s[:6]));groups.setdefault(key,[]).append(s[6])
 results[name]={
  'terminal_count':len(terminal),'reachable_count':len(dist),'bad_count':len(bad),
  'distance_counts':dict(sorted(Counter(dist.values()).items())),
  'bad_states':[{'id':i,'state':states[i],'known_trap':ordinary(states[i]),'known_dual':dual(states[i])} for i in bad],
  'new_bad_count':sum(not ordinary(states[i]) and not dual(states[i]) for i in bad),
  'bad_groups':groups,
  'witness_next_arc':nxt,'distance':dist,
 }
result={'status':'COMPUTATIONAL_SAVED_ARC_CLASSIFICATION_ONLY','input_sha256':hashlib.sha256(raw).hexdigest(),
 'input_bytes':len(raw),'states':640,'saved_arcs':12160,'arc_regenerations':0,'old_query_replays':0,
 'scope':'New backward reachability only. Saved arcs are reused verbatim. A future mathematical invariant requires a Lean proof against the actual Column definition.',
 'classifications':results}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:{x:v[x] for x in ('terminal_count','reachable_count','bad_count','new_bad_count','distance_counts','bad_groups')} for k,v in results.items()},indent=2))
