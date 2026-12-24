import importlib.util,json,itertools,time
from collections import defaultdict,deque
from pathlib import Path
start=time.monotonic()
data=json.loads((Path(__file__).resolve().parent/'prefix_core.json').read_text())
states=list(itertools.product(range(-8,10),range(-9,10),range(-9,10),range(-9,10)))
def transition(r,inner):
    low=[]; borrow=1
    for x in r:
        v=x-borrow;low.append(v%10);borrow=int(v<0)
    hi=[];borrow=inner
    for x in reversed(r):
        v=-x-borrow;hi.append(v%10);borrow=int(v<0)
    g=borrow;top=list(reversed(hi))
    if g:top=[8]+top[:3]
    return tuple(x-y for x,y in zip(low,top)),g
edges=set();preds=defaultdict(set);out=defaultdict(set);rev=defaultdict(set)
for r in states:
    for inner in (0,1):
        t,g=transition(r,inner)
        edges.add((r,t,g,inner));preds[t,g].add(r);out[r].add(t);rev[t].add(r)
print('independent_full_graph',len(states),len(edges),sum(map(len,out.values())), 'seconds',time.monotonic()-start,flush=True)
layer=set(states);removed=[]
while True:
    nextlayer={t for r in layer for t in out[r]}
    if nextlayer==layer:break
    assert nextlayer<layer
    removed.append(len(layer-nextlayer));layer=nextlayer
survivors=layer;claimed=set(map(tuple,data['survivors']))
print('survivors',len(survivors),'claim_diff',len(survivors^claimed),'removed_each_depth',removed,flush=True)
assert survivors==claimed
saved={(tuple(r),tuple(t),g,b) for r,t,g,b in data['survivor_edges']}
actual={e for e in edges if e[0] in survivors}
assert saved==actual
print('max_finite_ancestry',len(removed)-1,flush=True)
assert len(removed)-1==data['max_finite_ancestry']==20
for adj in [out,rev]:
    seen={min(survivors)};q=deque(seen)
    while q:
        for v in adj[q.popleft()]:
            if v in survivors and v not in seen:seen.add(v);q.append(v)
    assert seen==survivors
print('PASS independent forward/reverse reachability: survivors form one SCC',flush=True)
spec=importlib.util.spec_from_file_location('old',str((Path(__file__).resolve().parent / '../first-exit-rigidity/repunit_renewal.py')))
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
for k,t in enumerate(states):
    for g in (0,1):
        expected=old.previous(t,g);got=preds[t,g]
        if expected!=got:raise AssertionError((t,g,expected-got,got-expected))
    if k and k%30000==0:print('inverse_spec_targets_checked',k,flush=True)
print('PASS all 123462 targets and both growth values agree with previous()', 'seconds',time.monotonic()-start,flush=True)
