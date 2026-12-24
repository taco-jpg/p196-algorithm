"""Diagnostic for BTenthGrowthPrefixDefs.layers10; no Lean acceptance claim."""
from pathlib import Path
import hashlib
import json
import time

CLOCK = (1,1,0,0,0,1,1,0,0,0)

def initial(h):
    return (h,0,h,-1 if h == 0 else 1,True)

def nexts(s,a):
    h,lo,hi,delay,started = s
    result = []
    for b in (0,1):
        if a <= 18 and (a+b)//10 == hi:
            y = (a+lo)%10 + ((a+b)%10 if h == 0 else max(delay,0))
            result.append((y,(h,(a+lo)//10,b,-1 if h == 0 else (a+b)%10,True)))
    return result

def feed(ss,a):
    if not ss:
        return [(a,())]
    result = []
    for y,t in nexts(ss[0],a):
        for z,ts in feed(ss[1:],y):
            result.append((z,(t,)+ts))
    return result

def next_g(g,y):
    if y not in (0,11):
        return None
    if g < 2:
        return g+1 if y == 11 else None
    if g < 6:
        return g+1 if y == 0 else None
    if g == 6:
        return 6 if y == 0 else 7
    if g == 7:
        return 8 if y == 11 else None
    return 8

def inputs(g):
    return [9] if g == 0 else [13] if g == 1 else [5,14] if g == 2 else list(range(19))

def next10(s):
    ports,g = s
    result = []
    for a in inputs(g):
        for y,ts in feed(ports,a):
            ng = next_g(g,y)
            if ng is not None and ng != 8:
                result.append(((ts,ng),a,y))
    return result

def main():
    root = Path(__file__).resolve().parent
    output = root/'diagnostic_recovered'
    output.mkdir(exist_ok=True)
    start = time.monotonic()
    layers = [[(tuple(initial(h) for h in CLOCK),0)]]
    edges = []
    for depth in range(4):
        following = []
        for index,state in enumerate(layers[-1]):
            for nxt,a,y in next10(state):
                edges.append({'depth':depth,'source_index':index,
                              'target_index':len(following),'input':a,'output':y})
                following.append(nxt)
        layers.append(following)
    report = {
        'status':'DIAGNOSTIC_ONLY_UNVERIFIED_BY_LEAN',
        'specification_module':'P196Research13.BTenthGrowthPrefixDefs',
        'specification_source_sha256':hashlib.sha256((root/'BTenthGrowthPrefixDefs.lean.txt').read_bytes()).hexdigest(),
        'specification_theorem':'P196Research13.BTenthGrowthPrefix.layer_four_empty',
        'command':'python3 nonfull_b_tenth_growth/explore_prefix_four.py',
        'native_lean_processes':0,
        'clock':list(CLOCK),'original_source_prefixes':[[9,13,5],[9,13,14]],
        'target_prefix':[11,11,0,0],
        'layer_lengths':[len(layer) for layer in layers],
        'unique_core_nodes':len({state for layer in layers for state in layer}),
        'edges':len(edges),'layer_four_empty':layers[4] == [],
        'seconds':time.monotonic()-start,
        'old_lost_artifacts_recovered':False,
        'new_calculation_after_workspace_replacement':True
    }
    for name,obj in [('layers.json',layers),('edges.json',edges),('report.json',report)]:
        (output/name).write_text(json.dumps(obj,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__ == '__main__':
    main()
