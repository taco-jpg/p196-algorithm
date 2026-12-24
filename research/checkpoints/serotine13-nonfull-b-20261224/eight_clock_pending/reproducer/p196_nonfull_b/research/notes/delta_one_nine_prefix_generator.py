"""Unverified nine-row diagnostic with an explicit overapproximate source prefix.

The two possible prefixes[10,3,9] and[10,12,18] are both included by
independent restrictions[10], [3,12], [9,18]. A no-close certificate for
this larger set would therefore cover both, without a new forward guard.
"""
import sys,json,time,pathlib,hashlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[3]/'nonfull_b_math'))
from global_binary_product import edges,next_g,finish_layer
clock=(1,0,0,0,1,1,0,0,0)
prefix_sets=((10,),(3,12),(9,18))
initial=tuple((0,g,g if g else 0,g) for g in clock)
queue=[(initial,0)];seen=set(queue);cache={};terminals=[];transitions=[]
started=time.monotonic();complete=True
for states,g in queue:
    if len(queue)>20000 or time.monotonic()-started>45:
        complete=False;break
    fringe=[((),None)]
    for s in states:fringe=[(ys,z) for xs,c in fringe for ys,z in finish_layer(s,xs,c)]
    for tail,c in fringe:
        gg=g
        for y in tail:
            if gg is None or gg==8:gg=None;break
            gg=next_g(gg,y)
        if gg==8 and c==0:terminals.append((states,g,tail,c))
    if states not in cache:cache[states]=list(edges(states))
    for y,ns,a,ys in cache[states]:
        if g<3 and a not in prefix_sets[g]:continue
        gg=next_g(g,y)
        if gg is None or gg==8:continue
        key=(ns,gg);transitions.append(((states,g),a,y,key))
        if key not in seen:seen.add(key);queue.append(key)
def code(row):
    states,g=row;acc=g
    for lo,hi,de,ov in states[::-1]:acc=lo+2*hi+4*de+40*acc
    return acc
codes=sorted(map(code,queue));assert len(codes)==len(set(codes))
def tree(xs):
    if not xs:return '.empty'
    k=len(xs)//2
    return f'(.node {xs[k]} 0 {tree(xs[:k])} {tree(xs[k+1:])})'
out=pathlib.Path(__file__).with_suffix('');out.mkdir(exist_ok=True)
(out/'graph.json').write_text(json.dumps(queue));(out/'transitions.json').write_text(json.dumps(transitions));(out/'terminals.json').write_text(json.dumps(terminals))
if complete:(out/'fset.lean.txt').write_text('def fset9 : Agent124.CodeCert.CodeTree :=\n'+tree(codes)+'\n')
report={'status':'UNVERIFIED_COMPUTATIONAL_DIAGNOSTIC','complete':complete,'clock':clock,
 'source_prefix_sets':prefix_sets,'source_parity':'even','minimum_B_gap':4,'final_center':0,
 'states':len(codes),'ports':len(cache),'edges':len(transitions),'terminals':len(terminals),
 'seconds':time.monotonic()-started,
 'arithmetic_source_sha256':hashlib.sha256(pathlib.Path(sys.path[0],'global_binary_product.py').read_bytes()).hexdigest()}
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
