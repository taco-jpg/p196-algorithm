"""Exactly two NEW four-column fourteen-port products.
Completed thirteen-port prefix components are reused only on their original
input domains. Unqueried component keys are evaluated once inside this task.
No centre, complete-word, actual196, or graph-closure assertion follows.
"""
from pathlib import Path
from datetime import datetime,timezone
from collections import defaultdict
import gzip,hashlib,importlib.util,json,time
ROOT=Path(__file__).resolve().parent
FROZEN=ROOT/"frozen_inputs"
OUT=ROOT/"result"
CLOCK13=(0,1,0,0,1,0,0,0,1,1,0,0,0)
SOURCES={0:((2,17,0),(2,17,1),(2,17,3)),1:((14,18,9),)}
MAX_PATHS=100000
MAX_SECONDS=30
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def nt(raw):return (tuple(tuple(s) for s in raw[0]),raw[1])
def write(name,value):
    raw=(json.dumps(value,separators=(",",":"))+"\n").encode()
    (OUT/(name+".json.gz")).write_bytes(gzip.compress(raw,mtime=0))
def allowed13(g):
    return (5,) if g==0 else (14,) if g==1 else (2,3,7,8) if g==2 else tuple(range(19))
def inputs14(h,g):
    if g==0:return (2,) if h==0 else (14,)
    if g==1:return (17,) if h==0 else (18,)
    if g==2:return (0,1,3) if h==0 else (9,)
    return range(19)
def emissions(s,t,a):
    vals=[a]
    for old,new in zip(s[0],t[0]):
        h,lo,hi,delay,started=old;b=new[2]
        assert 0<=a<=18 and b in (0,1) and (a+b)//10==hi
        assert tuple(new)==(h,(a+lo)//10,b,-1 if h==0 else (a+b)%10,True)
        a=(a+lo)%10+((a+b)%10 if h==0 else max(delay,0));vals.append(a)
    return vals
def main():
    OUT.mkdir(parents=True,exist_ok=True)
    assert not (OUT/"started.json").exists(),"No repeated fixed fourteen query"
    pins=json.loads((ROOT/"input_receipt.json").read_text())
    for n,h in pins["input_sha256"].items():assert sha(FROZEN/n)==h,n
    sp=importlib.util.spec_from_file_location("original_odd_physical",FROZEN/"explore_twelfth_odd_center.py")
    physical=importlib.util.module_from_spec(sp);sp.loader.exec_module(physical)
    raw_layers=json.loads((FROZEN/"prefix_layers.json").read_text())
    raw_edges=json.loads((FROZEN/"prefix_edges.json").read_text())
    assert [len(x) for x in raw_layers]==[1,8,16,32,136]
    old_layers=[[nt(x) for x in layer] for layer in raw_layers]
    old_completed={s for layer in old_layers[:4] for s in layer}
    cache=defaultdict(list)
    for e in raw_edges:
        s=old_layers[e["depth"]][e["source_index"]]
        t=old_layers[e["depth"]+1][e["target_index"]]
        assert e["input"] in allowed13(s[1])
        cache[(s,e["input"])].append((t,e["output"]))
    fresh={}
    reused=0;new_queries=0
    started=time.monotonic();deadline=started+MAX_SECONDS
    (OUT/"started.json").write_text(json.dumps({"utc":datetime.now(timezone.utc).isoformat(),
      "script_sha256":sha(Path(__file__)),"limits":{"paired_columns":4,
      "maximum_paths_per_layer":MAX_PATHS,"algorithm_seconds":MAX_SECONDS},
      "native_processes":0},indent=2)+"\n")
    def suffix(tail,b):
        nonlocal reused,new_queries
        key=(tail,b)
        if tail in old_completed and b in allowed13(tail[1]):
            reused+=1
            return cache.get(key,())
        if key not in fresh:
            assert not (tail in old_completed and b in allowed13(tail[1]))
            new_queries+=1
            found=[]
            for y,ts in physical.physical.feed(tail[0],b):
                ng=physical.physical.next_g(tail[1],y)
                if ng is not None and ng!=8:found.append(((ts,ng),y))
            fresh[key]=found
        return fresh[key]
    all_results=[]
    for h in (0,1):
        reused_before=reused;queries_before=new_queries
        initial=(tuple(physical.physical.initial(k) for k in (h,)+CLOCK13),0)
        layers=[[initial]];edges=[];status="COMPLETE_FOUR_COLUMNS";cursor=None
        for depth in range(4):
            following=[]
            for source_index,s in enumerate(layers[-1]):
                if time.monotonic()>=deadline:
                    status="WALL_BOUND";cursor={"depth":depth,"source_index":source_index};break
                ports,g=s;assert g==depth
                children=[]
                for a in inputs14(h,g):
                    for b,first_next in physical.physical.nexts(ports[0],a):
                        for (tail_next,ng),y in suffix((ports[1:],g),b):
                            assert ng==depth+1 and y==(11 if depth<2 else 0)
                            children.append((((first_next,)+tail_next,ng),a,y))
                for child_index,(t,a,y) in enumerate(children):
                    if len(following)>=MAX_PATHS:
                        status="PATH_BOUND";cursor={"depth":depth,"source_index":source_index,"child_index":child_index,"pending_children":children};break
                    edges.append({"depth":depth,"source_index":source_index,"target_index":len(following),"input":a,"output":y})
                    following.append(t)
                if status!="COMPLETE_FOUR_COLUMNS":break
            layers.append(following)
            if status!="COMPLETE_FOUR_COLUMNS":break
        witness=None
        if status=="COMPLETE_FOUR_COLUMNS" and layers[4]:
            path=[];idx=0
            for depth in range(3,-1,-1):
                candidates=[e for e in edges if e["depth"]==depth and e["target_index"]==idx]
                assert len(candidates)==1;e=candidates[0];path.append(e);idx=e["source_index"]
            path.reverse()
            state_path=[layers[0][0]]+[layers[i+1][e["target_index"]] for i,e in enumerate(path)]
            columns=[emissions(state_path[i],state_path[i+1],e["input"]) for i,e in enumerate(path)]
            assert all(cols[-1]==(11 if i<2 else 0) for i,cols in enumerate(columns))
            assert tuple(e["input"] for e in path[:3]) in SOURCES[h]
            witness={"path":path,"states":state_path,"inputs":[e["input"] for e in path],
                "all_fifteen_row_prefixes":[[col[j] for col in columns] for j in range(15)],
                "all_original_leading_coefficients_positive":all(v>0 for v in columns[0]),
                "target_prefix":[col[-1] for col in columns],
                "scope":"FOUR_COLUMN_PHYSICAL_CONTROL_ONLY"}
        result={"branch_carry":h,"clock":(h,)+CLOCK13,"source_prefixes":SOURCES[h],
            "status":status,"layer_path_counts":[len(x) for x in layers],"edges":len(edges),
            "fourth_layer_empty":status=="COMPLETE_FOUR_COLUMNS" and not layers[4],
            "reused_completed_thirteen_component_requests":reused-reused_before,
            "new_previously_unqueried_thirteen_component_keys":new_queries-queries_before,
            "interrupted":cursor,"witness":witness}
        write("branch"+str(h)+"_layers",layers);write("branch"+str(h)+"_edges",edges)
        (OUT/("branch"+str(h)+"_report.json")).write_text(json.dumps(result,indent=2)+"\n")
        all_results.append(result)
    write("new_component_cache",[{"node":k[0],"input":k[1],"outputs":v} for k,v in fresh.items()])
    report={"status":"FIXED_FOUR_COLUMN_PRODUCTS_FINISHED","verification":"PENDING_LEAN",
      "utc":datetime.now(timezone.utc).isoformat(),"algorithm_seconds":time.monotonic()-started,
      "branches":all_results,"old_completed_thirteen_component_recomputations":0,
      "old_thirteen_input_guard_imposed_on_new_products":False,
      "new_physical_query_scope":"Only these two new fourteen-port products through four paired columns",
      "source_profile_sha256":pins["fourteenth_profile_sha256"],
      "reused_prefix_commit":"2300415ba9307a0b3807462310b163de1d29cae0",
      "native_processes":0,"old_inverse_or_W3_queries":0,
      "broad_fourteen_graph_expansion":False,"actual196_membership_claimed":False,
      "script_sha256":sha(Path(__file__))}
    (OUT/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({**report,"branches":[{k:v for k,v in r.items() if k!="witness"} for r in all_results]},indent=2))
if __name__=="__main__":main()

