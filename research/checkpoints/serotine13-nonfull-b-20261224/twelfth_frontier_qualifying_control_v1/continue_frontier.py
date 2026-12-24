"""One authorized continuation of the original twelve-clock physical frontier.

All previously completed physical transitions and the complete saved-edge
residue lift are reused. Total caps:50000 physical states,500000 augmented
states,30 wall seconds. No automatic continuation beyond this query.
"""
from pathlib import Path
from datetime import datetime,timezone
from collections import deque,defaultdict
import gzip,hashlib,importlib.util,json,time

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/"p196_twelfth_recovery"
GRAPH=BASE/"reconstructed_graph"
LIFT=ROOT.parent/"p196_twelfth_saved_residue_query"
OUT=ROOT/"result"
MAX_PHYSICAL=50000
MAX_AUGMENTED=500000
MAX_SECONDS=30
MIN_PAIRS=14

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read(root,name):
    return json.loads(gzip.decompress((root/(name+".json.gz")).read_bytes()))

def write_gz(name,value):
    b=(json.dumps(value,separators=(",",":"))+"\n").encode()
    (OUT/(name+".json.gz")).write_bytes(gzip.compress(b,mtime=0))

def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    assert not (OUT/"started.json").exists(),"No second automatic physical continuation"
    start_utc=datetime.now(timezone.utc).isoformat()
    started=time.monotonic()
    deadline=started+MAX_SECONDS
    (OUT/"started.json").write_text(json.dumps({
        "started_at_utc":start_utc,"script_sha256":sha(Path(__file__)),
        "limits":{"total_physical_states":MAX_PHYSICAL,
                  "total_augmented_states":MAX_AUGMENTED,"wall_seconds":MAX_SECONDS},
        "native_processes":0},indent=2)+"\n")
    assert sha(GRAPH/"nodes.json.gz")=="52bc7b83c9a4d3deaa4d512334e7dd0955f832a0d2420d69e09f55f0b8ee5d24"
    assert sha(GRAPH/"edges.json.gz")=="d132a7fa374548469ed1fc7bd2707e688ceef6c4e09a8a85f81c9212d9e90616"
    assert sha(LIFT/"result/augmented_states.json.gz")=="cbf5e32fc27d71897cfb9ccc09580d56776150a0a8a3288399084adddc20cb45"
    assert sha(LIFT/"result/augmented_transitions.json.gz")=="e31e0bbcd2b0d28dc120cb96a4a5d393a2c9ab19913a346518acd2cbbf229b61"
    helper=BASE/"original_5000/explore_twelfth_odd_center.py"
    assert sha(helper)=="f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053"
    assert sha(LIFT/"query_all_saved_centres.py")=="3c69004bfb4b71ae4ef4364dd3dbb8aec04a476439675c8cb2f53c0b94f7181c"
    mod=load_module("preserved_physical_twelfth",helper)
    control=load_module("preserved_saved_query_control",LIFT/"query_all_saved_centres.py")
    nodes=[mod.node_tuple(n) for n in read(GRAPH,"nodes")]
    edges=read(GRAPH,"edges")
    depths=read(GRAPH,"depths")
    parents=read(GRAPH,"parents")
    completed=set(read(GRAPH,"completed"))
    initial_completed=set(completed)
    frontier=read(GRAPH,"frontier")
    physical_queue=deque([9700]+frontier)
    assert set(physical_queue)==set(range(len(nodes)))-completed
    assert len(physical_queue)==len(set(physical_queue))==6355
    index={s:i for i,s in enumerate(nodes)}
    adjacency=defaultdict(list)
    for ei,e in enumerate(edges):
        adjacency[e["from"]].append(ei)
    states=[tuple(x) for x in read(LIFT/"result","augmented_states")]
    aindex={s:i for i,s in enumerate(states)}
    aparents=read(LIFT/"result","augmented_parents")
    transitions=read(LIFT/"result","augmented_transitions")
    assert read(LIFT/"result","augmented_frontier")==[]
    assert read(LIFT/"result","augmented_processed")==list(range(len(states)))
    at_node=defaultdict(list)
    for i,s in enumerate(states):
        at_node[s[0]].append(i)
    cursors=[len(adjacency[s[0]]) for s in states]
    assert sum(cursors)==len(transitions)==104404
    aq=deque()
    aq_set=set()
    closures=read(LIFT/"result","closing_digits")
    closure_complete=[True]*len(nodes)
    assert (len(nodes),len(edges),len(states),len(completed))==(16055,25526,73533,9700)
    status="RUNNING"
    witness=None
    physical_interrupted=None
    augmented_interrupted=None
    centre_interrupted=None
    pending_children=None
    centre_checks=0
    expansions=0
    current_physical=None
    current_augmented=None

    def schedule(aid):
        if cursors[aid]<len(adjacency[states[aid][0]]) and aid not in aq_set:
            aq.append(aid)
            aq_set.add(aid)

    def test_control(aid):
        nonlocal witness,status
        node,r,depthcap=states[aid]
        if depthcap!=MIN_PAIRS:
            return False
        assert closure_complete[node]
        for digit in closures[node]:
            if (r+digit)%11==0:
                path=control.path_to(aid,aparents,edges)
                witness=control.arithmetic_control(states[aid],digit,path)
                witness["augmented_state_id"]=aid
                witness["status"]="NEW_FRONTIER_CONTROL_PENDING_LEAN"
                status=("QUALIFYING_ORIGINAL_CONTROL_FOUND" if
                        witness["all_recorded_checks_pass"] else
                        "QUALIFYING_PHYSICAL_PATH_ARITHMETIC_FAILED")
                return True
        return False

    def drain_augmented():
        nonlocal status,augmented_interrupted,current_augmented
        while aq:
            if time.monotonic()>=deadline:
                status="WALL_BOUND_DURING_AUGMENTED_PROPAGATION"
                return
            aid=aq.popleft()
            aq_set.remove(aid)
            current_augmented=aid
            node,r,depthcap=states[aid]
            assert closure_complete[node]
            while cursors[aid]<len(adjacency[node]):
                offset=cursors[aid]
                ei=adjacency[node][offset]
                e=edges[ei]
                nxt=(e["to"],(-r-e["input"])%11,min(MIN_PAIRS,depthcap+1))
                created=nxt not in aindex
                if created:
                    if len(states)>=MAX_AUGMENTED:
                        status="AUGMENTED_STATE_BOUND"
                        augmented_interrupted={"augmented_state_id":aid,
                                               "next_adjacency_offset":offset,
                                               "saved_edge_id":ei}
                        return
                    nid=len(states)
                    aindex[nxt]=nid
                    states.append(nxt)
                    aparents.append([aid,ei])
                    cursors.append(0)
                    at_node[nxt[0]].append(nid)
                else:
                    nid=aindex[nxt]
                transitions.append([aid,nid,ei])
                cursors[aid]+=1
                if created:
                    schedule(nid)
                    if test_control(nid):
                        augmented_interrupted={"augmented_state_id":aid,
                                               "next_adjacency_offset":cursors[aid]}
                        return
                if time.monotonic()>=deadline:
                    status="WALL_BOUND_DURING_AUGMENTED_PROPAGATION"
                    augmented_interrupted={"augmented_state_id":aid,
                                           "next_adjacency_offset":cursors[aid]}
                    return
            current_augmented=None

    for aid,s in enumerate(states):
        assert not (s[2]==MIN_PAIRS and any((s[1]+d)%11==0 for d in closures[s[0]]))

    while physical_queue and status=="RUNNING":
        if time.monotonic()>=deadline:
            status="WALL_BOUND_BEFORE_PHYSICAL_EXPANSION"
            break
        source_id=physical_queue.popleft()
        current_physical=source_id
        assert source_id not in completed and source_id not in initial_completed
        children=mod.physical.next12(nodes[source_id])
        pending_children=children
        for child_index,(target,a,y) in enumerate(children):
            if time.monotonic()>=deadline:
                status="WALL_BOUND_DURING_PHYSICAL_EXPANSION"
                physical_interrupted={"node":source_id,"next_child_index":child_index}
                break
            if target[1]>6:
                continue
            created=target not in index
            if created:
                if len(nodes)>=MAX_PHYSICAL:
                    status="PHYSICAL_STATE_BOUND"
                    physical_interrupted={"node":source_id,"next_child_index":child_index}
                    break
                nid=len(nodes)
                index[target]=nid
                nodes.append(target)
                depths.append(depths[source_id]+1)
                parents.append({"from":source_id,"to":nid,"input":a,"output":y})
                physical_queue.append(nid)
                closures.append([])
                closure_complete.append(False)
            else:
                nid=index[target]
            ei=len(edges)
            edges.append({"from":source_id,"to":nid,"input":a,"output":y})
            adjacency[source_id].append(ei)
            for aid in at_node[source_id]:
                schedule(aid)
            if created:
                ports,g=target
                if g==6:
                    for digit in range(10):
                        if time.monotonic()>=deadline:
                            centre_interrupted={"node":nid,"next_digit":digit}
                            status="WALL_BOUND_DURING_NEW_CENTRE_CHECK"
                            break
                        centre_checks+=1
                        if ((11,11),0) in mod.flush(ports,(),2*digit):
                            closures[nid].append(digit)
                if centre_interrupted:
                    physical_interrupted={"node":source_id,"next_child_index":child_index+1}
                    break
                closure_complete[nid]=True
        if status!="RUNNING":
            break
        completed.add(source_id)
        expansions+=1
        pending_children=None
        current_physical=None
        drain_augmented()
    if status=="RUNNING":
        drain_augmented()
        if status=="RUNNING":
            assert not physical_queue and not aq
            assert len(completed)==len(nodes)
            status="FULL_PHYSICAL_GRAPH_CLOSED_NO_QUALIFYING_CENTRE"

    seconds=time.monotonic()-started
    closing=[{"node":i,"digits":ds} for i,ds in enumerate(closures) if ds]
    report={
        "status":status,"verification":"NUMERICAL_ONLY_PENDING_LEAN",
        "started_at_utc":start_utc,"finished_at_utc":datetime.now(timezone.utc).isoformat(),
        "seconds":seconds,"limits":{"total_physical_states":MAX_PHYSICAL,
                                  "total_augmented_states":MAX_AUGMENTED,"wall_seconds":MAX_SECONDS},
        "original_physical_states":16055,"original_physical_edges":25526,
        "original_completed_physical_states":9700,"original_augmented_states":73533,
        "original_augmented_transitions":104404,
        "physical_states":len(nodes),"physical_edges":len(edges),
        "completed_physical_states":len(completed),"queued_physical_states":len(physical_queue),
        "newly_completed_physical_states":expansions,
        "current_physical_state":current_physical,
        "physical_interrupted_expansion":physical_interrupted,
        "new_centre_digit_checks":centre_checks,"centre_interrupted":centre_interrupted,
        "augmented_states":len(states),"augmented_transitions":len(transitions),
        "queued_augmented_states":len(aq),"current_augmented_state":current_augmented,
        "augmented_interrupted_expansion":augmented_interrupted,
        "closing_nodes":closing,"minimum_m":12,
        "ordinary_target":"[11,11] ++ replicate m 0",
        "flush_pair_target":[11,11],"final_center":0,
        "source_center":"some(2*d), 0<=d<10",
        "residue_step":"(-r-a) mod11","centre_condition":"(r+d)%11=0",
        "original_completed_physical_transitions_recomputed":0,
        "native_processes":0,"actual196_membership_claimed":False,
        "physical_graph_closed":status=="FULL_PHYSICAL_GRAPH_CLOSED_NO_QUALIFYING_CENTRE",
        "script_sha256":sha(Path(__file__)),
        "input_graph_commit":"54f22b59e6bdc4c635b79adf703e841020b385dd",
        "input_saved_lift_commit":"1c7552931b760601ae568889e50cd464414f1f2d",
    }
    data={
        "nodes":nodes,"edges":edges,"depths":depths,"parents":parents,
        "completed":sorted(completed),"physical_frontier":list(physical_queue),
        "physical_interrupted":physical_interrupted,
        "pending_physical_children":pending_children,
        "closing_digits":closures,"closure_complete":closure_complete,
        "centre_interrupted":centre_interrupted,
        "augmented_states":states,"augmented_parents":aparents,
        "augmented_transitions":transitions,"augmented_cursors":cursors,
        "augmented_frontier":list(aq),"augmented_interrupted":augmented_interrupted,
    }
    for name,value in data.items():
        write_gz(name,value)
    (OUT/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    (OUT/"witness.json").write_text(json.dumps(witness,indent=2)+"\n")
    print(json.dumps(report,indent=2))
    if witness:
        print(json.dumps({k:v for k,v in witness.items()
                          if k not in ["coefficient_rows","path",
                                       "source_coefficients","source_digits_little_endian"]},indent=2))
        assert witness["all_recorded_checks_pass"]


if __name__=="__main__":
    main()
