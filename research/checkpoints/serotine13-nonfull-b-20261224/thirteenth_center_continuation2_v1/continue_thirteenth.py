"""One authorized continuation of the exact saved thirteen-clock frontier.

Saved completed expansions, partial children, augmented cursors, and original
physical primitives are retained. Total caps:500000 physical states,2000000
augmented states,35 additional algorithm seconds. No automatic further search.
"""
from pathlib import Path
from datetime import datetime,timezone
from collections import deque,defaultdict
import gzip,hashlib,importlib.util,json,time

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/"p196_twelfth_recovery"
GRAPH=ROOT.parent/"p196_twelfth_frontier_continuation/result"
PREVIOUS=ROOT.parent/"p196_thirteenth_center_continuation"
SAVED=PREVIOUS/"result"
PREFIX=ROOT.parent/"p196_thirteenth_center_discovery/frozen_inputs"
OUT=ROOT/"result"
MAX_PHYSICAL=500000
MAX_AUGMENTED=2000000
MAX_SECONDS=35
MIN_PAIRS=14

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read(root,name):
    return json.loads(gzip.decompress((root/(name+".json.gz")).read_bytes()))

def write_gz(name,value):
    b=(json.dumps(value,separators=(",",":"))+"\n").encode()
    (OUT/(name+".json.gz")).write_bytes(gzip.compress(b,mtime=0,compresslevel=3))

def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def path_to(index,parents,edges):
    answer=[]
    while parents[index] is not None:
        previous,edge_id=parents[index]
        answer.append({"edge_id":edge_id,**edges[edge_id]})
        index=previous
    return list(reversed(answer))

def make_control(state,digit,path):
    half=[e["input"] for e in path]
    low=[min(a,9) for a in half]
    if half[0]-low[0]==0:low[0]-=1
    high=[a-b for a,b in zip(half,low)]
    digits=low+[digit]+list(reversed(high))
    seed=sum(a*10**i for i,a in enumerate(digits))
    values=[seed]
    for _ in range(14):values.append(values[-1]+int(str(values[-1])[::-1]))
    widths=[len(str(n)) for n in values]
    carries=[widths[i+1]-widths[i] for i in range(14)]
    columns=[[int(a)+int(b) for a,b in zip(str(n)[::-1],str(n))] for n in values]
    m=len(half)-2
    target_half=[11,11]+[0]*m+[11,11]
    residue=0
    for a in half:residue=(-residue-a)%11
    actual196=[196]
    for _ in range(18):actual196.append(actual196[-1]+int(str(actual196[-1])[::-1]))
    palindrome_indices=[k for k,n in enumerate(values) if str(n)==str(n)[::-1]]
    normalization_carries=[]
    normalized_output_columns=[]
    for row in columns[:-1]:
        cs=[0];out_digits=[]
        for a in row:
            out_digits.append((a+cs[-1])%10)
            cs.append((a+cs[-1])//10)
        if cs[-1]:out_digits.append(cs[-1])
        normalization_carries.append(cs)
        normalized_output_columns.append([a+b for a,b in zip(out_digits,reversed(out_digits))])
    checks={
        "m_at_least_twelve":m>=12,
        "every_numeric_reverse_add_join":all(values[k+1]==values[k]+int(str(values[k])[::-1]) for k in range(14)),
        "all_full_coefficient_joins":normalized_output_columns==columns[1:],
        "all_original_carry_values":all(normalization_carries[k][-1]==carries[k] for k in range(14)),
        "positive_canonical_source":0<digits[-1]<=9 and widths[0]==2*m+5,
        "source_word_exact":columns[0]==half+[2*digit]+list(reversed(half)),
        "original_clock_exact":carries==[0,1,0,0,1,0,0,0,1,1,0,0,0,1],
        "all_rows_mod11_zero":all(n%11==0 for n in values),
        "source_residue_exact":residue==state[1] and (residue+digit)%11==0,
        "full_final_B_word":columns[13]==target_half+[0]+list(reversed(target_half)),
        "final_width":widths[13]==2*m+9,
        "next_palindrome":str(values[14])==str(values[14])[::-1],
        "shifted_mod9":all(n%9==actual196[k+4]%9 for k,n in enumerate(values)),
    }
    return {
        "status":"COMPLETE_THIRTEENTH_CONTROL_PENDING_LEAN",
        "node":state[0],"normalized_residue":state[1],"depth_cap":state[2],
        "source_half":half,"source_center":2*digit,"source_digits_little_endian":digits,
        "seed":str(seed),"m":m,"orbit":[str(n) for n in values],"widths":widths,
        "carries":carries,"coefficient_rows":columns,"residues_mod11":[n%11 for n in values],
        "residues_mod9":[n%9 for n in values],
        "palindrome_indices":palindrome_indices,
        "first_palindrome_index":palindrome_indices[0] if palindrome_indices else None,
        "first_hit_control":bool(palindrome_indices and palindrome_indices[0]==14),
        "normalization_carries":normalization_carries,
        "normalized_output_columns":normalized_output_columns,
        "path":path,"checks":checks,"all_recorded_checks_pass":all(checks.values()),
        "actual196_membership_claimed":False,
    }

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
    assert sha(PREFIX/"prefix_layers.json")=="40d265c16f408effdc243a07fd408b2039a971168f2fed6438710a876cb09bd6"
    assert sha(PREFIX/"prefix_edges.json")=="86ca362412639d359bb4041a7e631c02b9bb9665fd666460b356635ada4cbc9d"
    assert sha(PREFIX/"explore_thirteenth_prefix_four.py")=="8ddff23a4a8a54e3a5266c49d8f5311879e295868ee090be62bab43d3ffe32bb"
    assert sha(GRAPH/"nodes.json.gz")=="7449901e64b17afc39ea107d94fb2b49f420ddea2e4f4ffa868b4b20653f8040"
    assert sha(GRAPH/"edges.json.gz")=="7981e6b19e811833a32f694a8dc71f5775c6562152819892280277c98bb91756"
    assert sha(GRAPH/"completed.json.gz")=="cf733619e2509e6ef90e6f6e40ba2cbdc90defb7467c9e73626763150c6f207e"
    helper=BASE/"original_5000/explore_twelfth_odd_center.py"
    assert sha(helper)=="f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053"
    mod=load_module("original_physical_primitives",helper)
    prefix=load_module("pinned_thirteenth_prefix",PREFIX/"explore_thirteenth_prefix_four.py")
    assert prefix.CLOCK==(0,1,0,0,1,0,0,0,1,1,0,0,0)
    old_nodes=[mod.node_tuple(n) for n in read(GRAPH,"nodes")]
    old_edges=read(GRAPH,"edges")
    old_completed=set(read(GRAPH,"completed"))
    old_index={s:i for i,s in enumerate(old_nodes)}
    old_out=defaultdict(list)
    for e in old_edges:
        assert e["from"] in old_completed
        old_out[(e["from"],e["input"])].append((old_nodes[e["to"]],e["output"]))
    assert (len(old_nodes),len(old_edges),len(old_completed))==(47295,75124,32896)
    prior_cache=read(SAVED,"new_twelve_component_cache")
    assert not prior_cache,"The exact prior run recorded zero new component queries"
    component_cache={}
    reused_twelve_requests=0
    fresh_twelve_component_queries=0

    def next13_cached(s):
        nonlocal reused_twelve_requests,fresh_twelve_component_queries
        ports,g=s
        assert g>=4,"The saved first four layers must not be regenerated"
        tail=(ports[1:],g)
        tail_id=old_index.get(tail)
        result=[]
        for a in prefix.inputs(g):
            for b,first_next in mod.physical.nexts(ports[0],a):
                if tail_id is not None and tail_id in old_completed:
                    reused_twelve_requests+=1
                    remaining=old_out.get((tail_id,b),())
                else:
                    key=(tail,b)
                    if key not in component_cache:
                        assert tail_id is None or tail_id not in old_completed
                        fresh_twelve_component_queries+=1
                        remaining=[]
                        for y,ts in mod.physical.feed(tail[0],b):
                            ng=prefix.next_g(g,y)
                            if ng is not None and ng<=6:
                                remaining.append(((ts,ng),y))
                        component_cache[key]=remaining
                    remaining=component_cache[key]
                for (remaining_ports,ng),y in remaining:
                    result.append((((first_next,)+remaining_ports,ng),a,y))
        return result

    old_report=json.loads((SAVED/"report.json").read_text())
    assert old_report["status"]=="PHYSICAL_STATE_BOUND"
    input_manifest=json.loads((PREVIOUS/"SNAPSHOT_MANIFEST.json").read_text())
    assert input_manifest["archive_sha256"]=="ae4a5097b8a9ac901245ba2a3edeaa2631362b0c6a49460cbe66da12a3311228"
    for entry in input_manifest["files"]:
        assert sha(PREVIOUS/entry["path"])==entry["sha256"],entry["path"]
    nodes=[mod.node_tuple(n) for n in read(SAVED,"nodes")]
    edges=read(SAVED,"edges")
    depths=read(SAVED,"depths")
    parents=read(SAVED,"parents")
    index={s:i for i,s in enumerate(nodes)}
    completed=set(read(SAVED,"completed"))
    initial_completed=set(completed)
    physical_queue=deque(read(SAVED,"physical_frontier"))
    saved_interrupted=read(SAVED,"physical_interrupted")
    assert saved_interrupted=={"node":86045,"next_child_index":35}
    saved_children=[(mod.node_tuple(x[0]),x[1],x[2])
                    for x in read(SAVED,"pending_physical_children")]
    assert len(saved_children)==40
    assert saved_interrupted["node"] not in completed
    assert saved_interrupted["node"] not in physical_queue
    physical_queue.appendleft(saved_interrupted["node"])
    saved_children_reused=False
    assert (len(nodes),len(edges),len(completed),len(physical_queue))==(150000,235171,86045,63955)
    adjacency=defaultdict(list)
    for ei,e in enumerate(edges):adjacency[e["from"]].append(ei)
    states=[tuple(x) for x in read(SAVED,"augmented_states")]
    aparents=read(SAVED,"augmented_parents")
    transitions=read(SAVED,"augmented_transitions")
    cursors=read(SAVED,"augmented_cursors")
    aindex={s:i for i,s in enumerate(states)}
    at_node=defaultdict(list)
    for i,s in enumerate(states):at_node[s[0]].append(i)
    aq=deque(read(SAVED,"augmented_frontier"))
    aq_set=set(aq)
    assert len(aq)==len(aq_set)==1
    assert read(SAVED,"augmented_interrupted") is None
    assert old_report["current_augmented_state"] is None
    assert (len(states),len(transitions))==(541907,749758)
    assert sum(cursors)==len(transitions)
    assert all(0<=cursors[i]<=len(adjacency[s[0]]) for i,s in enumerate(states))
    closures=read(SAVED,"closing_digits")
    closure_complete=read(SAVED,"closure_complete")
    assert len(closures)==len(closure_complete)==len(nodes)
    assert all(closure_complete)
    assert read(SAVED,"centre_interrupted") is None
    initial_counts={"physical_states":len(nodes),"physical_edges":len(edges),
                    "completed_physical_states":len(completed),
                    "augmented_states":len(states),"augmented_transitions":len(transitions)}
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
                path=path_to(aid,aparents,edges)
                witness=make_control(states[aid],digit,path)
                witness["augmented_state_id"]=aid
                witness["status"]="NEW_THIRTEENTH_CONTROL_PENDING_LEAN"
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

    # Continue only the one queued saved-edge update; existing completed
    # augmented transitions remain untouched.
    drain_augmented()

    while physical_queue and status=="RUNNING":
        if time.monotonic()>=deadline:
            status="WALL_BOUND_BEFORE_PHYSICAL_EXPANSION"
            break
        source_id=physical_queue.popleft()
        current_physical=source_id
        assert source_id not in completed and source_id not in initial_completed
        if source_id==saved_interrupted["node"] and not saved_children_reused:
            children=saved_children
            child_start=saved_interrupted["next_child_index"]
            saved_children_reused=True
        else:
            children=next13_cached(nodes[source_id])
            child_start=0
        pending_children=children
        for child_index in range(child_start,len(children)):
            target,a,y=children[child_index]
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

    if not saved_children_reused:
        # Preserve the inherited partial expansion if queued augmentation stops first.
        assert saved_interrupted["node"] in physical_queue
        physical_queue.remove(saved_interrupted["node"])
        current_physical=saved_interrupted["node"]
        physical_interrupted=saved_interrupted
        pending_children=saved_children
    seconds=time.monotonic()-started
    closing=[{"node":i,"digits":ds} for i,ds in enumerate(closures) if ds]
    report={
        "status":status,"verification":"NUMERICAL_ONLY_PENDING_LEAN",
        "started_at_utc":start_utc,"finished_at_utc":datetime.now(timezone.utc).isoformat(),
        "seconds":seconds,"limits":{"total_physical_states":MAX_PHYSICAL,
                                  "total_augmented_states":MAX_AUGMENTED,"wall_seconds":MAX_SECONDS},
        "input_checkpoint":"b05cdeee00774966774fa57450614d22b3be3a13",
        "input_archive_sha256":"ae4a5097b8a9ac901245ba2a3edeaa2631362b0c6a49460cbe66da12a3311228",
        "initial_counts":initial_counts,
        "saved_interrupted_children_reused":saved_children_reused,
        "saved_child_prefix_skipped":saved_interrupted["next_child_index"] if saved_children_reused else 0,
        "completed_thirteen_transitions_recomputed":0,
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
        "saved_prefix_transitions_recomputed":0,
        "reused_completed_twelve_suffix_requests":reused_twelve_requests,
        "new_component_queries_inside_thirteen_graph":fresh_twelve_component_queries,
        "old_completed_twelve_transitions_recomputed":0,
        "standalone_twelve_graph_expansions":0,
        "native_processes":0,"actual196_membership_claimed":False,
        "physical_graph_closed":status=="FULL_PHYSICAL_GRAPH_CLOSED_NO_QUALIFYING_CENTRE",
        "script_sha256":sha(Path(__file__)),
        "input_prefix_commit":"2300415ba9307a0b3807462310b163de1d29cae0",
        "reused_completed_twelve_suffix_commit":"52d1d1fd375e72ed7f83f8e040907f2aa5ea147b",
        "lean_spec_sha256":sha(ROOT/"BThirteenthCenterSearchSpec.lean.txt"),
        "original_discovery_spec_sha256":"9eb1ef00e1265cc8d94b996da8f3f789d9d2e3abd518e0f1c7faeac8a1380f69",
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
        "new_twelve_component_cache":[{"tail":key[0],"input":key[1],"outputs":value}
                                      for key,value in component_cache.items()],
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

