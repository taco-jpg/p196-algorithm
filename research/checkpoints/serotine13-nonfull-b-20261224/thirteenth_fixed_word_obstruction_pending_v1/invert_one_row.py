"""One exact nongrowth inverse of the fixed m14 paired word.
No twelve-port product is expanded. Bound500 layered inverse states/30 seconds.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,time

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/"p196_twelfth_recovery"
CONTROL=ROOT.parent/"p196_twelfth_frontier_continuation/result/witness.json"
MAX_STATES=500
MAX_SECONDS=30

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod

def forbidden(*args,**kwargs):
    raise RuntimeError("No twelve-port product or graph expansion is permitted")

def main():
    assert not (ROOT/"started.json").exists(),"No automatic second fixed-word inverse"
    start=time.monotonic();deadline=start+MAX_SECONDS
    stamp=datetime.now(timezone.utc).isoformat()
    ROOT.mkdir(exist_ok=True,parents=True)
    (ROOT/"started.json").write_text(json.dumps({
        "started_at_utc":stamp,"states_cap":MAX_STATES,"seconds_cap":MAX_SECONDS,
        "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    },indent=2)+"\n")
    original=json.loads(CONTROL.read_text())
    half=original["source_half"];target_centre=original["source_center"]
    assert half==[11,8,8,6,7,2,16,9,0,3,0,4,2,9,0,8] and target_centre==10
    helper=BASE/"original_5000/explore_twelfth_odd_center.py"
    assert hashlib.sha256(helper.read_bytes()).hexdigest()=="f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053"
    mod=load("fixed_single_nongrowth",helper)
    mod.physical.next12=forbidden
    mod.physical.feed=forbidden
    initial=(0,0,0,-1,True)
    nodes=[{"depth":0,"state":initial,"residue":0}]
    parents=[None];edges=[];layers=[[0]];status="RUNNING";interrupted=None
    for depth,wanted in enumerate(half):
        nxt=[];index={}
        for source_id in layers[-1]:
            item=nodes[source_id];state=tuple(item["state"])
            for a in range(19):
                if time.monotonic()>=deadline:
                    status="WALL_BOUND";interrupted={"depth":depth,"node":source_id,"input":a};break
                for y,target in mod.physical.nexts(state,a):
                    if y!=wanted:continue
                    residue=(-item["residue"]-a)%11
                    key=(target,residue)
                    if key not in index:
                        if len(nodes)>=MAX_STATES:
                            status="STATE_BOUND";interrupted={"depth":depth,"node":source_id,"input":a};break
                        target_id=len(nodes);index[key]=target_id;nxt.append(target_id)
                        nodes.append({"depth":depth+1,"state":target,"residue":residue})
                        parents.append({"from":source_id,"to":target_id,"input":a,"output":y})
                    edges.append({"from":source_id,"to":index[key],"input":a,"output":y})
                if interrupted:break
            if interrupted:break
        layers.append(nxt)
        if interrupted:break
    candidates=[];witness=None;centres_checked=0
    if not interrupted:
        for node_id in layers[-1]:
            item=nodes[node_id];state=tuple(item["state"])
            for d in range(10):
                if time.monotonic()>=deadline:
                    status="WALL_BOUND_AT_CENTRE";interrupted={"node":node_id,"centre_digit":d};break
                centres_checked+=1
                if not (mod.terminal(state,2*d) and mod.terminal_extra(state,2*d)==()
                        and mod.terminal_center(state,2*d)==target_centre):continue
                candidates.append({"node":node_id,"centre_digit":d,"residue":item["residue"]})
                if (item["residue"]+d)%11:continue
                path=[];j=node_id
                while j:
                    e=parents[j];path.append(e);j=e["from"]
                path.reverse();source_half=[e["input"] for e in path]
                low=[min(a,9) for a in source_half]
                if source_half[0]-low[0]==0:low[0]-=1
                assert 0<=low[0]<=9 and 0<source_half[0]-low[0]<=9
                high=[a-b for a,b in zip(source_half,low)]
                digits=low+[d]+list(reversed(high))
                seed=sum(a*10**i for i,a in enumerate(digits))
                values=[seed]
                for _ in range(14):values.append(values[-1]+int(str(values[-1])[::-1]))
                widths=[len(str(n)) for n in values]
                columns=[[int(a)+int(b) for a,b in zip(str(n)[::-1],str(n))] for n in values]
                carries=[widths[i+1]-widths[i] for i in range(14)]
                old_values=[int(x) for x in original["orbit"]]
                actual196=[196]
                for _ in range(18):actual196.append(actual196[-1]+int(str(actual196[-1])[::-1]))
                checks={
                    "source_width33":widths[0]==33,"incoming_carry0":carries[0]==0,
                    "source_word_exact":columns[0]==source_half+[2*d]+list(reversed(source_half)),
                    "image_same_full_m14_word":columns[1]==original["source_coefficients"],
                    "second_iterate_joins_original_first":values[2]==old_values[1],
                    "entire_original_tail_retained":values[2:]==old_values[1:],
                    "all_mod11_zero":all(n%11==0 for n in values),
                    "shifted_mod9":all(n%9==actual196[k+4]%9 for k,n in enumerate(values)),
                    "first_palindrome14":[k for k,n in enumerate(values) if str(n)==str(n)[::-1]]==[14],
                    "original_clock_retained":carries==[0]+original["carries"],
                    "thirteenth_prefix":[5,14,3]==columns[0][:3],
                }
                witness={"status":"FULL_EARLIER_ORIGINAL_CONTROL_PENDING_LEAN",
                         "node":node_id,"incoming_state":item,"source_half":source_half,
                         "source_center":2*d,"source_digits_little_endian":digits,
                         "seed":str(seed),"orbit":[str(n) for n in values],
                         "widths":widths,"carries":carries,"coefficient_rows":columns,
                         "residues_mod11":[n%11 for n in values],
                         "residues_mod9":[n%9 for n in values],
                         "palindrome_indices":[k for k,n in enumerate(values) if str(n)==str(n)[::-1]],
                         "path":path,"checks":checks,"all_checks_pass":all(checks.values()),
                         "actual196_membership_claimed":False,
                         "original_m14_seed":original["seed"],"m":14}
                status="GENUINE_ONE_ROW_PREDECESSOR_CONTROL_FOUND"
                break
            if witness or interrupted:break
        if status=="RUNNING":status="CLOSED_FIXED_WORD_INVERSE_NO_QUALIFYING_PREDECESSOR"
    report={"status":status,"verification":"NUMERICAL_ONLY_PENDING_LEAN",
            "started_at_utc":stamp,"finished_at_utc":datetime.now(timezone.utc).isoformat(),
            "seconds":time.monotonic()-start,"limits":{"states":MAX_STATES,"wall_seconds":MAX_SECONDS},
            "states":len(nodes),"edges":len(edges),"layer_sizes":[len(x) for x in layers],
            "source_clock":0,"target_half":half,"target_center":target_centre,
            "centre_checks":centres_checked,"centre_candidates":candidates,"interrupted":interrupted,
            "input_control_commit":"52d1d1fd375e72ed7f83f8e040907f2aa5ea147b",
            "input_control_sha256":hashlib.sha256(CONTROL.read_bytes()).hexdigest(),
            "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "new_twelve_port_expansions":0,"old_inverse_or_W3_graph_regenerated":False,
            "native_processes":0,"actual196_membership_claimed":False}
    for name,value in [("nodes",nodes),("edges",edges),("parents",parents),("layers",layers),
                       ("report",report),("witness",witness)]:
        (ROOT/(name+".json")).write_text(json.dumps(value,indent=2)+"\n")
    print(json.dumps(report,indent=2))
    if witness:
        print(json.dumps({k:v for k,v in witness.items() if k not in
                          ["coefficient_rows","path","source_digits_little_endian"]},indent=2))
        assert witness["all_checks_pass"]

if __name__=="__main__":
    main()
