"""First source-bound functional controls for accepted INIT and cutoff units.
No historical emitter, native census, solver, Lean tool, or proof is invoked.
"""
import argparse, contextlib, copy, hashlib, importlib.util, json, resource
import sys, time, traceback
from pathlib import Path
from types import SimpleNamespace
ROOT = Path(__file__).resolve().parent
TAG = "P196AnchoredReachableCutoffV1"
INIT = ("INIT",)
STATES = (
 ("INIT",),(0,0,0,0),(1,0,0,0),(1,0,0,1),(1,0,0,2),(1,0,0,3),
 (1,0,0,4),(1,0,0,5),(1,0,0,6),(1,0,0,7),(1,0,0,8),(1,0,0,9),
 (0,0,1,0),(1,0,1,0),(0,1,0,0),(1,1,0,0),(1,1,0,1),(1,1,0,2),
 (1,1,0,3),(1,1,0,4),(1,1,0,5),(1,1,0,6),(1,1,0,7),(1,1,0,8),
 (1,1,0,9),(0,1,1,0),(1,1,1,0))
OLD, CALLS, POSITIVE, REFUSALS, MODULES = {}, {"init":0,"cutoff":0}, [], [], {}
MISSING = object()
def need(v,msg):
    if not v: raise AssertionError(msg)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def canonical(v):
    return json.dumps(v,sort_keys=True,separators=(",",":"),ensure_ascii=True,allow_nan=False).encode("ascii")
def save(path,v): path.write_text(json.dumps(v,indent=2,sort_keys=True)+"\n")
def forbidden(label):
    def fail(*a,**kw):
        OLD[label]=OLD.get(label,0)+1
        raise RuntimeError("Forbidden historical call: "+label)
    return fail
def input_pins(manifest):
    pins=[]
    for row in manifest["files"]:
        p=ROOT/row["path"]
        need(p.is_file() and not p.is_symlink(),"Missing input")
        raw=p.read_bytes()
        need(len(raw)==row["bytes"] and sha(raw)==row["sha256"],"Input differs: "+row["path"])
        pins.append({"path":row["path"],"bytes":len(raw),"sha256":sha(raw)})
    return pins
def proof_gate(path,name,source,obj,official,endpoint,flags):
    raw=path.read_bytes(); v=json.loads(raw)
    need(v["status"]=="PASS" and v["module_count"]==1 and
         v["fresh_kernel_replays"]==1 and v["fresh_endpoint_audits"]==8,"Full acceptance required")
    need(not v["incomplete_modules"] and v["accepted_dependency_compiles"]==0 and
         v["accepted_dependency_replays"]==0 and v["source_recompiles_during_official_gate"]==0,"Acceptance scope")
    need(set(v["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"},"Axiom policy")
    row,=v["modules"]
    need(row["name"]==name and row["source_sha256"]==source and row["object_sha256"]==obj and
         row["official_receipt_sha256"]==official and endpoint in row["endpoints"] and
         len(row["endpoints"])==8 and set(row["ordered_axiom_audit"])==set(row["endpoints"]),"Accepted identity")
    need(all(set(xs)<={"propext","Classical.choice","Quot.sound"} for xs in row["ordered_axiom_audit"].values()),"Unexpected axiom")
    need(all(v[k] is True for k in flags),"Required theorem fact absent")
    need(v["full_native_cnf_equivalence_claimed"] is False and
         v["invariant_existence_asserted"] is False and v["all_time_196_claim"] is False,"Claim scope")
    return {"name":name,"source_sha256":source,"object_sha256":obj,
            "official_receipt_sha256":official,"endpoint":endpoint,"primary_sha256":sha(raw)}
def load_modules():
    names=["reachable_cutoff_adapter","inactive_tail_adapter","incoming_profile_adapter",
           "inactive_profile_adapter","folded","profile_rc_init_only_adapter","cutoff21_adapter"]
    need(not any(n in sys.modules for n in names),"Clean module scope required")
    for n in names:
        spec=importlib.util.spec_from_file_location(n,ROOT/"sources"/(n+".py"))
        mod=importlib.util.module_from_spec(spec); sys.modules[n]=mod
        spec.loader.exec_module(mod); MODULES[n]=mod
    for n,fs in {
      "reachable_cutoff_adapter":["add_reachable_cutoff_order"],
      "inactive_tail_adapter":["add_inactive_tail_canonicalization"],
      "incoming_profile_adapter":["add_source_union_closure"],
      "inactive_profile_adapter":["add_inactive_profile_guards"],
      "folded":["states","step","finish","F_transducer","unsafe_word"]}.items():
        for f in fs: setattr(MODULES[n],f,forbidden(n+"."+f))
class Journal:
    def __init__(self,prefix): self.prefix=copy.deepcopy(prefix); self.added=[]
    def __len__(self): return len(self.prefix)+len(self.added)
    def append(self,c): self.added.append(list(c))
    def __iter__(self): return forbidden("old_clause_iteration")()
    def __getitem__(self,i):
        if i==-1 and self.added: return self.added[-1]
        return forbidden("old_clause_access")()
class IDs:
    def __init__(self,pairs):
        self.obj2id=dict(pairs); self.top=max(self.obj2id.values())+17
    def id(self,*a): return forbidden("IDPool.id")(*a)
class Fixture:
    def __init__(self,n,order):
        self.k=n; self.seed=196
        keys=[("unrelated","sentinel")]+[(TAG,q) for q in range(20,n)]
        keys += [("Rc",a,b,s) for s in STATES for b in range(n) for a in range(n)]
        if order=="reversed_gapped":
            keys.reverse(); pairs=[(k,1009+3*i) for i,k in enumerate(keys)]
        else: pairs=[(k,i+1) for i,k in enumerate(keys)]
        self.ids=IDs(pairs)
        seed=self.ids.obj2id[("Rc",0,0,INIT)]
        self.cnf=Journal([[seed],[self.ids.obj2id[("unrelated","sentinel")],-seed]])
        self.solver=SimpleNamespace(solve=forbidden("solver.solve"),add_clause=forbidden("solver.add_clause"))
        for flag in ("_direct_closure_applied","_inactive_profile_constraints_applied",
                     "_inactive_collector_constraints_applied","_reverse_profile_collectors_applied",
                     "_anchored_reachable_cutoff_applied"): setattr(self,flag,True)
        self.closure=MODULES["inactive_profile_adapter"].expected_profile_record(n)
        self.reachable=MODULES["inactive_tail_adapter"].expected_parent_record(n)
    def clause(self,c):
        need(type(c) is list and len(c)==1 and type(c[0]) is int and c[0]!=0,"One unit required")
        self.cnf.append(c)
def snapshot(f):
    p=f.ids.obj2id
    return repr((f.ids.top,tuple(p.items()) if isinstance(p,dict) else repr(p),
                 f.cnf.prefix,f.cnf.added,
                 sorted((k,repr(v)) for k,v in vars(f).items() if k.startswith("_"))))
def invoke(kind,f,positional=False):
    CALLS[kind]+=1
    if kind=="init":
        fn=MODULES["profile_rc_init_only_adapter"].add_profile_rc_init_only
        if positional: return fn(f,ROOT/"sources",f.closure)
        return fn(f,ROOT/"sources",closure_record=f.closure)
    return MODULES["cutoff21_adapter"].add_cutoff21_lower_bound(f,f.reachable)
def positive(kind,n,order):
    f=Fixture(n,order); old=copy.deepcopy(f.cnf.prefix)
    pool=repr(tuple(f.ids.obj2id.items())); top=f.ids.top; result=invoke(kind,f)
    inverse={v:k for k,v in f.ids.obj2id.items()}
    decoded=[(lit>0,inverse[abs(lit)]) for c in f.cnf.added for lit in c]
    if kind=="init":
        expected=[(False,("Rc",a,b,INIT)) for a in range(n) for b in range(n) if a or b]
        need(decoded==expected,"Exact INIT key domain/order/sign")
        seed=f.ids.obj2id[("Rc",0,0,INIT)]
        need(all(c!=[seed] and c!=[-seed] for c in f.cnf.added),"Seed must remain untouched")
        need(result["clauses"]==result["literal_occurrences"]==n*n-1 and result["variables"]==0 and
             result["original_positive_seed_retained"] is True and result["positive_seed_reemitted"] is False,"INIT accounting")
        need(f._profile_rc_init_only_applied is True,"INIT success marker")
    else:
        need(decoded==[(True,(TAG,20))],"Exactly active20 must be positive")
        need(result["clauses"]==result["literals"]==1 and result["new_variables"]==0 and
             result["effective_cutoff_interval"]==[21,n] and result["cutoff_fixed_in_advance"] is False,"Cutoff accounting")
        need(f._cutoff21_lower_bound_applied is True,"Cutoff success marker")
    need(len(decoded)==len(set(decoded)) and f.ids.top==top and
         repr(tuple(f.ids.obj2id.items()))==pool and f.cnf.prefix==old,"No duplicate or old mutation")
    POSITIVE.append({"kind":kind,"n":n,"allocation_order":order,"unit_count":len(decoded),
       "unit_sha256":sha(canonical(f.cnf.added)),"decoded_sha256":sha(canonical(decoded)),
       "old_clauses_retained":True,"new_variables":0,"result":result})
    return f
@contextlib.contextmanager
def patch(obj,name,value):
    old=getattr(obj,name,MISSING); setattr(obj,name,value)
    try: yield
    finally:
        if old is MISSING: delattr(obj,name)
        else: setattr(obj,name,old)
def change_key(f,old,new):
    v=f.ids.obj2id.pop(old); need(new not in f.ids.obj2id,"Fixture collision"); f.ids.obj2id[new]=v
def refusal(kind,label,mutate=None,*,fixture=None,positional=False):
    f=fixture or Fixture(23,"reversed_gapped")
    with contextlib.ExitStack() as stack:
        if mutate: mutate(f,stack)
        before=snapshot(f); historical=dict(OLD)
        try: invoke(kind,f,positional)
        except (ValueError,TypeError) as e: error=type(e).__name__; message=str(e)
        else: raise AssertionError("Expected refusal: "+label)
        need(snapshot(f)==before and OLD==historical,"Refusal mutated fixture: "+label)
        REFUSALS.append({"kind":kind,"case":label,"exception":error,"message":message,"mutation":False})

def shared_refusals(kind):
    rn="closure" if kind=="init" else "reachable"
    for label,v in [("bool",True),("float",23.0),("below_minimum",19)]:
        refusal(kind,"state_count_"+label,lambda f,s,v=v:setattr(f,"k",v))
    names=(("_direct_closure_applied","_inactive_profile_constraints_applied",
            "_inactive_collector_constraints_applied","_reverse_profile_collectors_applied")
           if kind=="init" else ("_anchored_reachable_cutoff_applied","_reverse_profile_collectors_applied"))
    for n in names: refusal(kind,"missing_"+n,lambda f,s,n=n:delattr(f,n))
    flag=names[0]
    refusal(kind,"integer_parent_flag",lambda f,s:setattr(f,flag,1))
    refusal(kind,"record_missing",lambda f,s:getattr(f,rn).pop("states"))
    refusal(kind,"record_extra",lambda f,s:getattr(f,rn).update(extra=False))
    refusal(kind,"record_changed",lambda f,s:getattr(f,rn).update(states=24))
    refusal(kind,"record_float",lambda f,s:getattr(f,rn).update(states=23.0))
    refusal(kind,"record_boolean",lambda f,s:getattr(f,rn).update(states=True))
    refusal(kind,"record_not_dict",lambda f,s:setattr(f,rn,[]))
    for label,v in [("zero",0),("negative",-1),("boolean",True),("float",7.0)]:
        refusal(kind,"id_"+label,lambda f,s,v=v:f.ids.obj2id.__setitem__(("unrelated","sentinel"),v))
    refusal(kind,"id_above_top",lambda f,s:f.ids.obj2id.__setitem__(("unrelated","sentinel"),f.ids.top+1))
    refusal(kind,"id_duplicate",lambda f,s:f.ids.obj2id.__setitem__(("new_unrelated",),next(iter(f.ids.obj2id.values()))))
    refusal(kind,"top_float",lambda f,s:setattr(f.ids,"top",float(f.ids.top)))
    refusal(kind,"pool_not_dict",lambda f,s:setattr(f.ids,"obj2id",[]))
    marker="_profile_rc_init_only_applied" if kind=="init" else "_cutoff21_lower_bound_applied"
    refusal(kind,"integer_application_marker",lambda f,s:setattr(f,marker,0))
def init_refusals():
    k="init"
    refusal(k,"positional_record",positional=True)
    refusal(k,"wrong_record_handoff",lambda f,s:setattr(f,"closure",{"schema":"inactive-profile-rc-raw-support","states":23}))
    refusal(k,"seed_changed",lambda f,s:setattr(f,"seed",195))
    refusal(k,"seed_float",lambda f,s:setattr(f,"seed",196.0))
    refusal(k,"missing_initial_cell",lambda f,s:f.ids.obj2id.pop(("Rc",22,22,INIT)))
    refusal(k,"missing_other_representative_cell",lambda f,s:f.ids.obj2id.pop(("Rc",22,22,(1,1,1,0))))
    for label,new in [
      ("coordinate_boolean",("Rc",False,0,INIT)),("coordinate_float",("Rc",0.0,0,INIT)),
      ("coordinate_high",("Rc",23,0,INIT)),("bad_initial",("Rc",0,0,("BAD_INIT",)))]:
        refusal(k,label,lambda f,s,new=new:change_key(f,("Rc",0,0,INIT),new))
    for label,st in [("nonrepresentative",(1,0,1,1)),("native_flag_boolean",(True,0,0,0)),
                    ("digit_high",(1,0,0,10)),("native_tuple_short",(1,0,0))]:
        refusal(k,label,lambda f,s,st=st:change_key(f,("Rc",0,0,(1,0,0,0)),("Rc",0,0,st)))
    p=MODULES["incoming_profile_adapter"]; n=MODULES["inactive_profile_adapter"]; folded=MODULES["folded"]
    refusal(k,"profile_source_pin",lambda f,s:s.enter_context(patch(p,"__file__",ROOT/"sources"/"cutoff21_adapter.py")))
    refusal(k,"narrow_source_pin",lambda f,s:s.enter_context(patch(n,"__file__",ROOT/"sources"/"cutoff21_adapter.py")))
    refusal(k,"profile_module_identity",lambda f,s:s.enter_context(patch(n,"profile",SimpleNamespace())))
    reps=list(p.REPRESENTATIVES); reps[0]=False
    refusal(k,"representative_boolean",lambda f,s:s.enter_context(patch(p,"REPRESENTATIVES",tuple(reps))))
    aliases=list(p.REPRESENTATIVES); aliases[1]=0
    refusal(k,"extra_initial_alias",lambda f,s:s.enter_context(patch(p,"REPRESENTATIVES",tuple(aliases))))
    refusal(k,"loaded_folded_path",lambda f,s:s.enter_context(patch(folded,"__file__",ROOT/"sources"/"cutoff21_adapter.py")))
    refusal(k,"initial_list",lambda f,s:s.enter_context(patch(folded,"INIT",["INIT"])))
def cutoff_refusals():
    k="cutoff"
    refusal(k,"N20_no_active20",fixture=Fixture(20,"linear"))
    refusal(k,"missing_first_active",lambda f,s:f.ids.obj2id.pop((TAG,20)))
    refusal(k,"missing_later_active",lambda f,s:f.ids.obj2id.pop((TAG,22)))
    refusal(k,"extra_active",lambda f,s:f.ids.obj2id.__setitem__((TAG,23),f.ids.top-1))
    refusal(k,"active_coordinate_float",lambda f,s:change_key(f,(TAG,20),(TAG,20.0)))
    refusal(k,"active_coordinate_low",lambda f,s:change_key(f,(TAG,20),(TAG,19)))
    refusal(k,"active_key_extra_coordinate",lambda f,s:change_key(f,(TAG,20),(TAG,20,0)))
    r=MODULES["reachable_cutoff_adapter"]
    refusal(k,"convention_changed",lambda f,s:s.enter_context(patch(r,"PAIR_SYMBOLS",18)))

def main():
    p=argparse.ArgumentParser(); p.add_argument("--output",required=True); args=p.parse_args()
    out=Path(args.output).resolve()
    need(not out.exists() and out!=ROOT and ROOT not in out.parents,"Fresh output outside packet required")
    out.mkdir(parents=True)
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(120,120))
    start=time.monotonic(); code=1
    result={"schema":"p196-init-cutoff-first-functional-controls-v1","status":"RUNNING",
      "P196":"UNRESOLVED","program_sha256":sha(Path(__file__).read_bytes()),
      "adapter_calls":CALLS,"historical_calls":OLD,"positive_cases":POSITIVE,"refusals":REFUSALS,
      "solver_queries":0,"Lean_calls":0,"proof_replays":0,"old_controls_repeated":0,
      "native_census_calls":0,"native_query_calls":0,"full_numeric_CNF_equivalence_claimed":False,
      "combined_witness_acceptance_claimed":False}
    save(out/"receipt.json",result)
    try:
        plan_raw=(ROOT/"control_plan.json").read_bytes(); plan=json.loads(plan_raw)
        need(plan["program_sha256"]==result["program_sha256"],"Program differs")
        review_raw=(ROOT/"independent_review.json").read_bytes(); review=json.loads(review_raw)
        need(review["status"]=="PASS_INIT_CUTOFF_FIRST_CONTROL_SOURCE_REVIEW" and
             review["program_sha256"]==result["program_sha256"] and
             review["plan_sha256"]==sha(plan_raw),"Independent final control-source review required")
        raw=(ROOT/"input_manifest.json").read_bytes()
        need(sha(raw)==plan["input_manifest_sha256"],"Input manifest differs")
        manifest=json.loads(raw); result["inputs_before"]=input_pins(manifest)
        result["proof_gates"]=[
          proof_gate(ROOT/"proofs"/"cutoff_verification.json","ReachableCutoffLowerBound",
            "b8d088a4432b2a9546e399faad7b4dd3e0fbd21c68ed6f2989ca0f9c2ba5be54",
            "128c0f02bc9e0874234a42ed7bd76306c76d1a5d0a5245d9b6014ed7d6ef03e8",
            "4679d4b25a005d3ef4584768430bce8e88964316f95f6acac05d85f655709d98",
            "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.state20_active",
            ["reachable_cutoff_at_least21_proved","state20_active_proved"]),
          proof_gate(ROOT/"proofs"/"rc_verification.json","ProfileRcLeastWitness",
            "91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01",
            "76385503c9ba6c86179c1f52acb352ae18d8e4dcba723d5e919ad1c6b76c9117",
            "5648eca9cd6fb7637c1f700b9e609711f2bee5d0928642c808dbf9560505b622",
            "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_initial_iff",
            ["INIT_only_seed_proved","same_DFA_least_rows_and_support_proved"])]
        load_modules()
        initial=positive("init",20,"linear")
        positive("init",21,"linear"); positive("init",21,"reversed_gapped"); positive("init",36,"reversed_gapped")
        cutoff=positive("cutoff",21,"reversed_gapped")
        positive("cutoff",23,"linear"); positive("cutoff",36,"reversed_gapped")
        refusal("init","already_applied",fixture=initial); refusal("cutoff","already_applied",fixture=cutoff)
        shared_refusals("init"); shared_refusals("cutoff"); init_refusals(); cutoff_refusals()
        need(OLD=={} and len(POSITIVE)==7 and len(REFUSALS)==75 and CALLS=={"init":49,"cutoff":33},"Control execution scope differs")
        result["inputs_after"]=input_pins(manifest)
        need(result["inputs_after"]==result["inputs_before"],"Inputs changed")
        need((ROOT/"control_plan.json").read_bytes()==plan_raw and
             (ROOT/"independent_review.json").read_bytes()==review_raw and
             sha(Path(__file__).read_bytes())==result["program_sha256"],"Control boundary changed")
        result["status"]="PASS_FIRST_FUNCTIONAL_CONTROLS"; code=0
    except BaseException as e:
        result["status"]="FAIL_FIRST_FUNCTIONAL_CONTROLS"
        result["error"]={"type":type(e).__name__,"message":str(e),"traceback":traceback.format_exc()}
    finally:
        result["wall_seconds"]=time.monotonic()-start; result["exit_code"]=code; save(out/"receipt.json",result)
    print(json.dumps({"status":result["status"],"positive_cases":len(POSITIVE),"refusals":len(REFUSALS),
                      "adapter_calls":CALLS,"historical_calls":OLD,"exit_code":code},sort_keys=True))
    return code
if __name__=="__main__": raise SystemExit(main())
