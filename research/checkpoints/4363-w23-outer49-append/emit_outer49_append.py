"""Emit the inactive three-clause Outer49 necessary-prefix supplement."""
import argparse,ast,hashlib,itertools,json
from pathlib import Path
from types import SimpleNamespace
PINS={
 "cdcl-model.json":"f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
 "sat-mapping.json":"68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
 "cdcl_encoding.py":"7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488",
 "emit_fourth_pair_supplement.py":"7eb795c4e7c097b9ce69fb40404237abf1faead4e36b29164550aa0b74279cda"}
BASIS=json.loads("{\"schema\":\"p196-w23-outer49-necessary-basis-v1\",\"theorem\":\"W20ScalarT240.OuterThird49.caps_phase49_prefix_ne_10_6_2\",\"module\":\"P196.W20ScalarT240.OuterThird49\",\"published_commit\":\"40851a9c3ef23e775739a109646ff48a26d58b90\",\"original_verified_source_commit\":\"aaab426de4f383290b624764ef166af89de76c98\",\"consumer_git_blob\":\"5ce3975153026070d712aa33108f7b91a23b905d\",\"consumer_sha256\":\"a0ee24974423e57b1ddd20bb43a8d27a6ffd74dbfe09e192b3206171e8400c56\",\"accepted_module_key\":\"25f6a055f79d0b77965748efd934e7db5438d0b74ca32557f930b3fb0dfcb63c\",\"verification_path\":\"reports/research/W20ScalarT240OuterThird49/verification.json\",\"original_gate\":{\"run\":51571293540,\"job\":159390388944,\"fresh_official_replays\":2,\"endpoint_audits\":2},\"hypotheses\":\"capsB width rows = true; 3 <= width; k : Fin 3\",\"conclusion\":\"(rows.getD (49 + 80*k.val) []).take 3 != [10,6,2]\",\"instantiated_width\":23,\"actual_phases\":[49,129,209],\"status\":\"PREEXISTING_LEAN_VERIFIED_THEOREM_REUSED\"}")
def sha(b):return hashlib.sha256(b).hexdigest()
def one_function(raw,name):
 defs=[x for x in ast.parse(raw.decode()).body if isinstance(x,ast.FunctionDef) and x.name==name]
 assert len(defs)==1
 scope={};exec(compile(ast.Module(body=defs,type_ignores=[]),"pinned_"+name,"exec"),scope)
 return scope[name]
def truth(lit,a):
 v=True if abs(lit)==1 else a[abs(lit)]
 return v if lit>0 else not v
def decode(bits,a):return sum(1<<i for i,b in enumerate(bits) if truth(b,a))
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument("--inputs",required=True);ap.add_argument("--output",required=True)
 args=ap.parse_args();inputs=Path(args.inputs).resolve();output=Path(args.output).resolve()
 assert output!=inputs and not output.exists(),"Use a new isolated output directory."
 raw={n:(inputs/n).read_bytes() for n in PINS}
 assert all(sha(raw[n])==p for n,p in PINS.items())
 model=json.loads(raw["cdcl-model.json"]);mapping=json.loads(raw["sat-mapping.json"])
 assert len(model["X"])==240 and all(len(row)==23 for row in model["X"])
 assert len(model["dom"])==len(mapping["bits"])==28096
 blocker=one_function(raw["cdcl_encoding.py"],"blocker_clause")
 norm=one_function(raw["emit_fourth_pair_supplement.py"],"norm")
 enc=SimpleNamespace(model=SimpleNamespace(dom=model["dom"]),bits=mapping["bits"])
 clauses=[];bindings=[];total=0;rejected=0;all_ids=[]
 for t in BASIS["actual_phases"]:
  ids=model["X"][t][:3];all_ids.extend(ids);prefix=list(zip(ids,[10,6,2]))
  assert all(0<=v<len(model["dom"]) and model["dom"][v]>>x&1 for v,x in prefix)
  vectors=[mapping["bits"][v] for v in ids]
  assert all(1<=abs(b)<=306606 for vector in vectors for b in vector)
  raw_clause=blocker(enc,prefix);clause=norm(raw_clause)
  assert clause and clause not in clauses and len(clause)==len(set(clause))
  assert all(2<=abs(l)<=306606 for l in clause)
  assert all(abs(b)==1 for b in vectors[0]) and decode(vectors[0],{})==10
  free=sorted({abs(b) for v in vectors for b in v if abs(b)!=1})
  cases=0;bad=0
  for bits in itertools.product([False,True],repeat=len(free)):
   a=dict(zip(free,bits));values=[decode(v,a) for v in vectors]
   expected=values!=[10,6,2];actual=any(truth(l,a) for l in clause)
   assert actual==expected,(t,values)
   cases+=1;bad+=not actual
  assert bad==1
  total+=cases;rejected+=bad;clauses.append(clause)
  bindings.append({"phase":t,"ids":ids,"names":[model["names"][v] for v in ids],
   "original_masks":[model["dom"][v] for v in ids],"prefix":prefix,"bit_vectors":vectors,
   "raw_blocker":raw_clause,"normalized_clause":clause,"boolean_cases":cases,"rejected":bad})
 assert len(set(all_ids))==9 and len(clauses)==3 and rejected==3
 body="".join(" ".join(map(str,c))+" 0\n" for c in clauses)
 cnf=("c INACTIVE; original Outer49 necessary prefix exclusions only\np cnf 306606 3\n"+body).encode()
 assert all(sha((inputs/n).read_bytes())==p for n,p in PINS.items())
 output.mkdir(parents=True,exist_ok=False)
 (output/"outer49-prefix-extra.cnf").write_bytes(cnf)
 receipt={"schema":"p196-w23-outer49-three-clause-packet-v1",
  "status":"COMPUTATIONAL_LITERAL_CONTROLS_PASSED_INACTIVE","activated":False,
  "solver_calls":0,"propagation_calls":0,"transition_enumerations":0,"compiler_runs":0,
  "new_theorems":0,"new_variables":0,"sat_variables":306606,"clauses":3,"input_pins":PINS,
  "basis":BASIS,"bindings":bindings,"payload_sha256":sha(cnf),"payload_bytes":len(cnf),
  "body_sha256":sha(body.encode()),"source_sha256":sha(Path(__file__).read_bytes()),
  "controls":{"boolean_assignments":total,"rejected_assignments":rejected,"mismatches":0,
   "domain_guards":9,"fixed_heads_retained_before_normalization":3,
   "actual_ids_distinct":True,"original_inputs_unchanged":True},
  "scope":"Inactive append for a preserved safe epoch only. No existing source, query, frontier, learned clause, or native state is changed."}
 (output/"receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
 print(json.dumps({k:receipt[k] for k in ["status","source_sha256","payload_sha256","payload_bytes","clauses","new_variables","controls"]}))
if __name__=="__main__":main()

