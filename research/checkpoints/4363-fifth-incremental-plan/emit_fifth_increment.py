"""Emit only the inactive 360-clause Fifth append to the accepted Fourth1240 base.
Uses byte-pinned original IDs and the unchanged blocker/normalization helpers.
No graph generation, support recomputation, propagation, solver or Lean invocation.
"""
from pathlib import Path
from types import SimpleNamespace
import argparse,ast,hashlib,itertools,json,time
P=Path(__file__).resolve().parent
PINS={
 "cdcl-model.json":"f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
 "sat-mapping.json":"68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
 "cdcl_encoding.py":"7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488",
 "emit_fourth_pair_supplement.py":"7eb795c4e7c097b9ce69fb40404237abf1faead4e36b29164550aa0b74279cda",
 "FIFTH_EXPORT_BINDING.json":"faed1f5c0307b65ceae2dbc28f20f1580dd7082fe5f65a573b73cb96c9933eaa",
 "BOUND_PLAN.json":"ad6d43451ac1183308ad870aa5c6ff0b614be1d05e4a1219296528741ecff2b7",
 "plan-input.json":"b342d2b8bbc2c44a77a3144f44a19764f519aa1803d26d0c2376c123d53bfde2",
 "fifth-export.txt":"7a0b8907cd8a9d1fcb198c192c91daa268d4e162339479ec8f83e1a0358a3e55"
}
FOURTH_SHA="79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef"
def sha(b):return hashlib.sha256(b).hexdigest()
def need(ok,message):
 if not ok:raise ValueError(message)
def one_function(data,name):
 defs=[x for x in ast.parse(data.decode()).body if isinstance(x,ast.FunctionDef) and x.name==name]
 need(len(defs)==1,"Missing pinned helper "+name)
 scope={};exec(compile(ast.Module(body=defs,type_ignores=[]),"pinned_"+name,"exec"),scope)
 return scope[name]
def truth(lit,assignment):
 value=True if abs(lit)==1 else assignment[abs(lit)]
 return value if lit>0 else not value
def decode(bits,assignment):
 return sum(1<<i for i,lit in enumerate(bits) if truth(lit,assignment))
def body_and_clauses(data,count):
 lines=data.splitlines(keepends=True)
 headers=[line.split() for line in lines if line.startswith(b"p ")]
 need(headers==[[b"p",b"cnf",b"306606",str(count).encode()]],"Wrong CNF header")
 body=b"".join(line for line in lines if line.strip() and not line.startswith((b"c",b"p")))
 clauses=[]
 for line in body.splitlines():
  row=list(map(int,line.split()))
  need(row and row[-1]==0 and all(1<=abs(v)<=306606 for v in row[:-1]),"Malformed clause")
  clauses.append(row[:-1])
 need(len(clauses)==count,"Wrong CNF count")
 return body,clauses
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument("--inputs",required=True);ap.add_argument("--fourth",required=True)
 args=ap.parse_args();started=time.monotonic()
 raw={}
 for name,pin in PINS.items():
  data=(Path(args.inputs)/name).read_bytes();need(sha(data)==pin,"Changed "+name);raw[name]=data
 fourth_path=Path(args.fourth);fourth=fourth_path.read_bytes()
 need(sha(fourth)==FOURTH_SHA,"Changed accepted Fourth1240")
 old_body,old_clauses=body_and_clauses(fourth,1240)
 binding=json.loads(raw["FIFTH_EXPORT_BINDING.json"]);plan=json.loads(raw["BOUND_PLAN.json"])
 saved=json.loads(raw["plan-input.json"])
 need(binding["status"]=="PASS_ACCEPTED_EXPORT_AND_INACTIVE_PLAN_BINDING","Rejected binding")
 need(binding["source_commit"]=="234593c4c7680d431285ab55ec7b127e7001437c","Wrong accepted source")
 need(binding["pins"]["export"]["sha256"]==PINS["fifth-export.txt"],"Export differs")
 need(binding["pins"]["planInput"]["sha256"]==PINS["plan-input.json"],"Masks differ")
 need(binding["fresh_official_replays"]==16 and binding["standard_axiom_endpoint_audits"]==31,
      "Wrong accepted gate")
 need(binding["exact_array_identity"]==[True]*4 and not binding["activated"],"Unbound export")
 need(plan["baseline"]["retainEveryOriginalClauseBody"] and plan["baseline"]["fourthClauses"]==1240,
      "Existing Fourth bodies must remain")
 need(plan["newUnaryClauses"]==240 and plan["newPairClauses"]==120 and plan["incrementalClauses"]==360,
      "Plan count changed")
 need(not plan["activated"] and not plan["payloadEmitted"],"Plan unexpectedly active")
 exports=[json.loads(x) for x in raw["fifth-export.txt"].decode().splitlines()]
 need(len(exports)==4 and exports[2]==saved["fifthPairs"],"Pair table differs")
 model=json.loads(raw["cdcl-model.json"]);mapping=json.loads(raw["sat-mapping.json"])
 need(len(model["X"])==240 and all(len(row)==23 for row in model["X"]),"Actual width/rows changed")
 need(len(model["dom"])==len(mapping["bits"]),"Mapping size changed")
 actual_ids=[v for row in model["X"] for v in row[18:22]]
 need(len(set(actual_ids))==960,"Repeated actual coefficient variable")
 need(all(0<=v<len(model["dom"]) for v in actual_ids),"Invalid original variable")
 blocker=one_function(raw["cdcl_encoding.py"],"blocker_clause")
 norm=one_function(raw["emit_fourth_pair_supplement.py"],"norm")
 enc=SimpleNamespace(model=SimpleNamespace(dom=model["dom"]),bits=mapping["bits"])
 clauses=[];bindings=[];unary_by_var={};pair_by_row={};counts_by_column=[0,0,0,0]
 seen=set();containment_checks=0
 for p,codes in enumerate(exports[0]):
  for code in codes:
   digits=[(code//(19**j))%19 for j in range(4)]
   need(code<19**4 and all(saved["fifthMasks"][p][j]>>v&1 for j,v in enumerate(digits)),
        "Saved mask excludes accepted code")
   need(all(v not in plan["phases"][p]["newUnary"][j] for j,v in enumerate(digits)),
        "New coefficient restriction excludes accepted code")
   need(code//361 not in plan["phases"][p]["newPairs"],"New pair restriction excludes accepted code")
   containment_checks+=1
 need(containment_checks==2067,"Wrong accepted full-code count")
 def append(prefix,record):
  clause=norm(blocker(enc,prefix))
  need(clause is not None and clause,"Unexpected domain/constant collapse")
  key=tuple(clause);need(key not in seen,"Duplicate new clause");seen.add(key)
  need(clause not in old_clauses,"New clause duplicates retained Fourth body")
  clauses.append(clause);bindings.append(record|{"prefix":prefix,"clause":clause})
  return clause
 for t,ids in enumerate(model["X"]):
  phase=plan["phases"][t%12];need(phase["phase"]==t%12,"Wrong clock")
  for j,values in enumerate(phase["newUnary"]):
   variable=ids[18+j]
   if values:unary_by_var[variable]={"row":t,"column":18+j,"values":values,"clauses":[]}
   for value in values:
    need(model["dom"][variable]>>value&1,"New value is absent from original domain")
    need(saved["fourthMasks"][t%12][j]>>value&1 and not saved["fifthMasks"][t%12][j]>>value&1,
         "Value is not the Fourth-to-Fifth difference")
    clause=append([(variable,value)],{"kind":"coefficient","row":t,"phase":t%12,
      "column":18+j,"variable":variable,"value":value,"bits":mapping["bits"][variable]})
    unary_by_var[variable]["clauses"].append(clause);counts_by_column[j]+=1
  if phase["newPairs"]:
   pair_by_row[t]={"variables":[ids[20],ids[21]],"codes":phase["newPairs"],"clauses":[]}
  for code in phase["newPairs"]:
   z,x=code%19,code//19
   need(code in saved["fourthPairs"][t%12] and code not in exports[2][t%12],"Wrong pair difference")
   need(saved["fifthMasks"][t%12][2]>>z&1 and saved["fifthMasks"][t%12][3]>>x&1,
        "Residual pair already omitted by a saved mask")
   clause=append([(ids[20],z),(ids[21],x)],{"kind":"pair","row":t,"phase":t%12,
      "columns":[20,21],"variables":[ids[20],ids[21]],"code":code,"values":[z,x],
      "bits":[mapping["bits"][ids[20]],mapping["bits"][ids[21]]]})
   pair_by_row[t]["clauses"].append(clause)
  for code in phase["newPairsImpliedByUnary"]:
   z,x=code%19,code//19
   need(z in phase["newUnary"][2] or x in phase["newUnary"][3],
        "Omitted new pair needs an absent unary clause")
 need(counts_by_column==[60,100,80,0] and len(clauses)==360,"Wrong literal append count")
 need(sum(len(v["clauses"]) for v in pair_by_row.values())==120,"Wrong pair count")
 controls={"unary_variables":0,"unary_boolean_assignments":0,"unary_admissible":0,
   "unary_forbidden":0,"pair_rows":0,"pair_boolean_assignments":0,"pair_admissible":0,
   "pair_forbidden":0,"mismatches":0}
 for variable,record in unary_by_var.items():
  bits=mapping["bits"][variable];free=sorted({abs(v) for v in bits if abs(v)!=1})
  need(len(free)<=5,"Unexpected unary bit width");controls["unary_variables"]+=1
  for values in itertools.product((False,True),repeat=len(free)):
   assignment=dict(zip(free,values));controls["unary_boolean_assignments"]+=1
   value=decode(bits,assignment)
   if not model["dom"][variable]>>value&1:continue
   controls["unary_admissible"]+=1
   expected=value not in record["values"]
   actual=all(any(truth(lit,assignment) for lit in c) for c in record["clauses"])
   need(expected==actual,"Unary literal binding mismatch")
   if not expected:controls["unary_forbidden"]+=1
 for t,record in pair_by_row.items():
  vz,vx=record["variables"];bz,bx=mapping["bits"][vz],mapping["bits"][vx]
  free=sorted({abs(v) for v in bz+bx if abs(v)!=1})
  need(len(free)<=10,"Unexpected pair bit width");controls["pair_rows"]+=1
  for values in itertools.product((False,True),repeat=len(free)):
   assignment=dict(zip(free,values));controls["pair_boolean_assignments"]+=1
   z,x=decode(bz,assignment),decode(bx,assignment)
   if not (model["dom"][vz]>>z&1 and model["dom"][vx]>>x&1):continue
   controls["pair_admissible"]+=1
   expected=(19*x+z) not in record["codes"]
   actual=all(any(truth(lit,assignment) for lit in c) for c in record["clauses"])
   need(expected==actual,"Pair literal binding mismatch")
   if not expected:controls["pair_forbidden"]+=1
 need(controls["unary_forbidden"]==240 and controls["pair_forbidden"]==120,"Changed represented count")
 new_body="".join(" ".join(map(str,c))+" 0\n" for c in clauses).encode()
 data=b"c INACTIVE Fifth-only append; retain every accepted Fourth1240 clause\n"
 data+=b"p cnf 306606 360\n"+new_body
 parsed_body,parsed=body_and_clauses(data,360)
 need(parsed_body==new_body and parsed==clauses,"Output round-trip differs")
 combined_body=old_body+new_body
 need(combined_body[:len(old_body)]==old_body,"Retained Fourth bodies changed")
 need(sha(fourth_path.read_bytes())==FOURTH_SHA,"Input changed during preparation")
 output=P/"fifth-increment-extra.cnf";receipt_path=P/"fifth-increment-supplement.json"
 need(not output.exists() and not receipt_path.exists(),"Refuse to overwrite an existing result")
 receipt={
  "classification":"ACCEPTED_EXPORT_BOUND_INACTIVE_FIFTH360_APPEND",
  "activated":False,"source_sha256":sha(Path(__file__).read_bytes()),"input_pins":PINS,
  "original_archive":{"commit":"78cd3c9cd9c5133d743ef1934547c9212242af65",
   "path":"research/checkpoints/4363-w20-t240/receipts/cdcl-input52425.zip",
   "sha256":"f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777"},
  "formal_basis":{"source_commit":binding["source_commit"],"receipt_commit":binding["receipt_commit"],
   "binding_commit":"ebdd5026bc619f81e1e6b7768d240e355ebb4ccb",
   "accepted_run":binding["accepted_run"],"accepted_job":binding["accepted_job"],
   "theorems":binding["formal_endpoints"],"premises":"capsB 23 rows=true; actual t<240; 5<=23",
   "fresh_official_replays":16,"standard_axiom_endpoint_audits":31},
  "actual_rows":240,"physical_width":23,"clock":12,"rows_identified":False,
  "coordinate_order":["w=X[t][18]","y=X[t][19]","z=X[t][20]","x=X[t][21]"],
  "full_code":"w+19*y+361*z+6859*x","pair_code":"z+19*x",
  "existing_fourth_sha256":FOURTH_SHA,"existing_fourth_clauses":1240,
  "existing_fourth_body_sha256":sha(old_body),"existing_fourth_body_bytes":len(old_body),
  "retains_every_old_clause_body":True,"new_coefficient_clauses":240,
  "new_coefficient_counts_by_column":counts_by_column,"new_pair_clauses":120,
  "clauses":360,"combined_clauses":1600,"new_variables":0,"existing_max_variable":306606,
  "max_used_literal_id":max(abs(v) for c in clauses for v in c),
  "supplement_sha256":sha(data),"supplement_bytes":len(data),
  "new_body_sha256":sha(new_body),"new_body_bytes":len(new_body),
  "combined_body_sha256":sha(combined_body),"combined_body_bytes":len(combined_body),
  "full_code_containment_checks":containment_checks,"controls":controls,"bindings":bindings,
  "calls":{"graph_generation":0,"support_recomputation":0,"global_propagation":0,"solver":0,
    "lean_compiler":0,"kernel_replay":0},
  "query_or_cursor_modified":False,"elapsed_seconds":time.monotonic()-started,
  "limitations":["Only this360-clause append is emitted; the accepted Fourth1240 file is read-only.",
    "Original variable IDs, original domain guards and actual independent rows are preserved.",
    "Existing blocker_clause and norm function bodies are extracted unchanged from pinned sources.",
    "Literal controls are software verification; the necessary mathematical restrictions come from the accepted Lean theorems/export.",
    "The frozen generation3 epoch is unchanged; activation belongs to a later safely paused constructor epoch.",
    "No performance, cap witness, checked refutation or P196 result is claimed."]
 }
 output.write_bytes(data);receipt_path.write_text(json.dumps(receipt,separators=(",",":"))+"\n")
 print(json.dumps({k:receipt[k] for k in ["classification","clauses","combined_clauses",
  "new_variables","new_coefficient_counts_by_column","max_used_literal_id","supplement_sha256",
  "supplement_bytes","new_body_bytes","controls","elapsed_seconds"]}|
  {"receipt_sha256":sha(receipt_path.read_bytes()),"receipt_bytes":receipt_path.stat().st_size}))
if __name__=="__main__":main()
