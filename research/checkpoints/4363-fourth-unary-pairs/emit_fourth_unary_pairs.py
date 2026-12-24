"""Prepare the inactive Fourth-only coefficient/pair supplement.
Saved masks only; no graph/support recomputation, global propagation or query.
"""
from pathlib import Path
from types import SimpleNamespace
import argparse,ast,hashlib,itertools,json,time
P=Path(__file__).resolve().parent
OLD_PINS={
 "cdcl-model.json":"f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
 "sat-mapping.json":"68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
 "reference_cdcl_encoding.py":"7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488",
 "emit_fourth_pair_supplement.py":"7eb795c4e7c097b9ce69fb40404237abf1faead4e36b29164550aa0b74279cda",
 "fourth-pairs-extra.cnf":"f462625452b1d819869e7f9d3648d101d151db04f71b73ce4a6ed0428b4525e0",
 "fourth-pairs-supplement.json":"c0240026948e7ca82aca3211ed003f9d0f14fac29f435ebf528edfc0f1611cc2"
}
ASSESSMENT_PINS={
 "tuple-cost-support.json":"adfb2cd0148511f39c417b91c125c9475dc66fade4f69c55ce4c31e4d1c41663",
 "frozen-inner-snapshots.json":"acbe4a83356c7c34b30a73d2e763e43ef1fa54a2ae222eb67ad699e3e27627f4",
 "fourth-graph.json":"bf7edf39a66ddeced8e8843ec632bedaa4601290e50fdd7d3c40da618593a00a"
}
ACCEPTED_PINS={
 "FOURTH_EXPORT_BINDING.json":"e780f95cf8fc59006c16ab94a4e06b9e09640155e4c72b8d6d71106160c820aa",
 "fourth-export.txt":"02086e79d83b60a40a76bd8c112c2d1f3793e22dfcf0d3aca9f714f170a4ff1d",
 "verification.json":"d6f3d5d4601de6e5d73430963e183190ad87936f1d00830ce44526242e45168c"
}
def sha(b):return hashlib.sha256(b).hexdigest()
def need(c,m):
 if not c:raise ValueError(m)
def pinned(root,pins):
 out={}
 for name,pin in pins.items():
  b=(root/name).read_bytes();need(sha(b)==pin,"Changed "+name);out[name]=b
 return out
def one_function(data,name):
 defs=[n for n in ast.parse(data.decode()).body if isinstance(n,ast.FunctionDef) and n.name==name]
 need(len(defs)==1,"Missing helper "+name)
 scope={};exec(compile(ast.Module(body=defs,type_ignores=[]),"pinned_"+name,"exec"),scope)
 return scope[name]
def lit_true(lit,assignment):
 v=True if abs(lit)==1 else assignment[abs(lit)]
 return v if lit>0 else not v
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument("--inputs",required=True);ap.add_argument("--assessment",required=True)
 ap.add_argument("--accepted",required=True)
 args=ap.parse_args();started=time.monotonic()
 old=pinned(Path(args.inputs),OLD_PINS);saved=pinned(Path(args.assessment),ASSESSMENT_PINS)
 accepted=pinned(Path(args.accepted),ACCEPTED_PINS)
 model=json.loads(old["cdcl-model.json"]);mapping=json.loads(old["sat-mapping.json"])
 prior=json.loads(saved["tuple-cost-support.json"])
 snapshots=json.loads(saved["frozen-inner-snapshots.json"])
 graph=json.loads(saved["fourth-graph.json"])
 binding=json.loads(accepted["FOURTH_EXPORT_BINDING.json"])
 verification=json.loads(accepted["verification.json"])
 need(binding["status"]=="ACCEPTED_LEAN_EXPORT_BOUND_SUPPLEMENT_INACTIVE" and
      binding["activated"] is False,"Wrong accepted pair binding")
 need(binding["verification_sha256"]==ACCEPTED_PINS["verification.json"] and
      binding["export_sha256"]==ACCEPTED_PINS["fourth-export.txt"],"Accepted pins differ")
 need(verification["status"]=="passed" and verification["errors"]==[],"Rejected verification")
 need(verification["source_commit"]==binding["source_commit"]==
      "ce08abdc8fb38df160bf546bd282d8dcaf24864a","Wrong accepted source")
 audits={}
 for project in verification["endpoint_audits"].values():
  audits.update(project.get("observed_axioms",{}))
 domain_theorem="W20ScalarT240.caps_fourth_domains"
 need(domain_theorem in audits and
      set(audits[domain_theorem])<={"propext","Quot.sound","Classical.choice"},
      "Actual full-domain endpoint was not accepted")
 exports=[json.loads(line) for line in accepted["fourth-export.txt"].decode().splitlines()
          if line.startswith("[")]
 need(len(exports)==3 and exports[0]==graph["stages"],"Saved stages differ from accepted export")
 need(exports[1]==binding["projected_pairs"] and exports[2]==binding["removed_pairs"],
      "Accepted projected arrays differ")
 need(sha(json.dumps(graph["stages"],separators=(",",":")).encode())==
      binding["complete_stage_arrays_sha256"],"Complete stage identity changed")
 pair_receipt=json.loads(old["fourth-pairs-supplement.json"])
 blocker=one_function(old["reference_cdcl_encoding.py"],"blocker_clause")
 norm=one_function(old["emit_fourth_pair_supplement.py"],"norm")
 enc=SimpleNamespace(model=SimpleNamespace(dom=model["dom"]),bits=mapping["bits"])
 root=[g for g in prior["local_support"] if "root" in g["snapshots"]]
 masks=[g["masks"] for g in snapshots["snapshots"] if g["name"]=="root"]
 need(len(root)==len(masks)==1,"Ambiguous root support")
 rows=root[0]["rows"];masks=masks[0]
 need(len(rows)==len(masks)==len(model["X"])==240,"Wrong actual row count")
 need(all(len(ids)==23 for ids in model["X"]),"Wrong physical width")
 allowed=[r["fourth_support"] for r in rows]
 need(root[0]["totals"]["fourth_removed_values"]==1000,"Wrong saved restriction")
 need(sum(map(len,graph["stages"][-1]))==561,"Changed final Fourth table")
 for t in range(240):
  need(rows[t]["row"]==t and len(allowed[t])==4,"Wrong support row")
  need(allowed[t]==allowed[t%12],"Clock support is not uniform")
  need(masks[t]==[model["dom"][v] for v in model["X"][t][18:22]],"Original root differs")
  need(allowed[t][0]==masks[t][0],"Fourth must not restrict column18")
  need(all(s>0 and s&~m==0 for s,m in zip(allowed[t],masks[t])),"Invalid saved support")
  need(rows[t]["fourth_triples"]==len(graph["stages"][-1][t%12]),"A final state is absent")
 # Verify containment of saved finite states; do not recompute support unions.
 containment_checks=0
 for p,codes in enumerate(graph["stages"][-1]):
  for code in codes:
   y,z,x=code%19,(code//19)%19,code//361
   need(x<19 and all(allowed[p][j+1]>>v&1 for j,v in enumerate((y,z,x))),
        "Saved exclusion removes a final Fourth state")
   containment_checks+=1
 pair_lines=old["fourth-pairs-extra.cnf"].splitlines(keepends=True)
 headers=[line.split() for line in pair_lines if line.startswith(b"p ")]
 need(headers==[[b"p",b"cnf",b"306606",b"240"]],"Original pair header")
 pair_body=b"".join(line for line in pair_lines if not line.startswith((b"c",b"p")) and line.strip())
 pair_clauses=[]
 for line in pair_body.splitlines():
  vals=list(map(int,line.split()));need(vals and vals[-1]==0,"Malformed pair clause")
  pair_clauses.append(vals[:-1])
 need(len(pair_clauses)==240 and pair_receipt["clauses"]==240,"Changed pair count")
 need(pair_clauses==[b["clause"] for b in pair_receipt["bindings"]],"Pair receipt mismatch")
 need(pair_receipt["controls"]["assignments"]==138880,"Changed prior controls")
 clauses=[];bindings=[];by_var={};by_column={19:0,20:0,21:0}
 for t,ids in enumerate(model["X"]):
  for col in (19,20,21):
   variable=ids[col];support=allowed[t][col-18]
   need(variable not in by_var,"Repeated actual coefficient variable")
   by_var[variable]=[]
   for v in range(19):
    if not (model["dom"][variable]>>v&1) or support>>v&1:continue
    clause=norm(blocker(enc,[(variable,v)]))
    need(clause is not None and len(clause)>0,"Unexpected unary alias/constant collapse")
    need(clause not in clauses,"Duplicate new coefficient clause")
    clauses.append(clause);by_var[variable].append(clause);by_column[col]+=1
    bindings.append({"row":t,"phase":t%12,"column":col,"variable":variable,
      "value":v,"bits":mapping["bits"][variable],"support_mask":support,"clause":clause})
 need(len(clauses)==1000,"New coefficient clause count")
 controls={"coefficient_variables":0,"boolean_assignments":0,"domain_admissible":0,
           "domain_excluded":0,"forbidden":0,"mismatches":0}
 control_rows=[]
 for t,ids in enumerate(model["X"]):
  for col in (19,20,21):
   variable=ids[col];bits=mapping["bits"][variable]
   free=sorted({abs(v) for v in bits if abs(v)!=1})
   need(len(free)<=5,"Unexpected raw coefficient width")
   local={"row":t,"column":col,"variable":variable,"assignments":0,"admissible":0,"forbidden":0}
   controls["coefficient_variables"]+=1
   for values in itertools.product((False,True),repeat=len(free)):
    assignment=dict(zip(free,values));local["assignments"]+=1;controls["boolean_assignments"]+=1
    decoded=sum((1<<j) for j,literal in enumerate(bits) if lit_true(literal,assignment))
    if not model["dom"][variable]>>decoded&1:
     controls["domain_excluded"]+=1;continue
    controls["domain_admissible"]+=1;local["admissible"]+=1
    expected=bool(allowed[t][col-18]>>decoded&1)
    actual=all(any(lit_true(lit,assignment) for lit in c) for c in by_var[variable])
    need(expected==actual,"New coefficient control mismatch")
    if not expected:controls["forbidden"]+=1;local["forbidden"]+=1
   control_rows.append(local)
 need(controls["forbidden"]==1000,"Unexpected represented exclusion count")
 new_body="".join(" ".join(map(str,c))+" 0\n" for c in clauses).encode()
 data=b"c INACTIVE Fourth-only; accepted Lean export; paused-epoch activation required\n"
 data+=b"p cnf 306606 1240\n"+pair_body+new_body
 all_clauses=pair_clauses+clauses
 need(max(abs(v) for c in all_clauses for v in c)<=306606,"New variable allocated")
 receipt={
  "classification":"ACCEPTED_EXPORT_BOUND_INACTIVE_FOURTH_ONLY_UNARY_PLUS_PAIRS",
  "activated":False,"source_sha256":sha(Path(__file__).read_bytes()),
  "assessment_checkpoint":"d9510a58a271853aadc9e30cda09de7e00df08a2",
  "pair_checkpoint":"9f98064fd76f28007ba885b45b898f08ae8c6f07",
  "accepted_main_commit":"ea9e7f0847c2bcb7d2a96fc129c85890b084a721",
  "original_archive_commit":"78cd3c9cd9c5133d743ef1934547c9212242af65",
  "original_inputs":OLD_PINS,"saved_inputs":ASSESSMENT_PINS,"accepted_inputs":ACCEPTED_PINS,
  "actual_rows":240,"physical_width":23,"coefficient_columns":[19,20,21],
  "coordinate_order":"saved masks [w,y,z,x]; Fourth code=361*x+19*z+y",
  "phase_support_masks":allowed[:12],
  "existing_pair_clauses":240,"new_coefficient_clauses":1000,"clauses":1240,
  "new_coefficient_counts_by_column":by_column,
  "new_variables":0,"existing_max_variable":306606,
  "max_used_literal_id":max(abs(v) for c in all_clauses for v in c),
  "pair_body_sha256":sha(pair_body),"pair_body_bytes":len(pair_body),
  "new_body_sha256":sha(new_body),"new_body_bytes":len(new_body),
  "supplement_sha256":sha(data),"supplement_bytes":len(data),
  "full_code_containment_checks":containment_checks,
  "controls":controls,"control_rows":control_rows,"new_bindings":bindings,
  "reused_pair_controls":{"receipt_sha256":OLD_PINS["fourth-pairs-supplement.json"],
                          "controls":pair_receipt["controls"]},
  "formal_basis":{"theorems":[domain_theorem,"W20ScalarT240.caps_fourth_projected_pairs"],
   "source_commit":binding["source_commit"],
   "mathematical_gate_status":"ACCEPTED","exact_export_binding_status":"PASSED",
   "verification_sha256":ACCEPTED_PINS["verification.json"],
   "original_fresh_replay_source":"cf919770128ead79475e4d0338d8d035ab9d7f07",
   "theorem_axioms":{domain_theorem:audits[domain_theorem],
                    binding["theorem"]:binding["theorem_axioms"]},
   "premises":"capsB 23 rows=true; actual row t<240; 4<=23"},
  "calls":{"graph_generation":0,"support_recomputation":0,"global_propagation":0,
           "solver":0,"lean_compiler":0},
  "query_or_cursor_modified":False,"elapsed_seconds":time.monotonic()-started,
  "limitations":[
   "The first240 clause bodies are byte-identical to the prior inactive pair supplement.",
   "Only new coefficient Boolean bindings are controlled here; prior pair controls are reused.",
   "Finite-state containment is checked against accepted exported tables, without regenerating relations or support unions.",
   "Actual240 rows stay independently indexed; clock periodicity does not identify their variables.",
   "Activation belongs to the constructor at a safe paused epoch, preserving all checked learned clauses.",
   "No solver-speed, nonredundancy, cap witness, exclusion or P196 verdict is claimed."]}
 out=P/"fourth-unary-pairs-extra.cnf";rec=P/"fourth-unary-pairs-supplement.json"
 need(not out.exists() and not rec.exists(),"Refuse to overwrite an existing preparation")
 out.write_bytes(data);rec.write_text(json.dumps(receipt,separators=(",",":"))+"\n")
 print(json.dumps({k:receipt[k] for k in ["classification","clauses","new_variables",
  "new_coefficient_counts_by_column","max_used_literal_id","supplement_sha256",
  "supplement_bytes","pair_body_bytes","new_body_bytes","controls","elapsed_seconds"]}|
  {"receipt_sha256":sha(rec.read_bytes()),"receipt_bytes":rec.stat().st_size}))
if __name__=="__main__":main()
