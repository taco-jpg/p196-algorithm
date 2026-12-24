"""Bind an accepted Fourth Lean export to the existing inactive W23 supplement.
Read-only inputs; no Lean/compiler, graph generation, encoder, propagation or solve.
"""
from pathlib import Path
import argparse,hashlib,json

PINS={
 "fourth-projected-pairs.json":"b0987188685aa9b72c34513abb3a22c6d6a1c30b3be2df2005249bbe7eff5576",
 "fourth-pairs-supplement.json":"c0240026948e7ca82aca3211ed003f9d0f14fac29f435ebf528edfc0f1611cc2",
 "fourth-pairs-extra.cnf":"f462625452b1d819869e7f9d3648d101d151db04f71b73ce4a6ed0428b4525e0",
 "emit_fourth_pair_supplement.py":"7eb795c4e7c097b9ce69fb40404237abf1faead4e36b29164550aa0b74279cda",
 "reference_cdcl_encoding.py":"7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488"
}
INPUTS={
 "cdcl-model.json":"f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
 "sat-mapping.json":"68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b"
}
STAGES_SHA256="e72e91d7672a1320ca6b9649af2d58c8a24eca6b82ebd5e74650723561e2bd00"
THEOREM="W20ScalarT240.caps_fourth_projected_pairs"
MODULES=["P196.W20ScalarT240.FourthData"]+[
 "P196.W20ScalarT240.FourthCertificates.P"+str(p) for p in range(12)
]+["P196.W20ScalarT240.FourthFinite","P196.W20ScalarT240.FourthGraph"]
ALLOWED={"propext","Quot.sound","Classical.choice"}

def need(condition,message):
 if not condition:raise ValueError(message)

def digest(data):return hashlib.sha256(data).hexdigest()

def read_pinned(path,pin):
 data=Path(path).read_bytes()
 need(digest(data)==pin,"Source-byte mismatch: "+str(path))
 return data

def canonical(value):return json.dumps(value,separators=(",",":")).encode()

def nat_lists(value):
 if isinstance(value,list):return all(nat_lists(x) for x in value)
 return type(value) is int and value>=0

def bind(args):
 supplement=Path(args.supplement);inputs=Path(args.inputs)
 saved={name:read_pinned(supplement/name,pin) for name,pin in PINS.items()}
 original={name:read_pinned(inputs/name,pin) for name,pin in INPUTS.items()}
 table=json.loads(saved["fourth-projected-pairs.json"])
 prior=json.loads(saved["fourth-pairs-supplement.json"])
 model=json.loads(original["cdcl-model.json"]);mapping=json.loads(original["sat-mapping.json"])
 verification_bytes=read_pinned(args.verification,args.verification_sha256)
 verification=json.loads(verification_bytes)
 need(verification["source_commit"]==args.source_commit,"Wrong accepted source commit")
 need(verification["status"]=="passed" and verification["errors"]==[],"Verification did not pass")
 for phase in ("build","kernel_replay","axioms","rules"):
  need(verification["phases"][phase]["status"]=="passed","Unaccepted verification phase: "+phase)
  need(not verification["phases"][phase].get("errors",[]),"Verification phase contains errors")
 replay=verification["phases"]["kernel_replay"]
 need(replay.get("incomplete_count",0)==0,"Incomplete kernel replay")
 need(all(m in replay["accepted_module_keys"] for m in MODULES),"Missing accepted Fourth module key")
 audits={}
 for project in verification["endpoint_audits"].values():
  audits.update(project.get("observed_axioms",{}))
 need(THEOREM in audits,"Actual240 projected-pair endpoint was not audited")
 need(set(audits[THEOREM])<=ALLOWED,"Unaccepted endpoint axioms")
 export_bytes=read_pinned(args.export,args.export_sha256)
 rows=[json.loads(s) for s in export_bytes.decode().splitlines() if s.startswith("[")]
 need(len(rows)==3 and nat_lists(rows),"Expected exactly three natural-number list exports")
 stages,pairs,removed=rows
 need(digest(canonical(stages))==STAGES_SHA256,"Complete staged arrays changed")
 need(pairs==table["final_pairs"] and removed==table["removed_pairs"],"Pair arrays differ from frozen supplement")
 need(len(stages)==9 and all(len(s)==12 for s in stages),"Wrong stage/phase dimensions")
 need(len(pairs)==12 and len(removed)==12,"Wrong projected phase dimensions")
 need(sum(map(len,pairs))==130 and sum(map(len,removed))==12,"Wrong projected counts")
 need(prior["query_unchanged"] and prior["solver_calls"]==0 and prior["propagation_calls"]==0,
      "Original preparation contract changed")
 need(prior["new_variables"]==0 and prior["clauses"]==240,"Original supplement shape changed")
 need(prior["controls"]=={"assignments":138880,"domain_admissible":5560,
      "domain_excluded":133320,"forbidden":240},"Preserved controls changed")
 need(prior["supplement_sha256"]==PINS["fourth-pairs-extra.cnf"],"Receipt/CNF mismatch")
 need(prior["table_sha256"]==PINS["fourth-projected-pairs.json"],"Receipt/table mismatch")
 need(prior["source_sha256"]==PINS["emit_fourth_pair_supplement.py"],"Emitter binding changed")
 need(prior["skipped"]==[],"Unexpected skipped original blocker")
 need(len(model["X"])==240 and all(len(row)==23 for row in model["X"]),"Wrong actual row geometry")
 expected=[(t,t%12,code) for t in range(240) for code in removed[t%12]]
 need(len(expected)==240 and len(prior["bindings"])==240,"Wrong actual-row binding count")
 for record,(t,phase,code) in zip(prior["bindings"],expected):
  need((record["row"],record["phase"],record["code"])==(t,phase,code),"Reordered or missing phase binding")
  z,x=code%19,code//19
  zi,xi=model["X"][t][20],model["X"][t][21]
  need((record["z"],record["x"],record["z_id"],record["x_id"])==(z,x,zi,xi),"Wrong coefficient/variable binding")
  need(record["z_bits"]==mapping["bits"][zi] and record["x_bits"]==mapping["bits"][xi],
       "Original bit mapping changed")
  need(code not in pairs[phase],"Removed code also survives")
 lines=[s.split() for s in saved["fourth-pairs-extra.cnf"].decode().splitlines()
        if s.strip() and not s.startswith("c")]
 need(lines[0]==["p","cnf","306606","240"],"Wrong supplement DIMACS header")
 clauses=[]
 for line in lines[1:]:
  need(line[-1]=="0","Unterminated prepared clause")
  row=list(map(int,line[:-1]))
  need(row and all(2<=abs(v)<=306606 for v in row),"New/invalid prepared variable")
  clauses.append(row)
 need(clauses==[r["clause"] for r in prior["bindings"]],"Prepared clauses no longer match retained bindings")
 need(len(clauses)==240,"Wrong retained clause count")
 return {
  "status":"ACCEPTED_LEAN_EXPORT_BOUND_SUPPLEMENT_INACTIVE",
  "activated":False,"query_unchanged":True,"source_commit":args.source_commit,
  "verification_sha256":digest(verification_bytes),"export_sha256":digest(export_bytes),
  "accepted_module_keys":{m:replay["accepted_module_keys"][m] for m in MODULES},
  "source_modules_sha256":{m:verification["source_modules_sha256"][m] for m in MODULES},
  "theorem":THEOREM,"theorem_axioms":audits[THEOREM],
  "theorem_scope":"Original capsB width rows=true, width>=4, all actual t<240; instantiated at width23.",
  "complete_stage_arrays_sha256":STAGES_SHA256,
  "projected_pairs":pairs,"removed_pairs":removed,
  "projected_pair_count":130,"removed_phase_pair_count":12,"actual_row_blockers":240,
  "supplement_sha256":PINS["fourth-pairs-extra.cnf"],
  "supplement_bytes":len(saved["fourth-pairs-extra.cnf"]),
  "new_variables":0,"original_max_variable":306606,
  "frozen_supplement_commit":"9f98064fd76f28007ba885b45b898f08ae8c6f07",
  "preserved_control_receipt_sha256":PINS["fourth-pairs-supplement.json"],
  "preserved_controls":prior["controls"],"controls_reexecuted":False,
  "source_sha256":digest(Path(__file__).read_bytes()),"original_input_pins":INPUTS,
  "graph_generation_calls":0,"compiler_calls":0,"encoder_calls":0,
  "propagation_calls":0,"solver_calls":0,
  "scope":"Read-only export/receipt/source/mapping identity binding. No mathematical existence or refutation verdict.",
  "files_modified":"Only the explicitly requested new binding receipt; all inputs unchanged."
 }

def main():
 parser=argparse.ArgumentParser(description=__doc__)
 for name in ("supplement","inputs","verification","verification-sha256","export",
              "export-sha256","source-commit","output"):
  parser.add_argument("--"+name,required=True)
 args=parser.parse_args()
 result=bind(args);target=Path(args.output)
 data=json.dumps(result,indent=2)+"\n"
 if target.exists():need(target.read_text()==data,"Refusing to overwrite a different receipt")
 else:
  with target.open("x") as out:out.write(data)
 print(json.dumps({key:result[key] for key in
  ("status","source_commit","projected_pair_count","actual_row_blockers","new_variables","activated")}))
if __name__=="__main__":main()
