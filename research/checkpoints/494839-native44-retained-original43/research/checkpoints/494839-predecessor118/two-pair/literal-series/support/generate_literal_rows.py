#!/usr/bin/env python3
"""Generate literal proof obligations only; no predicate or transition evaluation."""
from pathlib import Path
import hashlib, json
ROOT=Path("/workspace/scratch/494839441414/semantic_recovery/phase53_residual_two_pairs")
SRC=ROOT/"src/P196/W20ScalarT240"
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def make(t,y,z,label,x):
 name=f"Terminal53ResidualRow{t}{label}{x}"
 endpoint=f"check_{t}_{y}_{z}_x{x}"
 path=SRC/(name+".lean")
 if (t,y,z,x)==(53,10,4,0):
  data=path.read_bytes()
  assert pin(data)["git_blob"]=="8f9f67322d2f212080736de15edb1c63e80b8b4c"
  return name,endpoint,data
 blocks=[]
 for w in range(19):
  n=f"literal_{t}_{y}_{z}_{x}_{w}"
  blocks.append(f"private theorem {n} : coverB {t} {y} {z} {x} {w}=true := by\n  decide +kernel\n\n#print axioms {n}")
 cases=" ∨ ".join(f"w.val={i}" for i in range(19))
 split=" | ".join(f"h{i}" for i in range(19))
 branches="\n".join(f"  · simpa only [h{i}] using literal_{t}_{y}_{z}_{x}_{i}" for i in range(19))
 blocks.append(f"theorem {endpoint} : ∀ w : Fin 19,\n    coverB {t} {y} {z} {x} w.val=true := by\n  intro w\n  have hw := w.isLt\n  have hc : {cases} := by omega\n  rcases hc with {split}\n{branches}")
 text=f"""import P196.W20ScalarT240.Terminal53ResidualFirstLeaf

/-! Incremental fixed-x reconstruction of one original residual certificate
from238990d8ac619d25cf8e1be7ff3a5a845d982a34. Exactly nineteen literal w
instances are proof obligations for({t},{y},{z},x={x}). Definitions are
imported unchanged from the original successful first-leaf object.
No transition census, phase identification, or feasibility converse. -/
namespace W20ScalarT240.Outer53ResidualCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

"""+("\n\n".join(blocks))+f"""

#print axioms {endpoint}
end W20ScalarT240.Outer53ResidualCover
"""
 return name,endpoint,text.encode()
rows=[]
for t in (53,133,213):
 for y,z,label in ((10,4,"TenFour"),(14,11,"FourteenEleven")):
  for x in range(19):
   name,endpoint,data=make(t,y,z,label,x)
   path=SRC/(name+".lean")
   if path.exists():
    assert path.read_bytes()==data,(name,"existing source differs")
   else:
    with path.open("xb") as f:f.write(data)
   rows.append({"module":"P196.W20ScalarT240."+name,"name":name,"phase":t,"y":y,"z":z,"x":x,"endpoint":endpoint,"source":pin(data),"source_path":str(path),"prior_success":(t,y,z,x)==(53,10,4,0),"literal_w_values":list(range(19))})
assert len(rows)==114
assert len({(r["phase"],r["y"],r["z"],r["x"]) for r in rows})==114
plan={"schema":"p196-phase53-literal-rows-source-plan-v1","status":"SOURCE_FROZEN_113_NOT_INVOKED_1_ORIGINAL_PASS","author_source":"238990d8ac619d25cf8e1be7ff3a5a845d982a34","author_comment":"https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8073202684","common_definition_module":"P196.W20ScalarT240.Terminal53ResidualFirstLeaf","common_definition_source":"ceb370118e8ee56250ed32c41cf44ae6dbcf65c0","common_original_object":"bb5daedbebccbe2ead274100e784e405634fc5a1","generator":pin(Path(__file__).read_bytes()),"predicate_evaluations_by_generator":0,"transition_census_runs":0,"old_successful_source_compiles":0,"rows":rows,"original_six_claims":[f"∀ x w : Fin 19, coverB {t} {y} {z} x.val w.val=true" for t in (53,133,213) for y,z in ((10,4),(14,11))]}
text=json.dumps(plan,indent=2)+"\n"
(ROOT/"LITERAL_ROWS_SOURCE_PLAN.json").write_text(text)
print(json.dumps({"plan":pin(text.encode()),"row_count":len(rows),"pending_count":sum(not r["prior_success"] for r in rows),"generated_source_bytes":sum(r["source"]["bytes"] for r in rows)}))
