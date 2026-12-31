"""Bind the complete independent699 review and literal full1/predicate audit."""
import json
def verify_source_peers(C,W,exact,need):
 selection=json.loads((W/"input/peer_selection.json").read_bytes())
 need(selection["source_packet_git"]=="d0a3cbc6573de825f0d2cf5dc3f527908f0eba1c" and selection["peer_map_git"]=="a783147d650d7a3ac2b2a5d4cda3628e39039a09","source/peer selection differs")
 sm=json.loads((W/"input/source_packet/path_map.json").read_bytes())
 pm=json.loads((W/"peers/699/path_map.json").read_bytes())
 report=json.loads((W/"peers/699/review.json").read_bytes())
 need(sm["module"]==pm["module"]==C["targets"][0]["module"],"reviewed module differs")
 need(pm["checks"]==dict(passed=158,failed=0) and pm["mathematical_assessments"]==31 and pm["findings"]==0,"completed independent peer differs")
 need(report["checks"]["passed"]==158 and report["checks"]["failed"]==0 and report["mathematical_assessment_count"]==31 and report["findings"]==[] and report["unresolved_findings"]==[],"whole peer report differs")
 need(pm["source_author"]=="/root/issue_frontier" and pm["reviewer"]=="/root/lean_environment/retained169_scope_check" and pm["independent_of_source_author"] is True and report["independent_of_source_author"] is True,"independent roles differ")
 t=C["targets"][0];src=(W/t["source_path"]).read_bytes();aud=(W/t["audit_path"]).read_bytes()
 exact(src,pm["source"]);exact(aud,pm["audit"])
 p=json.loads((W/"input/source_packet/public_types.json").read_bytes())
 need((p["full_theorem_count"],p["predicate_signature_count"],p["predicate_body_count"])==(1,1,1),"full public accounting differs")
 s=src.decode();a=aud.decode();compact=lambda x:" ".join(x.split())
 for name,header in p["theorems"].items():
  need(s.count(header+" := by")==1,"complete theorem header differs")
  expected=header.replace("theorem "+name,"example",1)+" :=\n  "+name+" t n d room can head"
  need(a.count(expected)==1,"complete typed theorem example differs")
 for name,decl in p["predicate_bodies"].items():
  need(s.count(decl)==1,"complete predicate declaration differs")
  body=decl.split(": Prop :=\n",1)[1].strip()
  need(compact("("+body+") := rfl") in compact(a),"complete expanded predicate body differs")
  need(a.count("#check ("+name+" : "+p["predicate_signatures"][name]+")")==1,"complete predicate signature differs")
 need(pm["native_actions"]==0 and sm["activity"]["native_actions"]==0,"source review credited native")
