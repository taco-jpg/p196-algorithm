from pathlib import Path
import json,re,hashlib
BASE=Path("/workspace/library-files/p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc")
def pin(p):
 b=p.read_bytes();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def definition(source,name):
 a=source.index("def "+name);return source[a:source.index("\n\n",a)].strip()
def save(rel,obj):(BASE/rel).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+"\n")
core=(BASE/"source/BSixFourteenFifteenBoundary.lean").read_text()
thin=(BASE/"source/BThirteenNineElevenBoundary.lean").read_text()
old0=(BASE/"reference/61415/source.lean").read_text()
old1=(BASE/"reference/13911/source.lean").read_text()
pairs=[]
for oldsrc,newsrc,oldname,newname,marker in [
 (old0,core,"SixFourteenFifteenEarlierAt","SixFourteenFifteenBoundaryAt","\n    ) ∧ 8≤R"),
 (old1,thin,"ThirteenNineElevenEarlierAt","ThirteenNineElevenBoundaryAt","\n    ) ∧ BSixFourteenFifteenBoundary")]:
 old=definition(oldsrc,oldname);new=definition(newsrc,newname)
 oldbody=old[old.index("    Canonical",old.index("∃")):]
 newbody=new.split("    (\n",1)[1].rsplit(marker,1)[0]
 assert oldbody==newbody
 pairs.append({"old_name":oldname,"new_name":newname,"original_definition":old,"selected_definition":new,
  "original_selected_witness_body":oldbody,"new_wrapped_witness_body":newbody,"exact_body_inverse":True,
  "new_fields":"Only new own-width/clock consequences and the complete SAME-r dependent history are appended."})
save("definition_inverse.json",{"schema":"p196-same-row-body-inverse-v1","status":"SOURCE_ONLY_EXACT_TEXT_INVERSES","pairs":pairs})
foundation=(BASE/"reference/foundation/LychrelDigitSums.lean").read_text()
decls=[]
for name,namespace in [
 ("numeric196_width_bounds","DecimalWidthGrowth"),
 ("decimalLength_of_canonical","DecimalQuantitativeMass"),
 ("canonical_admissible","NormalizationBridge")]:
 m=re.search(r"^theorem "+re.escape(name)+r"\b",foundation,re.M);assert m,name
 end=foundation.index(":=",m.start())
 decls.append({"name":namespace+"."+name,"complete_header":foundation[m.start():end].strip(),
 "source":{"path":"reference/foundation/LychrelDigitSums.lean",**pin(BASE/"reference/foundation/LychrelDigitSums.lean")},
 "use":"Direct accepted API reference; no copied proof."})
for rel,name in [("reference/61414/source.lean","ThreeSevenSevenEarlierAt"),("reference/1518/source.lean","SevenFourteenSevenEarlierAt")]:
 decls.append({"name":name,"complete_definition":definition((BASE/rel).read_text(),name),
 "source":{"path":rel,**pin(BASE/rel)},"use":"Entire supplied canonical history inspected; no predecessor selection or accepted proof replay."})
save("api_provenance.json",{"status":"SOURCE_ONLY_CONSUMER_PROVENANCE","direct_public_dependencies":decls,
 "generic_helper_proof_copies":0,"new_private_proofs":["seven_middle_lt_ten"],
 "pending_parent_sources":[{"path":"reference/"+p+"/source.lean",**pin(BASE/"reference"/p/"source.lean")} for p in ["61415","13911"]],
 "physical_carry_use":"Width7/8 contradictions use the supplied current row and its retained actual ancestor, not an independently selected head witness."})
checks=json.loads((BASE/"author_checks.json").read_text())
peer_map=pin(BASE/"reference/61415/independent_peer_map.json")
peer_report=pin(BASE/"reference/61415/independent_peer_report.json")
assert peer_map["git_blob"]=="181792dfcdb1b93315f681276a5e7b5a7abead60"
assert peer_report["git_blob"]=="52edc1e00176e785de2c1b2b48cfbd22f5d883d1"
save("status.json",{"status":"SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_ROOT_NATIVE","public_theorems":7,"predicate_definitions":3,"axiom_endpoints":10,
 "new_source_modules":2,"accepted_provider_union":125,"pending_source_parents":2,
 "author_checks":{"passed":checks["passed"],"failed":checks["failed"]},
 "parent61415_peer":{"map":peer_map,"report":peer_report,"passed":412,"failed":0,"assessments":16,"qualification":"Existing complete source-only peer, not native acceptance."},
 "actions":{"native":0,"checker":0,"transition_queries":0,"accepted_provider_object_reads":0,"provider_rebuilds":0,"provider_replays":0,"restorations":0}})
rows=[]
for p in sorted(BASE.rglob("*")):
 if p.is_file() and p.name not in ["path_map.json","publication_receipt.json"]:
  rows.append({"path":str(p.relative_to(BASE)),**pin(p)})
print(json.dumps({"rows":rows,"payload_count":len(rows),"bytes":sum(x["bytes"] for x in rows)},ensure_ascii=False))
