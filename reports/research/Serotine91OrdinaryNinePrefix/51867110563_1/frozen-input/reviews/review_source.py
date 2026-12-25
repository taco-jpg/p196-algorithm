import ast, hashlib, json, pathlib, re

ROOT=pathlib.Path("/workspace/scratch/ab208c869d0b/research_cache/ordinary_nine_prefix")
OUT=ROOT/"support_review"
OUT.mkdir(exist_ok=True)
raw=(ROOT/"SOURCE_PACKET.json").read_bytes()
packet=json.loads(raw)
checks=[]
def pin_bytes(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def pin(s): return pin_bytes(s.encode())
def check(name,condition,**detail):
    checks.append({"name":name,"status":"PASS" if condition else "FAIL",**detail})
    if not condition: raise AssertionError(name)
check("complete immutable source packet",pin_bytes(raw)["git_blob"]=="496a48cf5f5e64339f76914eeb985f6117f30d66" and len(raw)==32955)
files=packet["files"]
for name,body in files.items():
    actual=pin(body);expected=packet["pins"][name]
    check("frozen file "+name,actual["bytes"]==expected["bytes"] and actual["sha256"]==expected["sha256"])
source=files["Q1127161716OrdinaryNinePrefix.lean.txt"]
audit=files["ImportedAudit.lean.txt"]
meta=json.loads(files["ENDPOINTS.json"])
parent=files["context/Q1127161716NineTailStep.accepted.lean.txt"]
check("source3812 exact",pin(source)["bytes"]==3812 and pin(source)["sha256"]=="593479641f6fd5163f43a3f91be2e8f1c4f9fe0d3f004fcd75d23afcb5e6ae59")
check("full1 audit1931 exact",pin(audit)["bytes"]==1931 and pin(audit)["sha256"]=="1b2200dfc43a0d82b468b5208444fcf5b9e439d9a90f7cbc4142b83e3bd0eb0b")
parent_packet=json.loads(pathlib.Path("/workspace/scratch/ab208c869d0b/research_cache/q_nine_r1_controller/QNINE_R1_CONTROLLER_PACKET.json").read_text())
parent_ledger_raw=parent_packet["files"]["original-intakes/q1127161716-nine-tail-step-baseline.json"]
parent_ledger=json.loads(parent_ledger_raw)
accepted=parent_ledger["accepted_import"]
check("cached genuine accepted parent carrier",accepted["carrier_commit"]=="2f825906707890c486b59c7330c6a29abd563a71")
check("accepted parent source API exact",accepted["expected_source_sha256"]==pin(parent)["sha256"]=="457d555a34859a1a329b0067ac3184f6d34ee19ebd944fbbc735acbcf58b67c4")
check("accepted sole point endpoint",accepted["expected_endpoints"]==["P196.Direct196Nongrowth.Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step"])
guard_raw=files["lean_source.py"]
check("protected guard exact",pin(guard_raw)["bytes"]==2359 and pin(guard_raw)["sha256"]=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764")
guard={};exec(compile(guard_raw,"unchanged_lean_source.py","exec"),guard)
for label,body in [("source",source),("audit",audit)]:
    clean=guard["strip"](body)
    check(label+" banned-token guard",not list(guard["banned_matches"](clean)))
    check(label+" custom-meta guard",not list(guard["meta_matches"](clean)))
check("sole exact accepted project import",guard["imports"](source)==["P196.Direct196Nongrowth.Q1127161716NineTailStep"])
check("audit imports exact new module",guard["imports"](audit)==[meta["module"]])
def definition(name,next_marker):
    tail=source.split("def "+name,1)[1]
    return tail.split(" : Prop :=\n",1)[1].split(next_marker,1)[0].strip()
ports=definition("OrdinaryNinePorts","\n\ndef ")
profile=definition("OrdinaryNineStepProfile","\n\nprivate theorem ")
compact=lambda s:re.sub(r"\s+","",s)
parent_decl=parent.split("theorem growth_two_nongrowths_nine_tail_step\n",1)[1].split(" := by\n",1)[0]
parent_goal=parent_decl.split(" :\n",1)[1]
parent_goal=re.sub(r"\bt\b","z",parent_goal)
parent_goal=re.sub(r"\br\b","w",parent_goal)
check("complete accepted point conclusion alpha-equivalent",compact(parent_goal)==compact(profile))
expected_ports="""let s := nextColumns q L
  let z := nextColumns s (L+1)
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0"""
check("all eight entry ports exact",ports==expected_ports)
check("ports definition has eight conjunction fields",ports.count("∧")==7)
check("profile retains cover and three conditional arms",profile.count("(q i=")==4 and profile.startswith("let s := nextColumns q L"))
check("accepted point call has exact argument order","q L i hq hi0 hi hg hs0 hz0 hprev hQL hQBprev hQB hSL hSB hZL hZB hsmall" in source)
check("one point reuse and no scalar reproof",source.count("Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step")==1 and "tail_scalar" not in source and "%10" not in source and "/10" not in source)
name="ordinary_nine_prefix_boundary"
decl=source.split("theorem "+name+"\n",1)[1].split(" := by\n",1)[0]
check("one public endpoint",len(re.findall(r"^theorem ",source,re.M))==1 and meta["endpoints"]==[meta["module"]+"."+name])
check("supplied finite SAME-q interval","∀ n, i+n<L → (∀ j, i≤j → j<i+n → q j=9)" in decl)
check("both final predicates retained","OrdinaryNinePorts q L (i+n) ∧ OrdinaryNineStepProfile q L (i+n)" in decl)
check("no replacement witness or age premise","∃" not in decl and "Canonical" not in decl and "orbit" not in decl)
check("base case uses supplied initial ports","hstart (hsmall i (by omega))" in source and "And.intro hstart hStep" in source)
check("successor uses actual prefix coefficient","have hHere : q (i+n)=9 := hnine (i+n)" in source)
check("nine arm projection exact","have hTail := hprior.2.2.2.2 hHere" in source)
check("all nine tail facts retained","hQBnext,hSBnext,hZBnext,_hSnine,_hZnine,_hWnine,\n        hQLnext,hSLnext,hZLnext" in source)
check("previous-upper cut is previous actual current-upper cut","simpa only [hPrevious] using hQB" in source)
check("next ports in exact order","⟨?_,hQLnext,?_,hQBnext,hSLnext,hSBnext,hZLnext,hZBnext⟩" in source)
check("all Nat predecessor indices explicit","have hPrevious : ((i+n)+1)-1=i+n := by omega" in source)
check("successor room passed to same point theorem","hRoomNext : (i+n)+1<L" in source and "step_from_ports q L ((i+n)+1) hq (by omega) hRoomNext" in source)
check("successor target index normalized","simpa only [Nat.add_succ] using And.intro hNext hStep" in source)
check("redundant standalone dsimp absent","\n      dsimp\n" not in source)
example="example\n"+decl
for token,value in [
 ("OrdinaryNinePorts q L (i+n)",re.sub(r"\bi\b","(i+n)",ports)),
 ("OrdinaryNineStepProfile q L (i+n)",re.sub(r"\bi\b","(i+n)",profile)),
 ("OrdinaryNinePorts q L i",ports)]:
    assert example.count(token)==1
    example=example.replace(token,"("+value+")")
example+=" := by\n  exact "+meta["module"]+"."+name+" q L i hq hi0 hg hs0 hz0 hsmall hstart\n"
check("complete independently expanded type",meta["type_examples"]==[example])
check("all custom predicates expanded in audit",not re.search(r"\b(?:OrdinaryNinePorts|OrdinaryNineStepProfile)\b",example))
render=meta["audit_header"]+"\n".join(meta["type_examples"])+"\n"+"".join("#print axioms "+x+"\n" for x in meta["endpoints"])
check("native full1 audit renderer exact",render==audit)
check("canonical full1 audit renderer exact",meta["audit_header"]+example.rstrip()+"\n\n#print axioms "+meta["endpoints"][0]+"\n"==audit)
check("batched enum unchanged",meta["audit_layout"]=="batched")
ast.parse(files["build_packet.py"])
check("pure text author generator Python syntax",True)
findings=[
 {"id":"M1","finding":"The private adapter supplies the accepted point theorem with the same q,L,i and all eight actual ports in the original order; the result is definitionally the entire accepted conclusion."},
 {"id":"M2","finding":"Only bound row names t/r are renamed z/w in the step profile. All output coefficients, low carries and reflected carries are preserved."},
 {"id":"M3","finding":"The finite induction fixes q,L,i and the two successor rows throughout. It does not select another history or introduce replacement carry bits."},
 {"id":"M4","finding":"At n=0 the nine-prefix condition is vacuous. The supplied start ports and final room suffice for the accepted point call."},
 {"id":"M5","finding":"In the successor case, final room i+(n+1)<L implies prior room i+n<L. Restricting the caller's exact interval gives the induction hypothesis."},
 {"id":"M6","finding":"The exact index i+n belongs to the successor prefix, so its actual coefficient is9. This selects the fourth conjunction of the retained point profile."},
 {"id":"M7","finding":"The profile's nine arm yields all six next low/reflected ports and s,z,w coefficients9. The next previous-Q coefficient is the same q(i+n)."},
 {"id":"M8","finding":"The new previous-upper Q cut is the prior current-upper Q cut. ((i+n)+1)-1=i+n is valid for every Nat n, with no subtraction underflow."},
 {"id":"M9","finding":"The next point satisfies1≤(i+n)+1 and lies belowL, hence also belowL+1 for the global third-row smallness hypothesis."},
 {"id":"M10","finding":"Nat.add_succ aligns the constructed index (i+n)+1 with the successor induction target. No extra index hypothesis is introduced."},
 {"id":"M11","finding":"The endpoint does not assume that the final coefficient is9; it returns the complete cover0/1/2/4/9 and the correlated2/4/9 conditional profiles at that boundary."},
 {"id":"M12","finding":"Both initial and final ports and the entire final step profile are expanded in the imported type. This remains a source-only conditional transport theorem until its own native stages pass."}
]
report={
 "schema":"serotine91-ordinary-nine-prefix-independent-source-review-v1",
 "status":"PASS_STATIC_SOURCE_API_FULL1_NATIVE_UNEXECUTED",
 "reviewer":"support_witness_lean","author":"root","packet":pin_bytes(raw),
 "source":pin(source),"audit":pin(audit),"metadata":pin(files["ENDPOINTS.json"]),
 "accepted_parent":{"carrier":accepted["carrier_commit"],"source":pin(parent),"cached_ledger":pin(parent_ledger_raw),"old_proof_or_object_reintake":False},
 "check_count":len(checks),"checks":checks,"mathematical_finding_count":len(findings),"mathematical_findings":findings,
 "expanded_full_type":example,
 "source_corrections":0,"source_changed":False,"audit_changed":False,
 "method":{"all_packet_pins_checked":True,"complete_source_and_parent_API_reviewed":True,"independent_type_reconstruction_executed":True,"source_and_audit_lexical_guards_executed":True,"author_generator_parsed_only":True},
 "native_executions":0,"old_native_executions":0,"ref_mutations":0,
 "coordination":"Explicit Root-assigned source review; no live private Serotine lease or new identity claimed."
}
report_raw=json.dumps(report,ensure_ascii=False,indent=2)+"\n"
(OUT/"support_source_review.json").write_text(report_raw)
print(json.dumps({"status":"PASS","checks":len(checks),"findings":len(findings),"review":pin(report_raw),"path":str(OUT/"support_source_review.json")}))
