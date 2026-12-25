from pathlib import Path
import hashlib,json,re,runpy
root=Path(__file__).resolve().parent
packet=json.loads((root/"author_source_packet.json").read_text())
files=packet["files"]; pins=packet["pins"]
for name,text in files.items():
    (root/name).write_bytes(text.encode())
source=files["ElevenSixFourteenIncomingFiveNineThirteen.lean.txt"]
audit=files["ImportedAudit.lean.txt"]
meta=json.loads(files["ENDPOINTS.json"]); c=json.loads(files["CONSTRUCTION.json"])
parent=packet["parent_files"]["ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt"]
prior=packet["prior_source"]
checks=[]
def check(name,ok,detail=None):
    row={"name":name,"pass":bool(ok)}
    if detail is not None: row["detail"]=detail
    checks.append(row)
    if not ok: raise AssertionError(name)
def pin(s):
    b=s.encode()
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def header(s,n):
    start=s.index("theorem "+n+"\n"); end=s.index(" := by\n",start)
    raw=s[start:end]; params,conclusion=raw[len("theorem "+n+"\n"):].split(" :\n",1)
    return raw,params,conclusion
def helper(s,n):
    start=re.search(r"private theorem "+re.escape(n)+r"(?=\s)",s).start()
    nxt=re.search(r"\n(?:private theorem |theorem |#print axioms )",s[start+1:])
    return s[start:] if nxt is None else s[start:start+1+nxt.start()]
for name,text in files.items():
    check("frozen artifact pin "+name,pin(text)==pins[name])
    check("materialized artifact "+name,(root/name).read_bytes()==text.encode())
check("sole import is full parent",re.findall(r"^import (.+)$",source,re.M)==["P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation"])
check("exact public endpoint",re.findall(r"^theorem (\w+)",source,re.M)==["actual196_five_nine_incoming_thirteen"])
check("seven private helpers only",re.findall(r"^private theorem (\w+)",source,re.M)==["next_agrees","back_equation","growth_identity","middle_twelve_cases","first_twelve_cases","physical_incoming_thirteen","canonical_incoming_thirteen"])
copy_pins={}
for n in ["next_agrees","back_equation","growth_identity"]:
    h=helper(source,n)
    check("copied parent helper "+n,h==helper(parent,n)==helper(prior,n))
    copy_pins[n]=pin(h)
old_header,old_params,old_conclusion=header(parent,"actual196_q_sixteen_five_nine_next")
new_header,new_params,new_conclusion=header(source,c["name"])
check("all original public parameters unchanged",new_params==old_params==c["parent_parameters"])
check("entire parent conclusion recorded unchanged",old_conclusion==c["parent_conclusion"])
check("entire parent first conjunct unchanged",new_conclusion=="    (\n"+old_conclusion+"\n    ) ∧ (\n"+c["added_conclusion"]+"\n    )")
check("complete parent retained in expanded audit",old_conclusion in audit)
check("public declaration reconstruction",new_header+" "==c["declaration"])
check("full source regeneration",c["header"]+c["helpers"]+c["declaration"]+":= by\n"+c["body"]+"\n#print axioms "+c["name"]+"\nend "+c["module"]+"\n"==source)
endpoint=c["module"]+"."+c["name"]
example=new_header.replace("theorem "+c["name"],"example",1)+" :=\n  "+endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n"
check("full explicit audit type and application",meta["type_examples"]==[example] and c["example"]==example)
check("audit endpoint and enum",meta["endpoints"]==[endpoint] and meta["audit_layout"]=="batched")
check("native audit envelope",meta["audit_header"]+"\n".join(meta["type_examples"])+"\n"+"\n".join("#print axioms "+x for x in meta["endpoints"])+"\n"==audit)
check("canonical audit envelope",meta["audit_header"]+"\n\n".join(x.rstrip("\n") for x in meta["type_examples"])+"\n\n"+"\n".join("#print axioms "+x for x in meta["endpoints"])+"\n"==audit)
check("exact source print",re.findall(r"^#print axioms (.+)$",source,re.M)==[c["name"]])
check("current bound is first added field","Q 5 = 16 → u 10 = 5 → Q 11 = 9 →\n    (u 13 ≤ 4 ∨ u 13 = 9) ∧" in c["added_conclusion"])
check("all six universal row parameters retained","∀ (f a e : Nat → Nat) (F A E : Nat)" in c["added_conclusion"])
check("universal times are original consecutive rows",all(x in c["added_conclusion"] for x in ["Canonical (orbit 196 (t-3)) f F","Canonical (orbit 196 (t-2)) a A","Canonical (orbit 196 (t-1)) e E"]))
check("actual profile repeats canonical helper exactly",c["actual_profile"] in helper(source,"canonical_incoming_thirteen") and c["actual_profile"] in c["added_conclusion"])
physical=helper(source,"physical_incoming_thirteen")
check("physical initial FL11 is actual parent one","(hfl11 : carry f 11 = 1)" in physical and "carry (columnSum f F) 11 = 1" in prior)
check("derived FL12 uses actual successor recurrence","change (f 11+carry f 11)/10 = 0\n    rw [hf11,hfl11]" in physical)
check("derived AL12 uses actual successor recurrence","change (a 11+carry a 11)/10 = 1\n    rw [ha11,hal11]" in physical)
check("middle scalar exact equations retained",all(x in helper(source,"middle_twelve_cases") for x in ["b = (x+c)/10","o+10*l = x+1","19 = o+14+b","b=0 ∨ b=1"]))
check("first scalar exact equations retained",all(x in helper(source,"first_twelve_cases") for x in ["b = (x+c)/10","o+10*l = x","y = o+4+b","b=0 ∨ b=1"]))
check("physical middle scalar receives actual carries","middle_twelve_cases (a 12) (output a 12) (carry a 13)\n    (carry a (A-12)) (carry a (A-13))" in physical)
check("physical first scalar receives actual carries","first_twelve_cases (f 12) (output f 12) (carry f 13)\n    (carry f (F-12)) (carry f (F-13)) (a 12)" in physical)
check("E13 upper bound uses exact next growth equation","nextColumns a A 13+10*carry a (A-12) =\n    output a 13+a 12+carry a (A-13)" in physical)
check("E13 lower bound uses actual reflected EB13","carry e (E-13) = (e 13+carry e (E-14))/10" in physical)
check("U13 output identity uses original E12 reflected cuts","rw [heu13,heb12,he12,heb13] at huBalance" in physical)
check("U13 cover uses EL13 zero and original column","output e 13+10*carry e 14 = e 13+carry e 13" in physical and "by_cases hzero : carry e 14 = 0" in physical)
canonical=helper(source,"canonical_incoming_thirteen")
check("canonical width/time API qualified","DecimalWidthGrowth.numeric196_width_bounds t" in canonical)
check("canonical growth parent call has unchanged SAME rows","t f a e d F A E L 6 hf ha he hd" in canonical)
check("canonical source bound internal only","(hd : Canonical (orbit 196 t) d L) (hL : 21 ≤ L)" in canonical and "(hL : 21 ≤ L)" not in new_params)
check("canonical three actual step equalities preserved",all(x in canonical for x in ["have hstepFA : step (orbit 196 (t-3)) = orbit 196 (t-2)","have hstepAE : step (orbit 196 (t-2)) = orbit 196 (t-1)","have hstepED : step (orbit 196 (t-1)) = orbit 196 t"]))
check("all four pointwise transitions use SAME rows",all(x in canonical for x in ["(hfa 12 (by omega))","(hae 12 (by omega))","(hae 13 (by omega))","(hed 13 (by omega))"]))
check("public complete parent application unchanged","t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal" in c["body"] and "refine ⟨hparent,?_⟩" in c["body"])
check("public aliases normalized",all(x in c["body"] for x in ["change Q 5 = 16 at h16","change u 10 = 5 at hU10","change Q 11 = 9 at hQ11"]))
check("F11/A11 extracted from complete same-row parent","(hBase.2 h16 hU10).2.2 f a e F A E hf ha he" in c["body"])
check("E12 and reflected cuts extracted from same-row parent","hTwelve.2.2 f a e F A E hf ha he" in c["body"])
check("universal conclusion uses arbitrary supplied rows","intro f' a' e' F' A' E' hf' ha' he'" in c["body"] and "(hForRows f' a' e' F' A' E' hf' ha' he').2" in c["body"])
check("actual-only current bound obtains positive canonical rows",c["body"].count(":= canonical_exists (orbit 196") ==3 and c["body"].count("(orbit_positive 196 (by decide)") ==3)
clean=re.sub(r"/-.*?-/","",source,flags=re.S)
check("no holes or unsafe native declarations",not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant|opaque|unsafe)\b",clean,re.M))
check("deterministic elaboration limits explicit",all(x in source for x in ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]))
repro=root/"isolated_reproducer"
repro.mkdir(exist_ok=False)
for name in ["CONSTRUCTION.json","build_source.py"]:(repro/name).write_bytes(files[name].encode())
runpy.run_path(str(repro/"build_source.py"),run_name="__main__")
for name in ["ElevenSixFourteenIncomingFiveNineThirteen.lean.txt","ImportedAudit.lean.txt","ENDPOINTS.json"]:
    check("portable generator reproduces "+name,(repro/name).read_bytes()==files[name].encode())
result={"schema":"p196-incoming-thirteen-author-static-checks-v1","status":"PASS_STATIC_AUTHOR_CHECKS_NOT_LEAN","check_count":len(checks),"checks":checks,"source":pin(source),"audit":pin(audit),"metadata":pin(files["ENDPOINTS.json"]),"parent_header":pin(old_header),"public_header":pin(new_header),"copied_helpers":copy_pins,"native_executions":0,"inverse_queries":0,"ordinary_orbit_queries":0,"finite_carry_enumerations":0}
(root/"AUTHOR_CHECKS.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":result["status"],"check_count":len(checks),"all_pass":all(x["pass"] for x in checks),"native_executions":0}))
