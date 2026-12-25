import hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
DATA=Path("/tmp/p196_accepted364_recovery/library_increment")
raw=(ROOT/"review_inputs.json").read_bytes()
I=json.loads(raw)
def H(b):return hashlib.sha256(b).hexdigest()
core_raw=(DATA/"accepted364_core.json").read_bytes()
assert H(core_raw)==I["core_sha256"]
core={x["module"]:x for x in json.loads(core_raw)["pairs"]}
assert len(core)==364
rows=[]
for x in I["manifest"]["modules"]:
    b=(ROOT/x["source_path"]).read_bytes();s=b.decode()
    assert H(b)==x["source_sha256"] and len(b)==x["source_bytes"]
    imports=re.findall(r"^import (.+)$",s,re.M)
    assert imports==x["imports"]
    assert "set_option autoImplicit false" in s and "set_option Elab.async false" in s
    assert not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\s",s,re.M)
    public=re.findall(r"^theorem ([A-Za-z0-9_]+)",s,re.M)
    audits=re.findall(r"^#print axioms ([A-Za-z0-9_]+)",s,re.M)
    assert public==audits==[e.rsplit(".",1)[1] for e in x["endpoints"]]
    rows.append(dict(module=x["module"],source_sha256=H(b),source_bytes=len(b),endpoints=x["endpoints"],imports=imports))
for x in I["repair"]["repairs"]:
    old=I["old"][x["module"]]
    new=(ROOT/x["successor_path"]).read_text()
    a=x["exact_replacement"]["before"];b=x["exact_replacement"]["after"]
    assert H(old.encode())==x["original_sha256"] and old.count(a)==1
    assert old.replace(a,b)==new
    headers=lambda s:re.findall(r"^(?:(?:private )?theorem|def|abbrev) .*? :=(?: by)?",s,re.M|re.S)
    assert headers(old)==headers(new)
    assert re.findall(r"^(?:import|set_option) .*$",old,re.M)==re.findall(r"^(?:import|set_option) .*$",new,re.M)
dep_rows=[]
texts={}
for m in I["dependencies"]:
    p=DATA/"original_artifact"/"lean"/Path(*m.split(".")).with_suffix(".lean")
    b=p.read_bytes();assert H(b)==core[m]["source_sha256"]
    texts[m]=b.decode()
    dep_rows.append(dict(module=m,source_sha256=H(b),source_bytes=len(b),object_sha256=core[m]["object_sha256"],status="REUSED_ACCEPTED_SOURCE_API_NO_NEW_PROOF_ACTION"))
frames=re.findall(r"^\s*\{ lowIn :=.*?\},?$",texts["P196.N76WidthFourExclusion.WidthFourFrames"],re.M)
assert len(frames)==76
frame_checks={
14:{"lowIn":"0","highLeft0":"[7]","highLeft1":"[8]","highRight0":"[]","targetLeft":"[]","targetRight":"[5]"},
15:{"lowIn":"0","highLeft0":"[]","highLeft1":"[]","highRight0":"[5]","targetLeft":"[3]","targetRight":"[]","prefix0":"false","prefix1":"true"},
16:{"lowIn":"0","highLeft0":"[3]","highLeft1":"[4]","highRight0":"[]","targetLeft":"[]","targetRight":"[2]"},
17:{"lowIn":"1","highLeft0":"[]","highLeft1":"[]","highRight0":"[2]","targetLeft":"[]","targetRight":"[4]","prefix0":"true","prefix1":"false"}}
for t,fields in frame_checks.items():
    for k,v in fields.items():
        actual=re.search(r"\b"+k+r" := (\[[^\]]*\]|true|false|\d+)",frames[t]).group(1)
        assert actual==v,(t,k,actual,v)
d=texts["P196.UniformCapLeftTailDynamics.DomainData"]
arrays={}
for n in ["forward0","backward0"]:
    block=d.split("private def "+n+" : List (List Nat) := [",1)[1].split("\n]",1)[0]
    arrays[n]=json.loads("["+block+"\n]")
domains={str(t):[x for x in arrays["forward0"][t] if x in arrays["backward0"][t]] for t in [16,17,18]}
assert domains=={"16":[14],"17":[10],"18":[2]}
api=texts["P196.N152CarrySeparation.NeutralRunInverse"]
assert "theorem nonnine_cell_unique (x y l h j : Nat)" in api
assert "(hout : (x+h)/10 = (y+j)/10)" in api
assert "(hd : (x+l)%10+(x+h)%10 = (y+l)%10+(y+j)%10)" in api
assert "(hn : (x+l)%10+(x+h)%10 ≠ 9) : x=y ∧ h=j" in api
ret=texts["P196.UniformCapAccounting.LeftPhase"]
assert "∀ t, t<228 → leftCapStep t r (Q (t%228)) (Q ((t+1)%228))" in ret
out={"schema":"p196-phase14-eighteen-fresh-static-evidence/v1","status":"PASS_STATIC_SOURCE_BINDINGS_ONLY","input_sha256":H(raw),"script_sha256":H(Path(__file__).read_bytes()),"source_commit":I["commit"],"source_modules":rows,"accepted_api_sources":dep_rows,"source_only_dependencies":I["pending_dependencies"],"frame_fields":frame_checks,"existing_domain_literal_checks":domains,"preventive_delta_checks":"Two exact replacements only; all theorem/definition headers, imports, options unchanged.","accepted_source_count":364,"selected_modules":4,"registered_endpoints":8,"compile_calls":0,"official_replays":0,"solver_calls":0,"numeric_research_queries":0,"new_mathematical_acceptance":False}
(ROOT/"static_checks.json").write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":out["status"],"modules":4,"endpoints":8,"api_sources":len(dep_rows),"output_sha256":H((ROOT/"static_checks.json").read_bytes())}))
