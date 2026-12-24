#!/usr/bin/env python3
"""Read-only binding of the original OuterThree four-endpoint artifact."""
import hashlib,json,pathlib,re,zipfile
P=pathlib.Path(__file__).resolve().parent
RUN=51678492092
COMMIT="625daa9386697ef168b0c2bce695fd11b7d29f03"
MOD="P196.Actual196NongrowthAdjacency.OuterThreeBound"
ROOT="home/runner/work/_temp/r17-three-outer-run/"
PACK="home/runner/work/p196-algorithm/p196-algorithm/research/checkpoints/serotine17-three-outer-gate-20261224/"
NAMES=["outer_three_predecessor","canonical_outer_three_second_le_twelve","actual196_outer_three_second_le_twelve","canonical_three_thirteen_excluded"]
SOURCE="7f11df501f1a00151e063e5d22194110ceec11c7207a3534f18c5f9902af3607"
AUDIT="494cd406cc2f10a1dad24f6d8ad0ae88dfe6420deb22ee8208e4115a0e881bc7"
OBJECT="ff6b1bb23bf11bf112d625decdef4a4b2f1e079bdeb338489471300c06d1ca6a"
ARCHIVE="609a6bd4be797b3017dddd7b429ec35bdf54d7c94a4adb3f8b4996a7b2630de6"
checks=[]
def check(label,condition):
    if not condition: raise AssertionError(label)
    checks.append(label)
def sha(data):return hashlib.sha256(data).hexdigest()
raw=(P/"original-artifact.zip").read_bytes()
check("original artifact size",len(raw)==7675648)
check("original artifact hash",sha(raw)==ARCHIVE)
z=zipfile.ZipFile(P/"original-artifact.zip")
check("original artifact 156 members",len(z.infolist())==156)
check("original archive CRC",z.testzip() is None)
check("original archive unique member paths",len(set(z.namelist()))==156)
check("original archive safe regular paths",all(not n.startswith("/") and ".." not in pathlib.PurePosixPath(n).parts and not i.is_dir() for n,i in zip(z.namelist(),z.infolist())))
def rb(s):return z.read(ROOT+s)
def js(s):return json.loads(rb(s))
provider=json.loads((P/"provider-metadata-r18.json").read_text())
run=provider["run"]; arts=provider["artifacts"]["artifacts"]
check("provider actual successful run and source",run["id"]==RUN and run["head_sha"]==COMMIT and run["status"]=="completed" and run["conclusion"]=="success" and run["run_attempt"]==1)
artifact=next(a for a in arts if a["id"]==17807860593)
check("provider exact original artifact identity",artifact["size_in_bytes"]==len(raw) and artifact["digest"]=="sha256:"+ARCHIVE and not artifact["expired"])
result=js("result.json"); mr=js("modules/00-OuterThreeBound/result.json"); control=js("control.json")
check("one accepted module four endpoint aggregate",result["status"]=="ONE_MODULE_FOUR_ENDPOINTS_PASS" and result["accepted_modules"]==[mr])
check("actual source run binding",result["source_commit"]==COMMIT and int(result["workflow_run"])==RUN and mr["source_commit"]==COMMIT and int(mr["workflow_run"])==RUN)
check("exact four theorem names",mr["endpoints"]==[MOD+"."+n for n in NAMES])
check("module strict full acceptance",mr["module"]==MOD and mr["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS")
check("exact three native stages",result["native_processes"]==mr["native_processes"]==3)
check("no old compilation/replay",result["dependency_compilations"]==result["dependency_replays"]==mr["dependency_compilations"]==mr["dependency_replays"]==0)
check("no fabricated trace",mr["fabricated_traces"]==0)
src=rb("work/"+MOD.replace(".","/")+".lean")
aud=rb("work/OuterThreeBoundAudit.lean")
ob=rb("work/"+MOD.replace(".","/")+".olean")
check("exact source hash and size",sha(src)==SOURCE and len(src)==6098)
check("exact complete audit hash and size",sha(aud)==AUDIT and len(aud)==2184)
check("exact object hash and size",sha(ob)==OBJECT and len(ob)==447752)
check("source equals frozen original candidate source",src==z.read(PACK+"sources/OuterThreeBound.lean.txt"))
check("audit equals frozen original candidate audit",aud==z.read(PACK+"audits/OuterThreeBound.lean.txt"))
check("original report source object audit pins",mr["source_sha256"]==SOURCE and mr["object_sha256"]==OBJECT and mr["object_bytes"]==len(ob) and mr["audit_source_sha256"]==AUDIT)
text=src.decode(); at=aud.decode()
headers=re.findall(r"(?m)^theorem (\w+)\s+([\s\S]*?) := by",text)
examples=re.findall(r"(?m)^example\s+([\s\S]*?) := by",at)
norm=lambda s: re.sub(r"\s+"," ",s).strip()
check("four public headers and four complete examples",len(headers)==len(examples)==4 and [a for a,b in headers]==NAMES)
for (name,header),example in zip(headers,examples):
    check(name+" intended complete proposition equals public header",norm(header)==norm(example))
check("all four audit calls explicit",all(re.search(r"exact "+re.escape(n)+r"\b",at) for n in NAMES))
check("exact four axiom print requests",re.findall(r"(?m)^#print axioms (\w+)\s*$",at)==NAMES)
check("no target axioms or proof placeholders",not re.search(r"\b(sorry|admit|native_decide|axiom)\b",text))
check("target-only no synthesized target trace",ROOT+"work/"+MOD.replace(".","/")+".trace" not in z.namelist())
before=js("before.json"); after=js("after.json")
reuse=js("modules/00-OuterThreeBound/evidence/dependency-reuse.json")
check("six original imports unchanged before after",len(before["dependencies"])==6 and before["dependencies"]==after["dependencies"]==reuse["dependencies"])
check("control six import pins match original receipt",set(control["dependencies"])==set(before["dependencies"]))
for mod,rec in before["dependencies"].items():
    base="work/"+mod.replace(".","/")
    for ext,key in [(".lean","source"),(".olean","object")]:
        b=rb(base+ext)
        check(mod+" original "+key+" byte/hash binding",sha(b)==rec[key+"_sha256"] and len(b)==rec[key+"_bytes"])
        check(mod+" control "+key+" pin",control["dependencies"][mod][key+"_sha256"]==sha(b))
    if "original_trace_sha256" in rec:
        check(mod+" original trace unchanged",sha(rb(base+".trace"))==rec["original_trace_sha256"])
    else:
        check(mod+" standalone original no synthesized trace",ROOT+base+".trace" not in z.namelist())
check("no imports rerun in actual before after",before["native_processes"]==0 and after["native_processes"]==3 and after["dependency_compilations"]==after["dependency_replays"]==after["fabricated_traces"]==0)
stages=[]
for stage in ["compile","replay","audit"]:
    rec=js("modules/00-OuterThreeBound/evidence/"+stage+".json")
    log=rb("modules/00-OuterThreeBound/evidence/"+stage+".log")
    check(stage+" matches original accepted report",rec==next(r for r in mr["records"] if r["stage"]==stage))
    check(stage+" original exit0",rec["status"]=="PASS" and rec["exit_code"]==0 and rec["seconds"]>0)
    check(stage+" source audit object bound",rec["source_sha256"]==SOURCE and rec["audit_source_sha256"]==AUDIT and rec["object_sha256"]==OBJECT and rec["object_bytes"]==len(ob))
    check(stage+" exact original stdout",rec["log_sha256"]==sha(log))
    check(stage+" exact dependency receipt",rec["dependency_reuse_sha256"]==sha(rb("modules/00-OuterThreeBound/evidence/dependency-reuse.json")))
    check(stage+" exact strict single-thread resource envelope",rec["LEAN_NUM_THREADS"]=="1" and rec["limits"]["memory_bytes"]==8589934592 and rec["limits"]["combined_budget_seconds"]==1200)
    if stage in ["compile","audit"]:
        check(stage+" strict compiler flags",all(f in rec["command"] for f in ["-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","-j1"]))
    if stage=="compile":
        check("compile only new target",rec["command"][-1].endswith("/"+MOD.replace(".","/")+".lean"))
    elif stage=="replay":
        check("official same object replay",rec["input_object_sha256"]==OBJECT and rec["command"][-2:]==["-v",MOD] and rec["command"][0].endswith("/checker/.lake/build/bin/lean4checker"))
        check("actual replay named exact module",log.decode().strip()=="replaying "+MOD)
    else:
        check("complete audit imports same compiled object",rec["input_object_sha256"]==OBJECT and rec["command"][-1].endswith("/OuterThreeBoundAudit.lean"))
    stages.append(rec)
axioms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",rb("modules/00-OuterThreeBound/evidence/audit.log").decode())
ax={n:[a.strip() for a in body.split(",")] for n,body in axioms}
check("all four actual raw axiom outputs",list(ax)==[MOD+"."+n for n in NAMES])
check("all actual raw axiom outputs allowed and report-identical",all(v==["propext","Classical.choice","Quot.sound"] for v in ax.values()) and ax==mr["axioms"])
check("only one controller module four endpoints",len(control["modules"])==1 and control["modules"][0]["endpoints"]==mr["endpoints"])
check("unchanged accepted runtime manifest",sha(z.read("workspace/scratch/ffba608bf883/native_runtime/export_evidence/runtime_manifest.json"))==control["runtime"]["manifest_sha256"])
check("unchanged accepted runtime export receipt",sha(z.read("workspace/scratch/ffba608bf883/native_runtime/export_evidence/export_receipt.json"))==control["runtime"]["export_receipt_sha256"])
hyd=js("runtime-hydration.json")
check("original runtime hydration checked5145 records",hyd["records_verified"]==5145 and hyd["native_processes_launched"]==hyd["p196_compilations"]==hyd["p196_replays"]==0)
out={"status":"READ_ONLY_ORIGINAL_FOUR_ACCEPTANCE_BINDING_PASS","reviewer":"Serotine researcher18 / GPT-6 Astra Pro","actual_read_only_assertions":len(checks),"native_invocations":0,"source_commit":COMMIT,"workflow_run":RUN,"job_id":159747874540,"artifact_id":17807860593,"artifact_sha256":ARCHIVE,"artifact_bytes":len(raw),"artifact_members":len(z.infolist()),"module":MOD,"source_sha256":SOURCE,"audit_sha256":AUDIT,"object_sha256":OBJECT,"object_bytes":len(ob),"target_trace":None,"target_replay_key":None,"endpoints":mr["endpoints"],"axioms":ax,"native_records":stages,"six_original_dependencies":before["dependencies"],"checks":checks,"scope":"Four exact endpoints only. Original six source/object products and three existing traces were directly rehashed in the genuine ZIP. The actual three stage receipts and all four raw axiom outputs were independently read. No old proof rerun; no canonical or whole-conjecture claim."}
(P/"independent-r18-outer-four-acceptance.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"assertions":len(checks),"receipt_sha256":sha((P/"independent-r18-outer-four-acceptance.json").read_bytes()),"native_invocations":0}))

