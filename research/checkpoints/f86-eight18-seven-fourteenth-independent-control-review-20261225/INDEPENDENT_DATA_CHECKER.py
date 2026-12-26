#!/usr/bin/env python3
"""Independent DATA-only review. No project program, proof, helper or provider is invoked."""
from pathlib import Path
import json, hashlib, re, sys, stat
PACKET=Path("/workspace/scratch/f86b97150128/rate_recovery/cap_tail_gate_f2/packet")
OUT=Path("/workspace/scratch/f86b97150128/rate_recovery/audit_tail47_review")
def read_json(p): return json.loads(p.read_text())
def sha(b): return hashlib.sha256(b).hexdigest()
def fp(b): return {"bytes":len(b),"sha256":sha(b),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def git_tree(entries):
    data=b""
    for r in sorted(entries,key=lambda x:(x["path"]+("/" if x["type"]=="tree" else "")).encode()):
        mode="40000" if r["type"]=="tree" else r["mode"]
        data+=(mode+" "+r["path"]).encode()+b"\0"+bytes.fromhex(r["sha"])
    return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
def tree_from_rows(rows):
    folders={}
    for r in rows:
        bits=r["path"].split("/"); node=folders
        for s in bits[:-1]: node=node.setdefault(s,{})
        if bits[-1] in node: raise ValueError("duplicate tree path")
        node[bits[-1]]=r
    def make(node):
        entries=[]
        for name,v in node.items():
            if "git_blob_sha1" in v:
                entries.append({"path":name,"type":"blob","mode":v["mode"],"sha":v["git_blob_sha1"]})
            else: entries.append({"path":name,"type":"tree","mode":"040000","sha":make(v)})
        return git_tree(entries)
    return make(folders)
checks=[]
def ck(name,ok,detail=None):
    r={"check":name,"passed":bool(ok)}
    if not ok and detail is not None: r["detail"]=detail
    checks.append(r)
actual=read_json(OUT/"ACTUAL_GIT_PACKET.json"); ancestry=read_json(OUT/"ACTUAL_GIT_ANCESTRY.json")
recipe=read_json(PACKET/"AUTHOR_DATA_INPUT_RECIPE.json")
files={}; full_rows=[]
actual_blobs={r["path"]:r for r in actual["tree"] if r["type"]=="blob"}
for name in recipe["input"]["files"]["paths"]:
    p=PACKET/name; info=p.lstat(); data=p.read_bytes(); row=actual_blobs[name]; identity=fp(data)
    ck("complete-current-body:"+name,stat.S_ISREG(info.st_mode) and not p.is_symlink() and row["mode"]=="100644" and row["size"]==identity["bytes"] and row["sha"]==identity["git_blob_sha1"])
    files[name]=data.decode("utf8");full_rows.append({"path":name,"mode":"100644",**identity})
def J(name): return json.loads(files[name])
def F(name): return fp(files[name].encode())
pins=J("gate_pins.json"); old=J("original46/gate_pins.json"); req=J("CONTROL_REVIEW_REQUIREMENTS.json")
rows=[{"path":name,"mode":r["mode"],"bytes":r["size"],"git_blob_sha1":r["sha"],"sha256":F(name)["sha256"] if name=="gate_pins.json" else pins["files"].get(name)} for name,r in actual_blobs.items()]
by={r["path"]:r for r in rows}
ck("2288 actual regular blobs",len(rows)==2288 and actual["truncated"] is False and all(r["mode"]=="100644" for r in rows))
ck("2726 actual entries",len(actual["tree"])==2726)
ck("actual whole packet tree",tree_from_rows(rows)==actual["sha"]=="6edf085959942bd8510550dc4b4d77a90ae1e6dc")
ck("240 complete current text bodies",len(files)==len(full_rows)==240)
ck("2287 exact pin names",len(pins["files"])==2287 and set(pins["files"])==set(by)-{"gate_pins.json"})
for r in rows:
    ck("actual-row-source-map:"+r["path"],len(r["sha256"] or "")==64 and re.fullmatch("[0-9a-f]{64}",r["sha256"]) is not None)
    if r["path"] in files: ck("actual-row-complete-body:"+r["path"],F(r["path"])=={k:r[k] for k in ("bytes","sha256","git_blob_sha1")})
for manifest in ("SOURCE_MANIFEST.json","BODY_BINDINGS.json"):
    m=J(manifest); exclusion={"gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"}
    ck(manifest+":explicit-self-exclusions",set(m["excluded_files"])==exclusion)
    ck(manifest+":actual-map",m["files"]==sorted([r for r in rows if r["path"] not in exclusion],key=lambda r:r["path"]))
immutable={k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"}
ck("exact2286 immutable approvals",len(immutable)==2286)
ck("only permitted operative review descriptor",set(pins["control_review"])=={"file","sha256"} and pins["control_review"]["file"]=="INDEPENDENT_CONTROL_REVIEW.json")
ck("honest pending review and disabled",pins["enabled"] is False and J("INDEPENDENT_CONTROL_REVIEW.json")["status"]=="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW" and pins["control_review"]["sha256"]==F("INDEPENDENT_CONTROL_REVIEW.json")["sha256"])
claim=J("ACTUAL_NATIVE_CLAIM.json")["task"]
expected={"taskId":"p196-r64-eight18-seven-fourteenth-native-47-5-5","agentNumber":64,"owner":"bowen","fence":2,"expiresAt":1798305963258,"status":"active","resultEventId":None,"updatedAt":1798305063258}
ck("actual historicalf2 exact",claim==expected and pins["native_task_fence"]==2)
ck("later live check mandatory","root_fresh_live_task_fence_and_unused_route_check" in pins["activation_blockers"])
scope={"accepted_inputs":47,"new_modules":5,"new_endpoints":5,"native_stages":15}
limits={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
ck("exact47-5-5-15",pins["new_scope"]==req["scope"]==scope)
ck("same per-process limits",pins["limits"]==old["limits"]==req["limits"]==limits)
ck("17-code closure",len(req["approved_code_files"])==17 and len(set(req["approved_code_files"]))==17 and req["approved_code_sha256"]=={n:pins["files"][n] for n in req["approved_code_files"]})
for n in req["approved_code_files"]: ck("exact code pin:"+n,by[n]["sha256"]==req["approved_code_sha256"][n])
baseline=J("BASELINE46_PRESERVATION.json")
oldrows=[{k:r[k] for k in ("path","mode","bytes","sha256","git_blob_sha1")} for r in baseline["files"]]
ck("2066 actual baseline subtree",len(oldrows)==2066 and tree_from_rows(oldrows)=="3e686f8413b9955b0a7f67470e96a72e4af831c5" and actual_blobs.get("original46/run_gate.py",{}).get("sha")=="0e5b124dc4863338818f7d5c8369d2789fc385fd")
ck("baseline actual tree node",any(r["path"]=="original46" and r["sha"]=="3e686f8413b9955b0a7f67470e96a72e4af831c5" and r["type"]=="tree" for r in actual["tree"]))
for r in oldrows:
    c=by["original46/"+r["path"]]
    ck("preserved-original46:"+r["path"],all(c[k]==r[k] for k in ("mode","bytes","sha256","git_blob_sha1")) and (r["path"]=="gate_pins.json" or old["files"][r["path"]]==r["sha256"]))
br=J("original46/INDEPENDENT_CONTROL_REVIEW.json")
ck("genuine previous root-authored control review",F("original46/INDEPENDENT_CONTROL_REVIEW.json")["sha256"]=="29ef6dc5b28afd67aaaca0a82f7bd763a04f6662d4768fe34e742be4f30026dc" and br["approved_scope"]=={"accepted_inputs":46,"new_modules":1,"new_endpoints":1,"native_stages":3} and br["status"]=="PASS_EIGHT18_ZEROTAIL46_SOURCE_CONTROL_REVIEW_INACTIVE")
ck("previous full immutable authority",br["approved_immutable_input_sha256"]=={k:v for k,v in old["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"})
for name in ("run_gate.py","WORKFLOW.yml"):
    delta=J("CONTROLLER_DELTA.json" if name=="run_gate.py" else "WORKFLOW_DELTA.json")
    value=files["original46/"+name]
    for i,g in enumerate(delta["groups"]):
        ck("forward-literal:"+name+":"+str(i),value.count(g["before"])==g["occurrences"])
        value=value.replace(g["before"],g["after"])
    ck("complete-forward:"+name,value==files[name])
    for i,g in reversed(list(enumerate(delta["groups"]))):
        ck("inverse-literal:"+name+":"+str(i),value.count(g["after"])==g["occurrences"])
        value=value.replace(g["after"],g["before"])
    ck("complete-inverse:"+name,value==files["original46/"+name])
ck("17/13 exact literal groups",len(J("CONTROLLER_DELTA.json")["groups"])==17 and len(J("WORKFLOW_DELTA.json")["groups"])==13)
config0={k:v for k,v in old.items() if k!="files"};config1={k:v for k,v in pins.items() if k!="files"};value=dict(config0)
for g in J("CONFIG_DELTA.json")["groups"]:
    ck("config-old:"+g["key"],(g["key"] in value)==g["before_present"] and (not g["before_present"] or value[g["key"]]==g["before"]))
    if g["after_present"]: value[g["key"]]=g["after"]
    else: value.pop(g["key"])
ck("full config forward and19groups",value==config1 and len(J("CONFIG_DELTA.json")["groups"])==19)
for g in reversed(J("CONFIG_DELTA.json")["groups"]):
    ck("config-new:"+g["key"],(g["key"] in value)==g["after_present"] and (not g["after_present"] or value[g["key"]]==g["after"]))
    if g["before_present"]: value[g["key"]]=g["before"]
    else: value.pop(g["key"])
ck("full config inverse",value==config0)
fence=J("FENCE_RECOVERY_DELTA.json");g=fence["controller"]["groups"][0];f1=files["history/provisional_f1/run_gate.py"]
ck("only one literal fence change",len(fence["controller"]["groups"])==1 and f1.count(g["before"])==1 and f1.replace(g["before"],g["after"])==files["run_gate.py"] and files["run_gate.py"].replace(g["after"],g["before"])==f1)

ctrl=files["run_gate.py"];workflow=files["WORKFLOW.yml"];nativebind=J("NATIVE_BODY_BINDING.json")
def native(text): return text[text.index(nativebind["begin_marker"]):text.index(nativebind["end_marker"])]
unit=native(ctrl)
ck("unchanged exact3921 stage unit",unit==native(files["original46/run_gate.py"]) and len(unit.encode())==3921 and sha(unit.encode())=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4")
for n in ("runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"):
    ck("unchanged exact helper runtime:"+n,files[n]==files["original46/"+n] and F(n)["sha256"]==old["files"][n])
ck("exact old runtime5151 declared5145",pins["runtime"]==old["runtime"] and pins["runtime"]["actual_runtime_entry_count"]==5151 and pins["runtime"]["inventory_entry_count"]==5145)
ck("runtime inventory pinned",F("runtime_manifest.json")["sha256"]=="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9")
acc=J("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json");run=J("accepted_zero_tail/run.json");component=J("ZEROTAIL_ACCEPTED_COMPONENT.json")
ck("root737e exact admission body",F("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json")["sha256"]=="cd14973922b0f89bf481a73502e0e8cc7daab8ebfc10dca4582d43777eac6f61" and component["root_acceptance_commit"]=="737e1e0ed6a7d3c3aa5d3bbeed31aba769ee442d")
ck("selected-only original custody honest",acc["original_run"]["log_attempts"]==1 and acc["original_run"]["artifact_attempts"]==0 and acc["original_selected_custody"]["full_archive_custody"] is False and acc["original_selected_custody"]["selected_members"]==9)
ck("exact full new admitted row",component["root_acceptance"]==acc and component["row"]["original_acceptance"]["stages"]==run["stages"])
ck("original unknown fields remain null",run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["targets"][0]["trace_sha256"] is None and run["targets"][0]["canonical_replay_key"] is None)
manifest=J("accepted_imports.json");oldmanifest=J("original46/accepted_imports.json")
ck("47 imports and exact original46",len(manifest["imports"])==47 and manifest["imports"]==oldmanifest["imports"]+[component["row"]])
for i,(a,b) in enumerate(zip(manifest["imports"][:46],oldmanifest["imports"])):
    ck("unchanged accepted provider source object nulls:"+str(i),a==b)
ck("original providers byte-value unchanged",manifest["providers"]==oldmanifest["providers"])
for role in ("source","object"):
    spec=component["row"][role]
    ck("accepted ZeroTail repository provider:"+role,spec["kind"]=="repository_file" and spec["commit"]=="31ca7aa4a07e5df06f3e674306e46502982086a2" and spec["original_mode"]==420 and spec["repository"]=="taco-jpg/p196-algorithm")
ck("accepted exact ZeroTail original source",component["row"]["source"]["sha256"]==F("accepted_zero_tail/Source.lean.txt")["sha256"]=="8e16e5407a3d7e2f109592178c772c3625a7d00210a15327863a213434562aba")
ck("accepted exact ZeroTail original object",component["row"]["object"]["sha256"]=="29125a8eacf44f3e8efb471d0bca297843612ab4e88692421fbcaeae3d28ae6d" and component["row"]["object"]["bytes"]==1635744 and component["row"]["object"]["git_blob"]=="e912b5fe28d36b494ea01c3f8466c14f33a5c617")
for i,stage in enumerate(run["stages"]):
    ck("admitted original stage:"+str(i),stage["returncode"]==0 and stage["status"]=="passed" and stage["postcheck"]["status"]=="passed" and stage["postcheck"]["accepted_import_count"]==46 and stage["postcheck"]["runtime"]["actual_entries"]==5151 and stage["postcheck"]["runtime"]["status"]=="passed")
graph={r["module"]:r["imports"] for r in manifest["imports"]}
for t in pins["targets"]: graph[t["module"]]=t["source_imports"]
cl=J("EXACT_SOURCE_CLOSURE.json")
ck("exact closed52-node graph",len(graph)==52 and cl["graph"]==graph and cl["accepted_inputs"]==47 and cl["pending_inputs"]==0 and cl["new_modules"]==5)
ck("exact88 project5 Std edges",sum(d.startswith("P196.") for v in graph.values() for d in v)==88 and sum(d=="Std" for v in graph.values() for d in v)==5)
visited=set();active=set();bad=[]
def visit(n):
    if n=="Std": return
    if n not in graph or n in active: bad.append(n);return
    if n in visited:return
    active.add(n)
    for d in graph[n]:visit(d)
    active.remove(n);visited.add(n)
available=set(r["module"] for r in manifest["imports"])
for t in pins["targets"]:
    ck("producer order:"+t["module"],all(d in available or d=="Std" for d in t["source_imports"]))
    visit(t["module"]);available.add(t["module"])
ck("all52 reachable acyclic",not bad and len(visited)==52)
eps=J("ENDPOINTS.json")["endpoints"]
ck("five distinct full endpoints",len(eps)==len(pins["targets"])==5 and len({e["endpoint"] for e in eps})==5)
source_contracts=[]
for i,(t,ep) in enumerate(zip(pins["targets"],eps)):
    authority=pins["source_authorities"][t["module"]];sr=J(authority["file"]);pub=J(authority["public_file"]);source=files[t["source_file"]];audit=files[t["audit_file"]]
    marker="theorem "+t["endpoints"][0].split(".")[-1]
    typ=source.split(marker,1)[1].split(" := by",1)[0];literal=audit.split("\nexample",1)[1].split(" :=",1)[0];tel=typ.split(" :\n",1)[0]
    ck("genuine source receipt:"+str(i),F(authority["file"])["sha256"]==authority["sha256"] and sr["status"]=="PASS_UNCOMPILED" and sr["candidate"]["commit"]==authority["candidate_commit"] and sr["native_acceptance"] is None)
    ck("exact source receipt schema:"+str(i),sr["exact_source_scope"]==({"modules":1,"endpoints":1} if i==2 else {"new_modules":1,"endpoints":1})==authority["exact_source_scope"])
    ck("exact source audit content authority:"+str(i),F(t["source_file"])["sha256"]==t["source_sha256"]==sr["source"]["sha256"] and F(t["audit_file"])["sha256"]==t["audit_sha256"]==sr["audit"]["sha256"])
    ck("full original17/14/five source/audit:"+str(i),typ==sr["complete_source_type"]==pub["complete_source_type"]==ep["literal_type"] and literal==sr["complete_literal_audit_type"]==pub["complete_literal_audit_type"]==ep["audit_literal_type"] and tel==sr["public_telescope"]==pub["public_telescope"]==ep["public_telescope"] and literal.split(" :\n",1)[0]==tel and all(x["original_binders"]==17 and x["original_premises"]==14 and x["conclusion_implications"]==5 for x in (sr,pub,ep)))
    ck("full literal leadingLF:"+str(i),typ.startswith("\n") and not typ.startswith("\n\n") and literal.startswith("\n") and not literal.startswith("\n\n"))
    ck("selected source/audit imports:"+str(i),re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",source)==t["source_imports"] and re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",audit)==[t["module"]])
    ck("one full literal axiom command:"+str(i),re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit)==[ep["endpoint"]])
    source_contracts.append({"module":t["module"],"endpoint":ep["endpoint"],"source":F(t["source_file"]),"audit":F(t["audit_file"]),"source_review":authority,"public_telescope":tel,"complete_source_type":typ,"complete_literal_audit_type":literal})
graft=J("CURRENT_SOURCE_BODY_BINDINGS.json")["rows"]
ck("exact131 historical source graft",len(graft)==131 and tree_from_rows(graft)=="9d6b51a77b776c5bb2f1d29f9cc00d2e5fac5b7b")
for r in graft:
    c=by["source_chain/"+r["path"]]
    ck("historical source unchanged:"+r["path"],all(c[k]==r[k] for k in ("mode","bytes","sha256","git_blob_sha1")))
ck("historical pending labels retained",J("SOURCE_CHAIN_GRAFT.json")["all_original_source_freeze_statuses_unchanged"] is True and J("DEPENDENCY_ADMISSION_RESOLUTION.json")["historical_source_freeze_labels_unchanged"] is True)
patterns={
 "restored-whole-root-failclosed":'if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"',
 "mode-failclosed":'if result["mode_failures"]:\n            result["status"] = "failed"',
 "runtime-failclosed":'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"',
 "postcheck-must-pass":'need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")',
 "earlier-objects-cumulative":'objects[new_object] = digest(path)',
 "stop-first-failure":'if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)',
 "same-object-replay":'need(digest(obj) == same_hash, "Same-object replay identity changed")',
 "same-object-audit":'need(digest(obj) == same_hash, "Same-object imported audit identity changed")',
 "read-only-restored-source-object":'stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444',
 "exact-root-file-set":'actual_files == set(files) | {"gate_pins.json"}',
 "exact-input-review-map":'review.get("approved_immutable_input_sha256") == immutable',
 "strict-newtarget":'need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")',
 "one-native-thread":'LEAN_NUM_THREADS="1"',
 "single-endpoint-axioms":'need(len(axioms) == 1, "Exact one-endpoint target audit differs")',
 "strict15-native-launches":'record["native_launch_attempts"] == 15',
 "all-five-objects":'len(objects) == 5',
}
for name,pattern in patterns.items():ck("whole-code-semantic-guard:"+name,pattern in ctrl)
ck("five exact stage enumeration",[(t["module"],s) for t in pins["targets"] for s in ("compile","official_replay","imported_audit")].__len__()==15 and 'for t in targets for stage_name in ("compile", "official_replay", "imported_audit")' in ctrl)
ck("original trace missing remains null",'need(old["original_provider_replay_key"] is None, "Absent original key was fabricated")' in ctrl)
ck("original historical compiler unknown fields null",'original_compiler_binary_sha256=None, original_full_std_inventory=None' in ctrl)

policy=J("OUTPUT_AND_PRESERVATION_POLICY.json");finalization=J("FINALIZATION_CONTRACT.json")
ck("same finalization scope limits",finalization["scope"]==scope and finalization["limits"]==limits and finalization["old_accepted_proof_processes"]==0)
ck("finalization descriptor keys",finalization["operative_review_descriptor_exact_keys"]==["file","sha256"])
ck("narrow root-only finalization","Change only enabled false to true" in finalization["allowed_root_finalization"]["gate_pins"] and "Every other change requires renewed independent review" in finalization["allowed_root_finalization"]["gate_pins"] and "Root alone adds byte-identical WORKFLOW.yml" in finalization["allowed_root_finalization"]["active_workflow"])
permissions=workflow.split("permissions:\n",1)[1].split("concurrency:\n",1)[0]
ck("read-only unchanged workflow permissions",permissions=="  contents: read\n  actions: read\n" and permissions==files["original46/WORKFLOW.yml"].split("permissions:\n",1)[1].split("concurrency:\n",1)[0])
workflow_patterns={
 "first-push-attempt":"github.event_name == 'push' && github.run_attempt == 1",
 "owned-route":"os.environ.get('GITHUB_REF')!='refs/heads/research/f86-eight18-seven-fourteenth-native-20261225'",
 "disabled-bootstrap":"pins.get('enabled') is not True",
 "schema-bootstrap":"pins.get('schema')!='p196-r64-eight18-seven-fourteenth-native-v1'",
 "unpersisted-credentials":"persist-credentials: false",
 "active-workflow-equality":"live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()",
 "quoted-step":'name: "Verify Seven through FourteenthJoint: five new modules and five complete endpoints"',
 "360-minute-envelope":"timeout-minutes: 360",
 "always-preservation":"- name: Preserve every actual input and diagnostic\n        if: always()",
 "always-upload":"- uses: actions/upload-artifact@v4\n        if: always()",
 "no-ref-permission":"contents: read",
 "prior-cache-identity":"previous_specs = (SOURCE_EXPECTED, OBJECT_EXPECTED, *TENTH_EXPECTED.values(), *QFIVE_EXPECTED.values())",
 "new-source-object-only":'for role in ("source", "object"):',
 "exclusive-cache-write":"os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o444",
 "zero-tail-full-identity":"object_identity(actual, expected)",
 "previous-cache-preserved":'"Prior accepted cache payload changed"',
 "cache-set-closed":'"Unexpected admitted ZeroTail cache entry"',
 "frozen-input-paths":"rel.is_absolute() or '..' in rel.parts or rel.as_posix()!=name",
}
for name,pattern in workflow_patterns.items():ck("whole-workflow-semantic-guard:"+name,pattern in workflow)
ck("preflight precedes all restoration and new native",workflow.index(' --check\n')<workflow.index('mkdir "$RUNNER_TEMP/r64-eight18-seven-fourteenth-native-cache"')<workflow.index('- name: Restore the exact previously exported runtime')<workflow.index('- name: "Verify Seven through FourteenthJoint'))
ck("native body has strict fullaudit and warning flags",'-DwarningAsError=true' in unit and '-DautoImplicit=false' in unit and '"-j1"' in unit)
zero_expected=json.loads(workflow.split("ZEROTAIL_EXPECTED = json.loads(r'''",1)[1].split("''')",1)[0])
ck("workflow exact admitted source/object descriptors",zero_expected=={k:component["row"][k] for k in ("source","object")})
ck("workflow exact genuine admission bytes hash",'acceptance = object_read(packet / "accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json", 16596, 16596)' in workflow and F("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json")["sha256"] in workflow)
ck("workflow exact current-row46",'matches[0][0] == 46' in workflow and '"Exact admitted ZeroTail row46 required"' in workflow)
ck("actual current claim hardguard","TASK = 'p196-r64-eight18-seven-fourteenth-native-47-5-5'" in ctrl and 'claim.get("taskId") == TASK and claim.get("agentNumber") == 64' in ctrl and 'claim["fence"] == pins.get("native_task_fence") == 2' in ctrl and 'claim.get("owner") == "bowen"' in ctrl and 'claim.get("status") == "active" and claim.get("resultEventId") is None' in ctrl and 'claim["expiresAt"] - claim["updatedAt"] == 900000' in ctrl)
projection_block=workflow.split("          text_targets={\n",1)[1].split("\n          }\n",1)[0]
projected={}
for line in projection_block.splitlines():
    m=re.fullmatch(r'\s*"([^"]+)":(None|\{.*\}),',line)
    ck("projection literal DATA parse:"+line.strip()[:100],m is not None)
    if m:projected[m.group(1)]=None if m.group(2)=="None" else json.loads(m.group(2))
expected_projected={"r64-eight18-seven-fourteenth-bootstrap.log":None,"r64-eight18-seven-fourteenth-native/evidence/run.json":None,"r64-eight18-seven-fourteenth-native-export-manifest.json":None}
objects_expected=[]
for t in pins["targets"]:
    mod=t["module"];base=mod.split(".")[-1];prefix="r64-eight18-seven-fourteenth-native/"
    op=prefix+"objects/"+mod.replace(".","/")+".olean";objects_expected.append(op);expected_projected[op]=None
    expected_projected[prefix+"lean/"+mod.replace(".","/")+".lean"]={k:F(t["source_file"])[k] for k in ("bytes","sha256")}
    expected_projected[prefix+"lean/Audits/"+base+".lean"]={k:F(t["audit_file"])[k] for k in ("bytes","sha256")}
    for stage in ("compile","official_replay","imported_audit"):expected_projected[prefix+"evidence/"+base+"."+stage+".log"]=None
ck("all33 exact projected paths and identities",len(projected)==33 and projected==expected_projected and policy["expected_projected_members"]==33)
object_literal=workflow.split("          allowed_objects={",1)[1].split("}\n",1)[0]
allowed=re.findall(r'"([^"]+)"',object_literal)
ck("exact five new object export paths",sorted(allowed)==sorted(objects_expected)==sorted(policy["allowed_new_objects"]) and len(allowed)==5)
ck("seal precedes projection",workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index("# Read-only byte projection after the original archive has been sealed.")<workflow.index("text_targets={"))
ck("unchanged16MiB projection caps",policy["per_file_projection_limit"]==policy["aggregate_projection_limit"]==16777216 and "0<=meta['bytes']<=16*1024*1024" in workflow and "if total>16*1024*1024:" in workflow)
ck("projection failure preserves sealed archive", "'kind':'projection_error'" in workflow and "'original_inner_archive':{'bytes':out.stat().st_size,'sha256':digest}" in workflow and "'projected_partial_objects_are_not_accepted':True" in workflow and "'native_acceptance_claimed':False" in workflow)
ck("exact retained artifact upload label",'name: f86-eight18-zero-tail-\x24{{ github.run_id }}-\x24{{ github.run_attempt }}' in workflow and 'path: \x24{{ runner.temp }}/r64-eight18-seven-fourteenth-native-evidence.zip' in workflow)
omissions=policy["old_objects_omitted_only_from_future_export"]
ck("four historical object omissions explicit",len(omissions)==4 and {r["path"] for r in rows if r["path"].endswith(".olean")}=={r["packet_path"] for r in omissions})
for o in omissions:
    ck("omitted historical object immutable:"+o["packet_path"],all(by[o["packet_path"]][k]==o[k] for k in ("bytes","sha256","git_blob_sha1")))
ck("expected2284 bootstrap exports",len(rows)-len(omissions)==2284 and "if path.suffix=='.olean' and name not in allowed_objects:" in workflow)
ck("unexported old roots caches runtime explicit","'old_import_roots_exported':False,'provider_cache_exported':False,'runtime_binary_archive_exported':False" in workflow)
readback=read_json(OUT/"AUTHOR_SOURCE_READBACK.json")
ck("author readback complete saved body identity",fp((OUT/"AUTHOR_SOURCE_READBACK.json").read_bytes())["sha256"]=="25c3fc483b2f6d2aa6b3ef37fe85f974d9409354eb60f346bf65dfb478dd514d")
ck("author readback actual2288 bindings",readback["actual_current_git_rows"]==sorted(rows,key=lambda r:r["path"]))
ck("author readback explicit63full and2225reuses",readback["fresh_current_text_count"]==62 and readback["fresh_current_binary_count"]==1 and sum(r["files"] for r in readback["authenticated_whole_body_reuses"])==2225)
for r in readback["current_changed_text_whole_readbacks"]:
    ck("current changed full local whole body:"+r["path"],r["path"] in files and all(F(r["path"])[k]==r[k] for k in ("bytes","sha256","git_blob_sha1")) and r["whole_body_equal"] and r["passed"])
binary=readback["current_saved_Git_binary_whole_readback"]
ck("saved Git binary reuse explicit exact original",binary["bytes"]==1635744 and binary["sha256"]==component["row"]["object"]["sha256"] and binary["git_blob_sha1"]==component["row"]["object"]["git_blob"] and binary["crc32"]=="6ab45929" and binary["whole_body_decoded"] and binary["canonical_base64_roundtrip"] and binary["passed"] and binary["provider_original_requests"]==0)
ck("current raw commit parent",ancestry["candidate"]["sha"]=="edea7de78a71d6ac6fdf003bc01c54e797451cc5" and ancestry["candidate"]["parents"]==[{"sha":"79560ac1df538aa6b29e5ee7d93dffad3ecb6526"}] and ancestry["candidate"]["tree"]["sha"]=="7f242495473cde3593cad8d4c4bc6b60505ad24a")
ck("early raw parent exact original",ancestry["early"]["parents"]==[{"sha":"33dc4f42f68c26c26f772d69eff9e4b7a6f00ead"}] and ancestry["baseline"]["parents"]==[{"sha":"2b8bc91c7a1fea4dda496beff250162eef20bff9"}])
for name in ("root","research","checkpoints"):
    ck("raw shallow Git tree:"+name,ancestry[name]["truncated"] is False and git_tree(ancestry[name]["tree"])==ancestry[name]["sha"])
packet_name="f86-eight18-seven-fourteenth-native-20261225"
prior_checkpoints=git_tree([r for r in ancestry["checkpoints"]["tree"] if r["path"]!=packet_name])
prior_research=git_tree([{**r,"sha":prior_checkpoints} if r["path"]=="checkpoints" else r for r in ancestry["research"]["tree"]])
prior_root=git_tree([{**r,"sha":prior_research} if r["path"]=="research" else r for r in ancestry["root"]["tree"]])
ck("outside packet unchanged at all ancestors",prior_root==ancestry["baseline"]["tree"]["sha"]=="f368f67a87430249c70e9b6b7f235cd8e81a92b0" and prior_checkpoints==ancestry["outside_root"]["removed_subtree_tree"] and prior_research==ancestry["outside_root"]["removed_subtree_research"])
ck("current root raw chain",next(r["sha"] for r in ancestry["root"]["tree"] if r["path"]=="research")==ancestry["research"]["sha"] and next(r["sha"] for r in ancestry["research"]["tree"] if r["path"]=="checkpoints")==ancestry["checkpoints"]["sha"] and next(r["sha"] for r in ancestry["checkpoints"]["tree"] if r["path"]==packet_name)==actual["sha"])
changes=ancestry["normal_delta"];root="research/checkpoints/"+packet_name+"/"
ck("exact63 successor paths",len(changes)==63 and sum(r["status"]=="added" for r in changes)==60 and sum(r["status"]=="modified" for r in changes)==3 and all(r["filename"].startswith(root) for r in changes))
for r in changes:
    name=r["filename"][len(root):]
    ck("actual current successor path:"+name,r["status"] in ("added","modified") and by[name]["git_blob_sha1"]==r["sha"] and (name in files or name==binary["path"]))
author=read_json(OUT/"AUTHOR_REPORT_REPRODUCED.json");receipt=read_json(OUT/"AUTHOR_REPRODUCTION_RECEIPT.json")
ck("all7255 author DATA report reproduced",author==J("AUTHOR_DATA_CHECKS.json") and receipt["check_count"]==7255 and receipt["failed"]==[] and receipt["exact_entire_saved_report"] is True and receipt["supplied_complete_files"]==240 and receipt["current_rows"]==2288)
ck("actual DATA checker inputs bound",receipt["checker"]==F("AUTHOR_DATA_CHECKER.js") and receipt["recipe"]==F("AUTHOR_DATA_INPUT_RECIPE.json"))
ck("prior roles disclosed in requirements",req["roles"]["control_author"]=="root/cap_continuation" and req["roles"]["prior_zero_tail_control_author"]=="root" and req["roles"]["prior_zero_tail_control_reviewer"]=="root/audit_existing" and req["roles"]["genuine_source_reviewer"]=="root/cap_continuation")
failed=[r for r in checks if not r["passed"]]
report={"schema":1,"status":"PASS" if not failed else "FAIL","candidate":"edea7de78a71d6ac6fdf003bc01c54e797451cc5","check_count":len(checks),"failed":failed,"checks":checks,"method":"Independent stdlib DATA-only full-file hashes, source/type/schema/inverse/graph/code semantics and actual Git tree reconstruction. Candidate Python, helpers and proofs are never executed.","action_counts":{"candidate_controller":0,"helper":0,"Python_AST":0,"Lean":0,"replay":0,"model":0,"original_endpoint":0,"ref_mutation":0}}
bindings={"schema":1,"candidate":ancestry["candidate"],"packet_tree":actual["sha"],"all_current_rows":sorted(rows,key=lambda r:r["path"]),"complete_current_local_bodies":sorted(full_rows,key=lambda r:r["path"]),"baseline_reuse":{"commit":"33dc4f42f68c26c26f772d69eff9e4b7a6f00ead","packet_tree":"3e686f8413b9955b0a7f67470e96a72e4af831c5","files":2066,"genuine_prior_review":"2b8bc91c7a1fea4dda496beff250162eef20bff9"},"source_contracts":source_contracts,"source_graft_rows":graft,"exact_projected_members":projected,"exact_omissions":omissions,"outside_root":{"removed_new_packet_tree":prior_checkpoints,"prior_research_tree":prior_research,"prior_root_tree":prior_root},"author_reproduction":receipt,"binary_qualification":"Reviewer did not freshly acquire any original or binary. Exact actual Git identity and genuine Root737e original admission are independently joined; author current saved-Git binary full readback is reused explicitly.","native_result":None}
(OUT/"INDEPENDENT_DATA_CHECKS.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
(OUT/"INDEPENDENT_BINDINGS.json").write_text(json.dumps(bindings,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":report["status"],"check_count":len(checks),"failed":failed,"bindings":fp((OUT/"INDEPENDENT_BINDINGS.json").read_bytes()),"report":fp((OUT/"INDEPENDENT_DATA_CHECKS.json").read_bytes())}))
sys.exit(0 if not failed else 1)
