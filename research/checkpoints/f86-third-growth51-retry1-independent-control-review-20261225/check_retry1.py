from __future__ import annotations
import ast, hashlib, importlib.util, json, pathlib, stat, sys
sys.dont_write_bytecode=True
BASE=pathlib.Path("/workspace/scratch/f86b97150128/root_third_growth51_retry1_review")
PACKET=pathlib.Path("/home/agent/cap_third_growth_retry1_51/packet")
remote=json.loads((BASE/"remote_metadata.json").read_text())
original=json.loads((BASE/"original_metadata.json").read_text())
checks=[]
def need(name,ok):
    checks.append({"name":name,"pass":bool(ok)})
    if not ok: raise AssertionError(name)
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def j(n): return json.loads((PACKET/n).read_text())
def body(n): return (PACKET/n).read_bytes()
expected={x["path"]:x for x in remote["tree"]["tree"] if x["type"]=="blob"}
local={p.relative_to(PACKET).as_posix():p for p in PACKET.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
need("exact600 local and immutable Git file set",len(expected)==600 and set(expected)==set(local))
rows=[]
for name,path in sorted(local.items()):
    b=path.read_bytes();e=expected[name]
    need("full local bytes and Git identity "+name,not path.is_symlink() and stat.S_ISREG(path.stat().st_mode) and len(b)==e["size"] and git(b)==e["sha"] and e["mode"]=="100644")
    rows.append({"path":name,"bytes":len(b),"sha256":sha(b),"git_blob":git(b),"git_mode":e["mode"]})
by={x["path"]:x for x in rows}
pins=j("gate_pins.json")
need("disabled599-pin exact map",pins["enabled"] is False and len(pins["files"])==599 and set(pins["files"])==set(by)-{"gate_pins.json"})
for n,s in pins["files"].items(): need("exact operative pin "+n,by[n]["sha256"]==s)
for filename in ["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]:
    data=j(filename);listed={r["path"]:r for r in data["files"]}
    need("exact declared file map "+filename,set(listed)==set(by)-set(data["exclusions"]))
    for n,r in listed.items(): need("complete file row "+filename+" "+n,r["bytes"]==by[n]["bytes"] and r["sha256"]==by[n]["sha256"] and r["git_blob_sha1"]==by[n]["git_blob"] and r["mode"]=="100644")
need("original574 plus exact45 delta binds all600",all(expected[n]["sha"]==r["sha"] and expected[n]["size"]==r["size"] and expected[n]["mode"]==r["mode"] for n,r in original["reconstructed_candidate"].items()))
for r in original["preserved_originals"]:
    e=original["baseline_original_blobs"][r["original_path"]]
    need("preserved overwritten original "+r["original_path"],by[r["preserved_path"]]["git_blob"]==e["sha"] and by[r["preserved_path"]]["bytes"]==e["size"])
need("all18 failed original files preserved",len(j("ORIGINAL_FAILURE_BINDINGS.json")["files"])==18)
for r in j("ORIGINAL_FAILURE_BINDINGS.json")["files"]: need("original failure body "+r["path"],by[r["path"]]["sha256"]==r["sha256"] and by[r["path"]]["bytes"]==r["bytes"] and by[r["path"]]["git_blob"]==r["git_blob_sha1"])
for name,delta_name in [("run_gate.py","CONTROLLER_DELTA.json"),("legacy_intake.py","RESTORER_ADAPTER_DELTA.json"),("WORKFLOW.yml","WORKFLOW_DELTA.json")]:
    delta=j(delta_name);old=(PACKET/delta["original_preserved"]).read_text();new=(PACKET/name).read_text();x=old
    for group in delta["groups"]:
        need("exact forward group count "+name+" "+group["old"][:50],x.count(group["old"])==group["occurrences"]);x=x.replace(group["old"],group["new"])
    need("complete forward "+name,x==new)
    for group in reversed(delta["groups"]):
        need("exact inverse group count "+name+" "+group["new"][:50],x.count(group["new"])==group["occurrences"]);x=x.replace(group["new"],group["old"])
    need("exact original restored "+name,x==old)
    need("before after byte identities "+name,sha(old.encode())==delta["before"]["sha256"] and sha(new.encode())==delta["after"]["sha256"])
oldmanifest=j("prior/schema_failure/accepted_imports.json");manifest=j("accepted_imports.json");intake=j("intake/accepted_inputs51.json")
need("only operative schema correction",manifest==dict(oldmanifest,schema="p196-r71-global-accepted-provider-manifest-v1") and oldmanifest["schema"]==1 and oldmanifest["enabled"] is True)
need("exact immutable intake two-field overlay",intake["schema"]==1 and intake["enabled"] is False and manifest==dict(intake,schema="p196-r71-global-accepted-provider-manifest-v1",enabled=True))
need("all51 complete input records providers and authority retained",len(manifest["imports"])==51 and manifest["imports"]==oldmanifest["imports"] and manifest["providers"]==oldmanifest["providers"] and manifest["authority"]==oldmanifest["authority"])
oldpins=j("prior/schema_failure/gate_pins.json");config=j("CONFIG_DELTA.json")
before={k:v for k,v in oldpins.items() if k!="files"};after={k:v for k,v in pins.items() if k!="files"}
need("complete config before after",before==config["non_files_before"] and after==config["non_files_after"])
changed={k for k in set(before)|set(after) if before.get(k)!=after.get(k)}
need("exact seven config fields",changed=={"enabled","closure","control_review","native_task_fence","activation_blockers","proposed_branch","proposed_workflow"} and changed==set(config["changed_fields"]))
need("full native target resource runtime authority retained",all(oldpins[k]==pins[k] for k in ["schema","toolchain","new_scope","limits","targets","runtime","source_authorities"]))
need("finite object never recompiled",pins["targets"][0]["module"]=="ThirdGrowthZeroSupport" and pins["targets"][0]["compile"] is False and pins["targets"][0]["retained_object"]["sha256"]=="fe473d51b08633e10b20a03384be6219179e3fc11be0d29cca6ca890e76e0c4a" and pins["targets"][1]["compile"] is True)
claim=j("ACTUAL_NATIVE_CLAIM.json")["task"]
need("actual renewed fence2 snapshot",claim==original["current_task_snapshot"] and claim["taskId"]=="p196-r64-third-growth-zero-actual-native-51-2-3" and claim["fence"]==2 and pins["native_task_fence"]==2)
req=j("CONTROL_REVIEW_REQUIREMENTS.json")["required_fields"]
need("complete required review immutable code hashes",all(by[n]["sha256"]==s for n,s in req["approved_code_sha256"].items()) and by["WORKFLOW.yml"]["sha256"]==req["approved_workflow_sha256"] and by["ACCEPTED51_HANDOFF.json"]["sha256"]==req["approved_input_handoff_sha256"])
need("no author control approval",j("INDEPENDENT_CONTROL_REVIEW.json")["status"]=="PENDING_INDEPENDENT_CONTROL_REVIEW")
def load(name):
    spec=importlib.util.spec_from_file_location("r64_independent_retry1_"+name,PACKET/(name+".py"))
    module=importlib.util.module_from_spec(spec);sys.modules[spec.name]=module;spec.loader.exec_module(module);return module
restore=load("restore_imports")
# Only read-only entry contracts and retained local-original metadata are invoked.
loaded,pins2,raw,parsed=restore.load_packet(PACKET,"accepted_imports.json",True)
need("actual unchanged global load_packet entry passes",loaded==PACKET and pins2==pins and raw==body("accepted_imports.json") and parsed==manifest)
modules=restore.validate_graph(parsed)
need("actual unchanged global graph validator passes51",len(modules)==51)
helper=load("runtime_helpers");legacy=load("legacy_intake")
authority,parsed2,modules2,graph=legacy.validate(PACKET,pins,helper,restore)
need("actual corrected readonly metadata adapter passes",parsed2==manifest and modules2==modules and len(graph)==51)
need("retained finite historical modes remain unknown",authority["finite_runtime"]["status"]=="passed_recorded_subset_only")
entry=j("RESTORE_LOADER_ENTRY_CONTRACT.json")
need("entry inventory exact unchanged helper identity",entry["helper_source_sha256"]==by["restore_imports.py"]["sha256"] and len(entry["all_need_calls"])==102 and entry["all_need_call_count"]==102)
tree=ast.parse((PACKET/"restore_imports.py").read_text())
calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="need"]
need("all102 actual helper need call lines preserved",len(calls)==102 and sorted(n.lineno for n in calls)==sorted(r["line"] for r in entry["all_need_calls"]))
helper_text=(PACKET/"restore_imports.py").read_text()
for row in entry["all_need_calls"]:
    n=next(n for n in calls if n.lineno==row["line"])
    need("actual helper entry condition "+str(row["line"]),ast.get_source_segment(helper_text,n.args[0])==row["condition"] and ast.get_source_segment(helper_text,n.args[1])==row["message"])
need("preflight adapter precedes all native restoration",(PACKET/"run_gate.py").read_text().index("legacy.validate(packet, pins, helper, restore)")<(PACKET/"run_gate.py").read_text().index("restore.restore_accepted_imports(packet, cache_root, import_root, evidence_root)"))
result={"schema":1,"status":"PASS_INDEPENDENT_RETRY1_CONTROL_BINDINGS_AND_READONLY_ENTRY","candidate":remote["candidate"],"checks":checks,"full_local_byte_rows":rows,"actual_metadata_entry":{"load_packet":"passed","validate_graph_inputs":len(modules),"legacy_validate":"passed","native_processes":0,"provider_requests":0},"authority_summary":authority,"unchanged_helper_need_calls":102,"new_control_review":None}
(BASE/"INDEPENDENT_STATIC_REVIEW.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":result["status"],"checks":len(checks),"files":len(rows),"all_pass":all(x["pass"] for x in checks),"native_processes":0,"provider_requests":0}))
