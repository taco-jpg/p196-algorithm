from pathlib import Path
import ast, copy, hashlib, json, re
BASE=Path("/home/agent/uniform_first_ninth39_gate_0001")
PACKET=BASE/"packet"
OLD=PACKET/"original38"
BRANCH="research/f86-five-nine-first-ninth-correlated-native-20261225"
ROOT="research/checkpoints/f86-five-nine-first-ninth-correlated-native-20261225"
MODULE="P196.Actual196NongrowthAdjacency.OuterElevenFiveNineNinthFirstSupport"
FIRST="P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport"
SEVENTH="P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport"
ENDPOINT=MODULE+".actual196_0001000_eleven_five_nine_ninth_first_support"
FIRST_ENDPOINT=FIRST+".actual196_0001000_eleven_five_nine_eighth_first_support"
SOURCE_COMMIT="fe3c8dcc80eb5b7eb7001438f65b806b65ad3ef8"
SOURCE_REVIEW="0c3199a8c39181fb5225a672129ef0f20a0d9c5a"
ADMISSION="bc67b0d8eb392ce2fd124fb173fa41c4dccf5722"
BOOTSTRAP="188a5fc064a456c1c590a251c95052ea7e8745ca"
EVIDENCE="de790ab2184933bc9f25ad16db2a1e2b62ce32a2"
SCOPE={"accepted_inputs":39,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
REQUIRED_STATUS="PASS_FIVE_NINE_FIRST_NINTH39_SOURCE_CONTROL_REVIEW_INACTIVE"
def raw(name): return (PACKET/name).read_bytes()
def text(name): return raw(name).decode("utf-8")
def obj(name): return json.loads(raw(name))
def sha(body): return hashlib.sha256(body).hexdigest()
def spec(name):
    b=raw(name)
    return {"file":name,"bytes":len(b),"sha256":sha(b),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"mode":"100644"}
def write(name, value):
    p=PACKET/name;p.parent.mkdir(parents=True,exist_ok=True)
    b=(json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode() if not isinstance(value,(str,bytes)) else (value.encode() if isinstance(value,str) else value)
    p.write_bytes(b);p.chmod(0o644)
    return spec(name)
def j(value): return json.dumps(value,ensure_ascii=False,separators=(",",":"))
old_pins=obj("original38/gate_pins.json")
old_manifest=obj("original38/accepted_imports.json")
admission=obj("first38_admission/ROOT_ACCEPTANCE.json")
review=obj("current_source/INDEPENDENT_SOURCE_REVIEW.json")
bindings=obj("current_source/INDEPENDENT_BINDINGS.json")
api=obj("current_source/PUBLIC_API.json")
historical_graph=obj("current_source/EXACT_SOURCE_CLOSURE.json")
source=text("sources/OuterElevenFiveNineNinthFirstSupport.lean.txt")
audit=text("audits/OuterElevenFiveNineNinthFirstSupport.lean.txt")
assert sha(source.encode())==review["source"]["sha256"]=="3f764c0d2cf95213a751885ef3943e922170463cc12749d5b7ab326ef6dcf740"
assert sha(audit.encode())==review["audit"]["sha256"]=="b1f66a0006b945646a989114cf9f66c1157ecf4821ba426d3e011362d91334c8"
assert review["candidate_commit"]==SOURCE_COMMIT and review["schema"]=="p196-independent-firstninth-source-review-v1"
assert spec("first38_admission/ROOT_ACCEPTANCE.json")["sha256"]=="9246e7fde804ef93a0f38a343a680ac668058b8f7c658ebb0f3398efe7c4162f"
assert admission["status"]=="ACCEPTED_ORIGINAL_NATIVE_THEOREM_FROM_SEALED_ARCHIVE"
for row in bindings["files"]:
    actual=spec("current_source/"+row["path"])
    assert all(actual[k]==row[k] for k in ("bytes","sha256","git_blob_sha1","mode")),row["path"]
assert len(bindings["files"])==78 and len(old_manifest["imports"])==38
original38_rows=json.loads((BASE/"ORIGINAL38_BYTE_BINDINGS.json").read_text())
assert len(original38_rows)==1053
for row in original38_rows:
    a=spec(row["path"])
    assert all(a[k]==row[k] for k in ("bytes","sha256","git_blob_sha1","mode")),row["path"]
component={"module":FIRST,"imports":[SEVENTH]}
for role,folder,suffix in (("source","lean",".lean"),("object","objects",".olean")):
    rel="r64-five-nine-eighth-first-native/"+folder+"/"+FIRST.replace(".","/")+suffix
    s=spec("first38_original/"+rel)
    original=copy.deepcopy(admission["accepted_object_provider"]) if role=="object" else {
        "kind":"immutable_git_blob","repository":"taco-jpg/p196-algorithm","commit":EVIDENCE,
        "path":"research/checkpoints/f86-five-nine-eighth-first-simp-repair-native-20261225/actual_51887010101_1/original/"+rel,
        "bytes":s["bytes"],"sha256":s["sha256"],"git_blob_sha1":s["git_blob_sha1"],"git_mode":"100644"}
    component[role]={"kind":"packet_file","file":"first38_original/"+rel,"bytes":s["bytes"],"sha256":s["sha256"],"original_mode":420,"original_git_provider":original}
component.update(trace=None,canonical_replay_key=None,
    original_acceptance={"commit":ADMISSION,"file":"first38_admission/ROOT_ACCEPTANCE.json",
        "sha256":spec("first38_admission/ROOT_ACCEPTANCE.json")["sha256"],"status":admission["status"],
        **{k:admission[k] for k in ("original_identity","full_type","original_stages","original_targets",
             "evidence_standard","fresh_provider_records","retained_missing_evidence","original_acquisitions")},
        "unknown_original_runtime_fields_preserved":True},
    current_context={"restoration_performed":False,"mode":None,"receipt":None},
    original_unknown_fields={"compiler_binary_sha256":None,"full_std_inventory":None})
write("FIRST38_ACCEPTED_COMPONENT.json",component)
handoff={"schema":"p196-r64-firstninth-accepted39-handoff-v1","scope":SCOPE,
 "original38_manifest_sha256":spec("original38/accepted_imports.json")["sha256"],
 "original38_handoff_sha256":spec("original38/INPUTS38_HANDOFF.json")["sha256"],
 "original38_authority":old_manifest["authority"],"accepted_first38":component,"first38_reexecution":False,
 "retained_missing_evidence":admission["retained_missing_evidence"],
 "original38_record_count":38,"original38_records_value_identical":True,
 "original38_provider_context":"The exact original38 packet and unchanged restoration hierarchy; packet_file paths in historical rows remain relative to that original context.",
 "source_review_historical_pending_qualification_retained":True,
 "genuine_first38_admission":{"commit":ADMISSION,**spec("first38_admission/ROOT_ACCEPTANCE.json")},
 "current_context":{"restoration_performed":False,"native_processes_started":0,"acceptance":None}}
write("INPUTS39_HANDOFF.json",handoff)
manifest=copy.deepcopy(old_manifest)
manifest.update(schema="p196-r64-firstninth-accepted39-manifest-v1",purpose="Exact original38 plus the explicitly archive-admitted First38 object; only FirstNinth is new.",
 accepted_roots=[FIRST],pending_roots=[],pending_producers=[],context_conflicts=[],
 imports=sorted(old_manifest["imports"]+[component],key=lambda r:r["module"]))
manifest["authority"]={
 "handoff_sha256":spec("INPUTS39_HANDOFF.json")["sha256"],
 "original38_manifest_sha256":spec("original38/accepted_imports.json")["sha256"],
 "original38_handoff_sha256":spec("original38/INPUTS38_HANDOFF.json")["sha256"],
 "first38_root_acceptance_commit":ADMISSION,
 "first38_root_acceptance_sha256":spec("first38_admission/ROOT_ACCEPTANCE.json")["sha256"],
 "first38_run_sha256":spec("first38_original/r64-five-nine-eighth-first-native/evidence/run.json")["sha256"],
 "restoration":"Unchanged original38 restoration in its original packet context, then exact readonly current39 copies; zero prior proof stages."}
write("accepted_imports.json",manifest)
accepted_graph={r["module"]:r["imports"] for r in manifest["imports"]}
target_graph={MODULE:[FIRST]}
graph={**accepted_graph,**target_graph}
assert graph==historical_graph["graph"]
closure={"schema":1,"status":"CLOSED_ACTUAL39_INPUTS_SOURCE_ONLY_NEW_TARGET","scope":SCOPE,
 "accepted_graph":accepted_graph,"target_graph":target_graph,"graph":graph,"total_nodes":40,
 "accepted_project_edges":68,"total_project_edges":69,"standard_edges":5,"missing":[],
 "acyclic":True,"all_reachable":True,
 "historical_source_closure":{"file":"current_source/EXACT_SOURCE_CLOSURE.json","sha256":spec("current_source/EXACT_SOURCE_CLOSURE.json")["sha256"],
 "status_preserved":historical_graph["status"],"new_admission_is_separate":True},
 "new_module_accepted":False}
assert len(accepted_graph)==39 and len(graph)==40
assert sum(x.startswith("P196.") for ds in accepted_graph.values() for x in ds)==68
assert sum(x.startswith("P196.") for ds in graph.values() for x in ds)==69
assert sum(x=="Std" for ds in graph.values() for x in ds)==5
seen=set();active=set()
def visit(n):
    if n=="Std": return
    assert n in graph and n not in active
    if n in seen:return
    active.add(n)
    for d in graph[n]:visit(d)
    active.remove(n);seen.add(n)
visit(MODULE);assert seen==set(graph)
write("EXACT_SOURCE_CLOSURE.json",closure)
write("ENDPOINTS.json",{"schema":1,"endpoints":[{"module":MODULE,"endpoint":ENDPOINT,
 "source_type":api["source_full_type"],"literal_type":api["literal_full_audit_type"],
 "full_literal_audit":audit,"original_binders":19,"original_premises":16,"new_public_premises":0,"correlated_quadruples":151}]})
write("BASELINE_PRESERVATION.json",{"schema":1,"original38_commit":BOOTSTRAP,
 "original38_packet":"research/checkpoints/f86-five-nine-eighth-first-simp-repair-native-20261225",
 "original38_files":original38_rows,"preserved1053":True,
 "original936_and855_histories":"All are inherited within these exact1053 files; historical task snapshots/source failures/reviews remain unchanged.",
 "first38_original_custody_commit":EVIDENCE,"first38_root_admission_commit":ADMISSION,
 "current_source_commit":SOURCE_COMMIT,"current_source_review_commit":SOURCE_REVIEW,"no_native_or_provider_execution":True})
first_original={p.relative_to(PACKET/"first38_original").as_posix():{"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
 for p in sorted((PACKET/"first38_original").rglob("*")) if p.is_file()}
old_controller=text("original38/run_gate.py")
controller=old_controller
deltas=[]
def change(label,before,after,count=1):
    global controller
    assert controller.count(before)==count,(label,controller.count(before),count)
    controller=controller.replace(before,after)
    deltas.append({"label":label,"before":before,"after":after,"occurrences":count})
code_paths=("run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py",
 "original38/run_gate.py","original38/original37/run_gate.py","original38/original37/original36/run_gate.py",
 "original38/original37/original36/original35/run_gate.py")
constants='sys.dont_write_bytecode = True\nSCHEMA = "p196-r64-firstninth-native-v1"\n'
constants+='EXACT_TARGETS = '+repr(((MODULE,review["source"]["sha256"],review["audit"]["sha256"]),))+'\n'
constants+='EXACT_ENDPOINTS = '+repr({MODULE:ENDPOINT})+'\nTASK = "p196-r64-five-nine-first-ninth-native-39-1-1"\n'
constants+='BRANCH = '+repr(BRANCH)+'\nSCOPE = '+repr(SCOPE)+'\nLIMITS = '+repr(LIMITS)+'\nCODE = '+repr(code_paths)+'\n'
constants+='EXACT_HELPERS = '+repr({n:spec(n)["sha256"] for n in ("runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py")})+'\n'
constants+='RUNTIME_SHA = '+repr(spec("runtime_manifest.json")["sha256"])+'\n'
constants+='RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"\n'
for n,p in (("ORIGINAL38_CONTROLLER_SHA","original38/run_gate.py"),("ORIGINAL37_CONTROLLER_SHA","original38/original37/run_gate.py"),
 ("ORIGINAL36_CONTROLLER_SHA","original38/original37/original36/run_gate.py"),("ORIGINAL35_CONTROLLER_SHA","original38/original37/original36/original35/run_gate.py")):
    constants+=n+' = '+repr(spec(p)["sha256"])+'\n'
constants+='MIDDLE = "P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport"\n'
constants+='FIVE_NINE = "P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture"\n'
constants+='SEVENTH = '+repr(SEVENTH)+'\nFIRST38 = '+repr(FIRST)+'\nFIRST38_ENDPOINT = '+repr(FIRST_ENDPOINT)+'\n'
for n,v in {"FIRST38_SOURCE_SHA":component["source"]["sha256"],"FIRST38_AUDIT_SHA":admission["audit"]["sha256"],
 "FIRST38_OBJECT_SHA":component["object"]["sha256"],"FIRST38_OBJECT_BYTES":component["object"]["bytes"],
 "FIRST38_OBJECT_GIT":admission["object"]["git_blob_sha1"],"FIRST38_BOOTSTRAP":BOOTSTRAP,
 "FIRST38_EVIDENCE":EVIDENCE,"FIRST38_ADMISSION_COMMIT":ADMISSION,
 "FIRST38_ADMISSION_SHA":spec("first38_admission/ROOT_ACCEPTANCE.json")["sha256"],
 "SOURCE_REVIEW_SHA":spec("current_source/INDEPENDENT_SOURCE_REVIEW.json")["sha256"],
 "SOURCE_BINDINGS_SHA":spec("current_source/INDEPENDENT_BINDINGS.json")["sha256"]}.items(): constants+=n+' = '+repr(v)+'\n'
constants+='FIRST38_ORIGINAL_FILES = '+repr(first_original)+'\n\n\n'
start=controller.index("sys.dont_write_bytecode = True");end=controller.index("def need(",start)
change("exact new target/task/scope/runtime and admitted First38 constants",controller[start:end],constants)
change("module purpose",'"""One new FiveNine eighth-column target; accepted38 are restored strictly as original data."""',
 '"""One new FirstNinth target; exact original38 plus admitted First38 are readonly input data."""')
start=controller.index("def load_original37(");end=controller.index("def preflight(",start)
change("original38 authority layer and actual archive admission",controller[start:end],(BASE/"authority_functions.txt").read_text().rstrip()+"\n\n\n")
start=controller.index('    required = set(CODE) |');end=controller.index('    need(required.issubset(files)',start)
required='''    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS39_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "current_source/INDEPENDENT_SOURCE_REVIEW.json", "current_source/INDEPENDENT_BINDINGS.json",
        "current_source/PUBLIC_API.json", "current_source/EXACT_SOURCE_CLOSURE.json",
        "BASELINE_PRESERVATION.json", "FIRST38_ACCEPTED_COMPONENT.json",
        "first38_admission/ROOT_ACCEPTANCE.json", "original38/gate_pins.json"}
'''
change("required operative authorities",controller[start:end],required)
change("exact nested original controller identities",
'''         and files["original37/run_gate.py"] == ORIGINAL37_CONTROLLER_SHA
         and files["original37/original36/run_gate.py"] == ORIGINAL36_CONTROLLER_SHA
         and files["original37/original36/original35/run_gate.py"] == ORIGINAL35_CONTROLLER_SHA,''',
'''         and files["original38/run_gate.py"] == ORIGINAL38_CONTROLLER_SHA
         and files["original38/original37/run_gate.py"] == ORIGINAL37_CONTROLLER_SHA
         and files["original38/original37/original36/run_gate.py"] == ORIGINAL36_CONTROLLER_SHA
         and files["original38/original37/original36/original35/run_gate.py"] == ORIGINAL35_CONTROLLER_SHA,''')
change("current independent control status",
'''    need(review.get("schema") == 1 and review.get("status") ==
         "PASS_FIVE_NINE_EIGHTH_FIRST38_SOURCE_CONTROL_REVIEW_INACTIVE"''',
'''    need(review.get("schema") == 1 and review.get("status") ==
         "PASS_FIVE_NINE_FIRST_NINTH39_SOURCE_CONTROL_REVIEW_INACTIVE"''')
change("current input handoff approval",'and review.get("approved_input_handoff_sha256") == files["INPUTS38_HANDOFF.json"]',
 'and review.get("approved_input_handoff_sha256") == files["INPUTS39_HANDOFF.json"]')
change("operative current closure count",'"sha256": files["accepted_imports.json"], "expected_import_count": 38},',
 '"sha256": files["accepted_imports.json"], "expected_import_count": 39},')
change("genuine new task fence snapshot",'claim.get("fence") == 4','claim.get("fence") == 1')
change("genuine new operative task fence",'pins.get("native_task_fence") == 4','pins.get("native_task_fence") == 1')
change("new sole accepted direct dependency",'target["source_imports"] == [SEVENTH]','target["source_imports"] == [FIRST38]')
start=controller.index('    source_review = read_json(packet / "source_reviews/');end=controller.index('\n\n\ndef restore_and_bind38(',start)
change("genuine current source review schema and exact151 full audit",controller[start:end],(BASE/"source_validation.txt").read_text().rstrip())
start=controller.index("def restore_and_bind38(");end=controller.index("def main():",start)
change("reuse unchanged38 restoration then exact readonly39 copies",controller[start:end],(BASE/"restoration_function.txt").read_text().rstrip()+"\n\n\n")
change("additional disjoint preserved38 root",
'''    original37_root = import_root.with_name(import_root.name + "-original37")
    roots = (work, import_root, original37_root, original36_root, old_import_root, cache_root, packet, runtime_root)''',
'''    original37_root = import_root.with_name(import_root.name + "-original37")
    original38_root = import_root.with_name(import_root.name + "-original38")
    roots = (work, import_root, original38_root, original37_root, original36_root, old_import_root, cache_root, packet, runtime_root)''')
change("initialize additional preserved38 snapshot","    original37_snapshot = None\n","    original37_snapshot = None\n    original38_snapshot = None\n")
change("whole original38 status must affect success",
'''        result["original37_objects"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed", "count": len(original37_snapshot)}
        if (result["restored_objects"]["status"] != "passed"''',
'''        result["original37_objects"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed", "count": len(original37_snapshot)}
        result["original38_objects"] = {"status": "passed" if restore.verify_unchanged(original38_root, original38_snapshot) else "failed", "count": len(original38_snapshot)}
        if (result["restored_objects"]["status"] != "passed"''')
change("preserved38 failure propagation",'or result["original37_objects"]["status"] != "passed"):',
 'or result["original37_objects"]["status"] != "passed"\n                or result["original38_objects"]["status"] != "passed"):')
change("current39 restoration call",
'''        snapshot, plan, intake, original37_snapshot, original36_snapshot, old_snapshot = restore_and_bind38(
            packet, cache_root, import_root, original37_root, original36_root, old_import_root, evidence_root,''',
'''        snapshot, plan, intake, original38_snapshot, original37_snapshot, original36_snapshot, old_snapshot = restore_and_bind39(
            packet, cache_root, import_root, original38_root, original37_root, original36_root, old_import_root, evidence_root,''')
change("receipt preserves additional original38 root and zero replay",
'''                      accepted_import_count=len(plan), original35_count=35, original36_count=36, original37_count=37,
                      accepted91_count=0, accepted_middle_count=1, accepted_five_nine_count=1, accepted_seventh_count=1,''',
'''                      accepted_import_count=len(plan), original35_count=35, original36_count=36, original37_count=37,
                      original38_count=38, accepted_first38_count=1,
                      original38_import_root=str(original38_root), original38_import_snapshot=original38_snapshot,
                      old_first38_source_compilations=0, old_first38_replays=0,
                      first38_root_acceptance_commit=FIRST38_ADMISSION_COMMIT,
                      first38_root_acceptance_sha256=FIRST38_ADMISSION_SHA,
                      first38_retained_missing_evidence=handoff["retained_missing_evidence"],
                      accepted91_count=0, accepted_middle_count=1, accepted_five_nine_count=1, accepted_seventh_count=1,''')
change("exact new acceptance scope",'"Only the one new FiveNine eighth-column full19/16 endpoint; original35, accepted Middle, FiveNine and Seventh objects are unchanged inputs, with no old proof execution, canonical ledger/key or main publication."',
 '"Only the one new FirstNinth full19/16 correlated endpoint; original38 and the archive-admitted First38 object remain unchanged inputs. Missing First38 console/original metadata remain explicitly unrecovered. No old proof execution, canonical ledger/key or main publication."')
change("failure receipt preserves complete original38 status",
'''                record["failure_original37_modes"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed"}''',
'''                record["failure_original37_modes"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed"}
                record["failure_original38_modes"] = {"status": "passed" if restore.verify_unchanged(original38_root, original38_snapshot) else "failed"}''')
ast.parse(controller)
trial=controller
for entry in reversed(deltas):
    assert trial.count(entry["after"])==entry["occurrences"],entry["label"]
    trial=trial.replace(entry["after"],entry["before"])
assert trial==old_controller
native_start=old_controller.index("        def stage(");native_end=old_controller.index('        need(len(record["targets"])',native_start)
native=old_controller[native_start:native_end]
assert len(native.encode())==3921 and sha(native.encode())=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"
assert native in controller
write("run_gate.py",controller)
write("CONTROLLER_DELTA.json",{"schema":1,"baseline":spec("original38/run_gate.py"),"current":spec("run_gate.py"),
 "groups":deltas,"group_count":len(deltas),"complete_forward_and_inverse":True,
 "native_stage_body":{"bytes":3921,"sha256":sha(native.encode()),"unchanged":True},"project_code_executed":False})
workflow=text("original38/WORKFLOW.yml");old_workflow=workflow;wd=[]
def wc(label,before,after,count=None):
    global workflow
    actual=workflow.count(before)
    assert actual==(count if count is not None else actual) and actual>0,(label,actual,count)
    workflow=workflow.replace(before,after);wd.append({"label":label,"before":before,"after":after,"occurrences":actual})
wc("unique route/name/group/packet/live path","f86-five-nine-eighth-first-simp-repair-native","f86-five-nine-first-ninth-correlated-native")
wc("distinct output and evidence carrier names","r64-five-nine-eighth-first","r64-five-nine-first-ninth")
wc("owned packet environment name","P196_FIVE_NINE_EIGHTH_PACKET","P196_FIRST_NINTH_PACKET")
wc("new schema","p196-r64-five-nine-eighth-native-v1","p196-r64-firstninth-native-v1")
wc("new bootstrap count label","thirty-eight-input","thirty-nine-input")
wc("new disabled gate label","Disabled or mismatched FiveNine38 gate","Disabled or mismatched FirstNinth39 gate")
wc("new target projection and artifact object","OuterElevenFiveNineEighthFirstSupport","OuterElevenFiveNineNinthFirstSupport")
wc("new source projection size",'"bytes":20353','"bytes":24542')
wc("new source projection hash",admission["source"]["sha256"],review["source"]["sha256"])
wc("new full audit projection size",'"bytes":2197','"bytes":4656')
wc("new full audit projection hash",admission["audit"]["sha256"],review["audit"]["sha256"])
old_code_tuple="('run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original37/run_gate.py','original37/original36/run_gate.py','original37/original36/original35/run_gate.py')"
wc("parse exact original38 plus unchanged three old validators",old_code_tuple,"("+",".join(repr(n) for n in code_paths)+")")
match=re.search(r'          preserved_input_objects=set\(\[.*\]\)',workflow);assert match
object_paths=sorted(p.relative_to(PACKET).as_posix() for p in PACKET.rglob("*.olean") if p.is_file())
preserved=["r64-five-nine-first-ninth-bootstrap/"+p for p in object_paths];assert len(preserved)==3
wc("retain exact three authenticated historical raw objects",match.group(0),"          preserved_input_objects=set("+j(preserved)+")",1)
wc("unique output artifact name","name: f86-five-nine-eighth-first-simp-repair-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}",
 "name: f86-five-nine-first-ninth-correlated-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}")
trial=workflow
for entry in reversed(wd):
    assert trial.count(entry["after"])==entry["occurrences"],entry["label"]
    trial=trial.replace(entry["after"],entry["before"])
assert trial==old_workflow
write("WORKFLOW.yml",workflow)
write("WORKFLOW_DELTA.json",{"schema":1,"baseline":spec("original38/WORKFLOW.yml"),"current":spec("WORKFLOW.yml"),
 "groups":wd,"group_count":len(wd),"complete_forward_and_inverse":True,
 "outer_minutes":150,"native_process_limits_unchanged":True,"post_seal_projection_rule_unchanged":True,
 "nine_projected_files":True,"accepted_input_proof_stages":0})
write("INTAKE39_INTERFACE.json",{"schema":1,"status":"SOURCE_ONLY_CURRENT39_RESTORATION_DESIGN","scope":SCOPE,
 "original38":{"packet":"original38","controller":spec("original38/run_gate.py"),"preserved_bodies":1053,
  "providers_and_all38_rows_value_identical":True,"metadata_entry":"load_original37; validate_accepted38",
  "restoration_entry":"restore_and_bind38","native_main_called":False,"historical_enabled_true_is_not_current_activation":True},
 "new_first38":{"component":"FIRST38_ACCEPTED_COMPONENT.json","root_admission":ADMISSION,
  "source_object_transport":"copy_exact from frozen genuine raw originals; no original First38 provider request",
  "original_mode":420,"current_readonly_mode":292,"trace":None,"canonical_replay_key":None,
  "qualifications":admission["retained_missing_evidence"]},
 "whole_root_postchecks":[39,38,37,36,35],"all_statuses_feed_overall_failure":True,
 "runtime_entries":5151,"new_native_sequence":["compile","official_replay","imported_audit"],
 "old_proof_stages":0,"provider_actions_during_preparation":0})
write("READINESS.json",{"schema":1,"enabled":False,"source_review":"PASS_UNCOMPILED","source_commit":SOURCE_COMMIT,
 "source_review_commit":SOURCE_REVIEW,"first38_admission":"ACCEPTED_ORIGINAL_NATIVE_THEOREM_FROM_SEALED_ARCHIVE",
 "first38_admission_commit":ADMISSION,"source_review_historical_pending_preserved":True,
 "current39_restoration":"PENDING","independent_control_review":"PENDING","native_acceptance":None,"root_only_finalizer":True,
 "metadata_check":{"author_invocations":0,"disabled_expected_exit":2,"required_enabled_workflow_bootstrap_preflight":True}})
write("INDEPENDENT_CONTROL_REVIEW.json",{"schema":1,"status":"PENDING_INDEPENDENT_CONTROL_REVIEW",
 "candidate_not_approved":True,"author":"/root/uniform_gluing","required_status":REQUIRED_STATUS,"scope":SCOPE,"native_execution_authorized":False})
write("CODE_REUSE.json",{"schema":1,"author":"/root/uniform_gluing",
 "source_author_role":"Current FirstNinth source authored by this agent; independently reviewed by root at0c3199.",
 "control_author_role":"New39 controls authored by this agent. Historical38 control and recovery roles are disclosed; no current independent control approval is claimed.",
 "genuine_source_review":SOURCE_REVIEW,"genuine_first38_admission":ADMISSION,
 "unchanged_helpers":{n:spec(n) for n in ("runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py")},
 "unchanged_runtime":spec("runtime_manifest.json"),"unchanged_native_body":{"bytes":3921,"sha256":sha(native.encode())},
 "changes":"Current source/type/schema/route, original38 metadata validator reuse, explicit First38 archive admission, exact current39 data copies and additional original38 postcheck. No resource or native-stage change.",
 "author_actions":{"controller":0,"helper":0,"Lean":0,"checker":0,"model":0,"provider":0,"artifact":0,"old_replay":0,"ref":0}})
(BASE/"BUILD_CORE_RESULT.json").write_text(json.dumps({"status":"STATIC_CORE_CONSTRUCTION_COMPLETE",
 "controller_groups":len(deltas),"workflow_groups":len(wd),"controller":spec("run_gate.py"),"workflow":spec("WORKFLOW.yml"),
 "accepted39":spec("accepted_imports.json"),"scope":SCOPE,"source_review":SOURCE_REVIEW,"root_admission":ADMISSION,
 "native_body_sha256":sha(native.encode()),"project_code_executed":False},indent=2)+"\n")
print((BASE/"BUILD_CORE_RESULT.json").read_text())

