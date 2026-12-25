#!/usr/bin/env python3
"""Independent Completion21 data-only binding and rejection fixtures."""
import ast,copy,hashlib,importlib.util,json,os,pathlib,socket,subprocess,sys,urllib.request
sys.dont_write_bytecode=True
ROOT=pathlib.Path("/tmp/p196_completion21_checkout")
OUT=pathlib.Path("/tmp/p196_completion21_peer_review_4df4a124")
PREFIX=pathlib.Path("research/checkpoints/ffba-left-tail-verified52")
PACKET=ROOT/PREFIX/"completion21-hosted-20261224"
SOURCE=ROOT/PREFIX/"completion21-source-20261224"
INTAKE=ROOT/PREFIX/"accepted321-intake-controls-20261224"
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def save(name,data):
 p=OUT/name;p.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n");return sha(p.read_bytes())
blocked_calls=[]
def prohibited(*a,**kw):
 blocked_calls.append({"argument_count":len(a),"keyword_names":sorted(kw)})
 raise AssertionError("Independent static review forbids subprocess, network, intake and proof calls")
for key in ["Popen","run","call","check_call","check_output"]:
 setattr(subprocess,key,prohibited)
for key in ["system","popen"]:
 setattr(os,key,prohibited)
socket.socket=socket.create_connection=urllib.request.urlopen=prohibited
e=json.loads((OUT/"actual_git_tree_evidence.json").read_bytes())
source_commit=json.loads((OUT/"actual_source_commit.json").read_bytes())
assert e["candidate"]["sha"]=="4df4a1241d00b80a45170121536d0d15005a3d4b"
assert e["candidate"]["commit"]["tree"]["sha"]==e["root"]["sha"]=="ea4d5b6a66cb1d4fc4af88dd9c09fd8e4124b482"
assert [p["sha"] for p in e["candidate"]["parents"]]==["4fd75f63073c6c05d5c21f476bbfd037f7f79572"]
def child(tree,name):
 assert tree["truncated"] is False
 row=next(r for r in tree["tree"] if r["path"]==name)
 assert row["type"]=="tree"
 return row["sha"]
assert child(e["root"],"research")==e["research"]["sha"]
assert child(e["research"],"checkpoints")==e["checkpoints"]["sha"]
assert child(e["checkpoints"],"ffba-left-tail-verified52")==e["archive"]["sha"]
assert child(e["root"],".github")==e["github"]["sha"]
subnames={"intake":"accepted321-intake-controls-20261224","controls":"completion21-hosted-20261224",
 "sources":"completion21-source-20261224","downloader":"accepted222-artifact-inventory-preparation-20261224"}
blobs={}
for key,name in subnames.items():
 t=e["subtrees"][key]
 assert t["sha"]==child(e["archive"],name) and t["truncated"] is False
 for r in t["tree"]:
  if r["type"]=="blob":
   blobs[(PREFIX/name/r["path"]).as_posix()]=r
wfpath=".github/workflows/ffba-completion21.yml"
wfrow=next(r for r in e["github"]["tree"] if r["path"]=="workflows/ffba-completion21.yml")
assert wfrow["type"]=="blob"
blobs[wfpath]=wfrow
assert len(blobs)==271
control=json.loads((PACKET/"control_manifest.json").read_bytes())
pinned_rows=control["files"]
assert len(pinned_rows)==len({r["path"] for r in pinned_rows})==266
pinned_names={r["path"] for r in pinned_rows}
actual=[]
for path,r in sorted(blobs.items()):
 data=(ROOT/path).read_bytes()
 assert blob(data)==r["sha"] and len(data)==r["size"],path
 actual.append({"path":path,"sha256":sha(data),"bytes":len(data),"git_blob_sha":r["sha"],
  "mode":r["mode"],"pinned_input":path in pinned_names})
by_path={r["path"]:r for r in actual}
for r in pinned_rows:
 assert r["sha256"]==by_path[r["path"]]["sha256"] and r["bytes"]==by_path[r["path"]]["bytes"]
expected_changes={str(PREFIX/subnames["controls"]/r["path"]) for r in e["subtrees"]["controls"]["tree"] if r["type"]=="blob"}|{wfpath}
assert {r["filename"] for r in e["candidate"]["files"]}==expected_changes
assert all(r["status"]=="added" and r["sha"]==by_path[r["filename"]]["git_blob_sha"] for r in e["candidate"]["files"])
binding=json.loads((PACKET/"source_tree_binding.json").read_bytes())
assert source_commit["sha"]==binding["source_commit"]
assert source_commit["commit"]["tree"]["sha"]==binding["actual_tree"]=="6953ba2fcf0877a0b65f4c033b3af46681d102c4"
assert [r["sha"] for r in source_commit["parents"]]==[binding["sole_parent"]]
source_names={r["path"] for r in binding["actual_tree_file_readbacks"]}
assert len(source_names)==110 and {r["filename"] for r in source_commit["files"]}==source_names
for r in source_commit["files"]:
 assert r["sha"]==by_path[r["filename"]]["git_blob_sha"]
for r in binding["actual_tree_file_readbacks"]:
 observed=by_path[r["path"]]
 assert (r["source_sha256"],r["utf8_bytes"],r["git_blob_sha"])==(observed["sha256"],observed["bytes"],observed["git_blob_sha"])
tree_report={"schema":"p196-completion21-independent-current-tree-binding/v1",
 "status":"PASS_CURRENT_IMMUTABLE_TREE_AND_NATIVE_BYTES",
 "candidate_commit":e["candidate"]["sha"],"actual_tree":e["root"]["sha"],
 "sole_parent":source_commit["sha"],"source_tree":source_commit["commit"]["tree"]["sha"],
 "pinned_inputs":266,"all_actual_files_bound":271,"source_files":110,"intake_files":149,
 "actual_control_files_including_workflow":11,"downloader_files":1,"branch_updated":False,
 "actual_files":actual,"proof_calls":0,"artifact_downloads":0,"prepare_calls":0,"read_intake_calls":0}
save("actual_tree_binding.json",tree_report)
spec=importlib.util.spec_from_file_location("p196_completion21_peer_negative",PACKET/"completion21_runner.py")
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.prepare=m.read_plan=m.gate_targets=prohibited
m.intake_adapter.prepare=m.intake_adapter.read_intake=prohibited
for obj in [m.helpers,m.original,m.intake_adapter.base311]:
 for name in ["restore","prepare","read_plan","gate_targets","read_intake","main","run_process"]:
  if hasattr(obj,name):setattr(obj,name,prohibited)
manifest=json.loads((SOURCE/"manifest.json").read_bytes())
registry=json.loads((SOURCE/"registry.json").read_bytes())
accepted=json.loads((INTAKE/"accepted321_core.json").read_bytes())["pairs"]
assert m.target_rows(manifest,registry,accepted)==manifest["targets"]
parser=m.load_python(INTAKE/m.intake_adapter.PARSER_RELATIVE,m.PARSER_SHA,"p196_completion21_peer_parser")
fixture_results=[]
def expect_rejected(name,mutate=None,custom=None):
 t,r,a=copy.deepcopy(manifest),copy.deepcopy(registry),copy.deepcopy(accepted)
 if mutate:mutate(t,r,a)
 try:
  if custom:custom()
  else:m.target_rows(t,r,a)
 except (ValueError,AssertionError,KeyError) as ex:
  fixture_results.append({"name":name,"status":"REJECTED_AS_REQUIRED","exception":type(ex).__name__,"message":str(ex)})
 else:
  raise AssertionError("Negative fixture unexpectedly accepted: "+name)
def change_row(key,value):
 return lambda t,r,a:t["targets"][0].__setitem__(key,value)
expect_rejected("source_hash_change",change_row("source_sha256","0"*64))
expect_rejected("source_byte_count_change",change_row("source_utf8_bytes",manifest["targets"][0]["source_utf8_bytes"]+1))
expect_rejected("endpoint_change",lambda t,r,a:t["targets"][0]["endpoints"].__setitem__(0,"UniformCapLeftTailDynamics.Unreviewed"))
expect_rejected("source_import_removed",lambda t,r,a:t["targets"][0]["imports"].pop())
expect_rejected("forward_target_import",lambda t,r,a:t["targets"][0]["imports"].append(t["targets"][-1]["module"]))
expect_rejected("extra_unreviewed_provenance",lambda t,r,a:t["targets"][0]["provenance"].__setitem__("unreviewed_extension",True))
expect_rejected("original_failure_receipt_changed",lambda t,r,a:t["targets"][0]["provenance"].__setitem__("actual_builder_receipt_sha256","0"*64))
expect_rejected("source_path_traversal",change_row("source_path","../unreviewed.lean"))
expect_rejected("output_source_path_alias",change_row("target_source_path","P196/Other.lean"))
expect_rejected("invalid_module_name",change_row("module","P196.Invalid/Module"))
def duplicate(t,r,a):t["targets"][1]["module"]=t["targets"][0]["module"]
expect_rejected("duplicate_new_module",duplicate)
def reorder(t,r,a):t["targets"][0],t["targets"][-1]=t["targets"][-1],t["targets"][0]
expect_rejected("new_dependency_order_change",reorder)
def select_accepted(t,r,a):
 t["targets"][0]["module"]=a[0]["module"]
 t["targets"][0]["target_source_path"]=a[0]["module"].replace(".","/")+".lean"
 t["targets"][0]["source_path"]="source_text/"+t["targets"][0]["target_source_path"]+".txt"
expect_rejected("accepted_module_selected_as_new",select_accepted)
expect_rejected("accepted_direct_object_pin_change",lambda t,r,a:t["accepted_direct_dependencies"][0].__setitem__("object_sha256","0"*64))
def acceptedpin(t,r,a):
 name=t["accepted_direct_dependencies"][0]["module"]
 next(x for x in a if x["module"]==name)["source_sha256"]="0"*64
expect_rejected("accepted_core_direct_source_pin_change",acceptedpin)
expect_rejected("accepted_core_duplicate_module",lambda t,r,a:a.__setitem__(1,copy.deepcopy(a[0])))
expect_rejected("new_count_change",lambda t,r,a:t.__setitem__("new_module_count",25))
expect_rejected("old_whole_gate_promoted",lambda t,r,a:t["accepted_context"]["completion20"].__setitem__("whole_original_gate_passed",True))
expect_rejected("scope_promoted_to_return_witness",lambda t,r,a:t["scope"].__setitem__("scalar_counterexample_endpoint_is_not_a_return_witness",False))
expect_rejected("registry_extra_group",lambda t,r,a:r.__setitem__("Unreviewed",{}))
expect_rejected("registry_module_order_change",lambda t,r,a:r["Completion21"]["modules"].reverse())
expect_rejected("registry_duplicate_endpoint",lambda t,r,a:r["Completion21"]["endpoints"].__setitem__(1,r["Completion21"]["endpoints"][0]))
expect_rejected("registry_endpoint_owner_change",lambda t,r,a:r["Completion21"]["endpoint_modules"].__setitem__(r["Completion21"]["endpoints"][0],t["targets"][-1]["module"]))
raw=(SOURCE/manifest["targets"][0]["source_path"]).read_bytes()
expect_rejected("actual_undeclared_source_import",custom=lambda:m.validate_imports(parser,b"import P196.Undeclared\n"+raw,manifest["targets"][0]["imports"],new=True))
expect_rejected("actual_banned_source_token",custom=lambda:m.validate_imports(parser,raw+b"\ntheorem rejected_fixture : True := by sorry\n",manifest["targets"][0]["imports"],new=True))
tampered=OUT/"fixture_tampered_source.lean.txt";tampered.write_bytes(raw+b"\n")
expect_rejected("hash_mismatched_source_file",custom=lambda:m.pinned(tampered,manifest["targets"][0]["source_sha256"]))
baseline=(PACKET/"baseline_completion13_runner.py").read_bytes()
current=(PACKET/"completion21_runner.py").read_bytes()
old={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
new={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(current).body if isinstance(n,ast.FunctionDef)}
assert set(old)==set(new)
same=["gate_targets","read_plan","main"]
assert all(old[k]==new[k] for k in same)
plan=m.plan_binding(pathlib.Path("/tmp/p196_completion21_not_created"))
assert plan["accepted_source_compilations"]==plan["accepted_object_replays"]==0 and plan["accepted_to_restore"]==[]
assert not pathlib.Path("/tmp/p196_completion21_not_created").exists()
assert not blocked_calls
report={"schema":"p196-completion21-independent-negative-fixtures/v1","status":"PASS_DATA_ONLY",
 "native_execution_kind":"LOCAL_EXEC_COMMAND_PYTHON_DATA_VALIDATION",
 "candidate_commit":e["candidate"]["sha"],"controller_sha256":sha(current),
 "positive_control":{"accepted_pairs":321,"new_modules":24,"endpoint_audits":54},
 "negative_fixtures":fixture_results,"negative_fixture_count":len(fixture_results),
 "gate_read_plan_main_ast_identical":{k:sha(new[k].encode()) for k in same},
 "file_mutation_scope":"Only a .lean.txt deliberate hash-mismatch fixture in this review directory; no frozen input changed",
 "process_network_intake_and_gate_calls_blocked":True,"blocked_call_attempts":len(blocked_calls),
 "proof_compiler_calls":0,"official_checker_calls":0,"artifact_downloads":0,"prepare_calls":0,
 "read_intake_calls":0,"numeric_or_cap_queries":0,"accepted_object_reads_or_writes":0,
 "plan_directory_created":False,"p196_decided":False}
save("negative_fixtures.json",report)
snapshot=json.loads((OUT/"local_static_validation_original.json").read_bytes())
assert snapshot["status"]=="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
context={"schema":"p196-completion21-independent-native-execution-context/v1",
 "actual_execution":"LOCAL_EXEC_COMMAND_PYTHON_STATIC_VALIDATION_NOT_GITHUB_ACTIONS",
 "validator_original_report_sha256":sha((OUT/"local_static_validation_original.json").read_bytes()),
 "original_report_execution_kind_is_template_label":"HOSTED_PYTHON_STATIC_VALIDATION",
 "actual_validator_command":["python",str(PACKET/"validate_static.py"),"--checkout",str(ROOT),"--output",str(OUT/"local_static_validation_original.json")],
 "validator_exit_code":0,"exec_output_chunk":"d9d20c",
 "independent_data_script_sha256":sha(pathlib.Path(__file__).read_bytes()),
 "actual_tree_binding_sha256":sha((OUT/"actual_tree_binding.json").read_bytes()),
 "negative_fixtures_sha256":sha((OUT/"negative_fixtures.json").read_bytes()),
 "hosted_job_executed":False,"proof_execution":False,"object_intake_or_restoration_executed":False,
 "frozen_sources_changed":False,"candidate_activated_by_reviewer":False,"new_mathematical_credit":False}
save("local_execution_context.json",context)
print(json.dumps({"status":"PASS_DATA_ONLY_AND_ACTUAL_TREE_BOUND","actual_files":271,"pinned_inputs":266,
 "negative_fixtures":len(fixture_results),"blocked_call_attempts":len(blocked_calls),
 "report_directory":str(OUT),"proof_calls":0}))

