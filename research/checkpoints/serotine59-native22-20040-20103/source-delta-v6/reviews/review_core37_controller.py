"""Independent source/controller review. No native gate or archive restoration."""
from pathlib import Path, PurePosixPath
import ast, hashlib, importlib.util, json, re, sys, tarfile
import yaml
sys.dont_write_bytecode=True
ROOT=Path("/workspace/scratch/e7d374d77b0e")
W=ROOT/"work59";P=W/"core37_ci";D=W/"core37_delivery"
checks=[];pins={}
def sha(b):return hashlib.sha256(b).hexdigest()
def ck(n,v):checks.append({"check":n,"pass":bool(v)})
def rd(path,pin=None):
 b=path.read_bytes();pins[str(path.relative_to(ROOT))]={"bytes":len(b),"sha256":sha(b)}
 if pin:ck("pin:"+str(path.relative_to(ROOT)),sha(b)==pin)
 return b
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec)
 sys.modules[name]=m;spec.loader.exec_module(m);return m
archive=rd(D/"original_core37_ci.tar.gz","04957047ba497f705fa406338c18026e1b54fc845d9f31ced77c61d6de1c92a0")
workflow=rd(D/"original_core37_standalone.yml","b25a9e842a97d95e107332758d436fb3eda75b19aa20d9b9912f0c83ecd46697").decode()
runner=rd(P/"programs/run_original_core37_ci.py","f03d24cc0e5eeca67b199de227bf1cd300eabdaac72478a1d91bb6c844827514").decode()
helper=rd(P/"programs/continuation_inputs.py","c457f8e8ade39d7d8b1bf011634d1158f9dafd2c8d8fe169ff8c6c4c6239337c").decode()
accepted_helper=rd(P/"programs/accepted_bindings37.py","5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6").decode()
intake=json.loads(rd(P/"intake.json","ebbe6d52172d68fc5d50c03fab25302f3558c6128a5618c70f20086d0cd00779"))
contents=json.loads(rd(P/"CONTENTS.json","83359fb04fde2378175aa2e248fac68002dede83e22e4297d27fa74ac9101711"))
source=rd(P/intake["source"]["path"],"9bef19e3e24bb56ea5495e529ad2eb1d2cde9c9c95efd369b2c5f3d7b0e2b358").decode()
oldrunner=rd(W/"original_bindings37_ci/programs/run_original_bindings37_ci.py","3c7383d24859cdc78ea511bb18b5aebc45a92980cd2a846b17015cdd732b58e6").decode()
oldhelper=rd(W/"original_bindings37_ci/programs/continuation_inputs.py","f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d").decode()
rd(W/"programs/run_local37_gate.py","c47f60797d5a38f6d8a8307e3e90f29b0279625b5d5ae5ff11da01db4d5b54f3")
helper_test=json.loads(rd(W/"reviews/core37_accepted_bindings_helper_review.json"))
rd(W/"reviews/review_core37_accepted_bindings_helper.py")
ck("archive_workflow_sizes",len(archive)==63802 and len(workflow.encode())==19968)
with tarfile.open(D/"original_core37_ci.tar.gz","r:gz") as t:
 members=t.getmembers();names=[m.name for m in members];rows=contents["files"]
 inventory={x["path"]:x for x in rows}
 ck("exact_15_archive_members",len(names)==len(set(names))==15 and len(inventory)==len(rows)==14 and set(names)==set(inventory)|{"CONTENTS.json"})
 for m in members:
  p=PurePosixPath(m.name)
  ck("safe_member:"+m.name,m.isfile() and bool(p.parts) and not p.is_absolute() and ".." not in p.parts and p.as_posix()==m.name)
  raw=t.extractfile(m).read()
  ck("member_equals_frozen_tree:"+m.name,raw==(P/m.name).read_bytes())
  if m.name!="CONTENTS.json":ck("member_pin:"+m.name,len(raw)==inventory[m.name]["bytes"] and sha(raw)==inventory[m.name]["sha256"])
trees=[ast.parse(x) for x in (runner,helper,accepted_helper,oldrunner,oldhelper)]
def functions(tree):return {n.name:ast.dump(n,include_attributes=False) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
oldfs,newfs=functions(trees[3]),functions(trees[0])
for n in oldfs:
 if n not in {"main","parse_axioms"}:ck("unchanged_runner_function:"+n,oldfs[n]==newfs[n])
ck("unchanged_transport_functions",functions(trees[1])==functions(trees[4]))
normalized=helper.replace("checks for OriginalCore37.","checks for OriginalBindings37.").replace("ebbe6d52172d68fc5d50c03fab25302f3558c6128a5618c70f20086d0cd00779","e0f332ec30d9196595e82310b06eb1ce9f21fdb9a3694b452bfeca6254acf7fa")
ck("transport_only_docstring_and_intake_pin_changed",normalized==oldhelper)
marker="        env = tool_environment(lean_root, envroot)\n"
tail=runner[runner.index(marker):]
ck("entire_native_and_failure_tail_byte_identical",tail==oldrunner[oldrunner.index(marker):])
inputs=load("continuation_inputs",P/"programs/continuation_inputs.py")
accepted=load("accepted_bindings37",P/"programs/accepted_bindings37.py")
gate=load("core37_review_target",P/"programs/run_original_core37_ci.py")
loaded,recipe=inputs.load_intake()
eps=intake["endpoints"]
ck("loaded_intake_exact",loaded==intake)
ck("39_global_modules_102_files_24_old_keys",len(recipe["modules"])==39 and len(recipe["files"])==102 and sum("accepted_replay_key" in x for x in recipe["modules"])==24)
ck("exact_new_target",gate.MOD==intake["module"]=="P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalCore37" and gate.PIN==intake["source"]["sha256"] and gate.ENDPOINT_COUNT==3)
ck("exact_endpoint_sequence",len(eps)==len(set(eps))==3 and sha(json.dumps(eps,separators=(",",":")).encode())==gate.ENDPOINTS_PIN==intake["endpoint_sequence_sha256"])
ck("declared_and_printed_endpoints",gate.source_endpoints(source)==(eps,eps))
ck("missing_source_print_detected",gate.source_endpoints(source.replace("#print axioms original_hints_initial\n",""))!=(eps,eps))
ck("main_requires_both_lists","require(declared == eps and printed == eps," in runner)
ck("helper_in_input_identity", "'accepted_bindings37_helper_sha256': BINDINGS_HELPER_PIN" in runner and "'originalbindings37_package_sha256': accepted_bindings37.PACKAGE_SHA256" in runner and "'originalbindings37_receipt_sha256': accepted_bindings37.RECEIPT_SHA256" in runner and "'originalbindings37_object_sha256': accepted_bindings37.OBJECT_SHA256" in runner)
ck("helper_package_pins_at_boundaries","require(sha(bindings_helper) == BINDINGS_HELPER_PIN" in runner and "and sha(bindings_package) == accepted_bindings37.PACKAGE_SHA256" in runner)
ck("exact106_dependency_scope","require(len(dependencies) == 106" in runner)
ck("accepted111_restore_order",runner.index("local_source.write_bytes")<runner.index("accepted_bindings37.restore(")<runner.index("receipt['phase'] = 'target_preflight'"))
ck("accepted111_evidence_preserved","prerequisite_pins.update(accepted111['evidence_pins'])" in runner)
ck("helper_prior_functional_controls_pinned",helper_test["helper_sha256"]==sha(accepted_helper.encode()) and helper_test["archive_sha256"]==accepted.PACKAGE_SHA256 and helper_test["native_runs"]==0 and helper_test["disk_restorations"]==0 and len(helper_test["tests"])==3 and all(x["pass"] for x in helper_test["tests"]))
synthetic="\n".join("'"+e+"' depends on axioms: [propext, Quot.sound]" for e in eps)+"\n"
ck("synthetic_three_record_audit_parser",list(gate.parse_axioms(synthetic,eps))==eps)
negative_controls=[]
def reject(name,fn):
 try:fn()
 except (gate.GateFailure,RuntimeError) as e:
  ck(name,True);negative_controls.append({"test":name,"rejected":True,"message":str(e)})
 else:ck(name,False)
reject("duplicate_audit_record",lambda:gate.parse_axioms(synthetic.replace(eps[1],eps[0]),eps))
reject("missing_audit_record",lambda:gate.parse_axioms("\n".join(synthetic.splitlines()[:2]),eps))
reject("forbidden_axiom",lambda:gate.parse_axioms(synthetic.replace("Quot.sound","sorryAx",1),eps))
reject("unexpected_audit_output",lambda:gate.parse_axioms(synthetic+"warning: unexpected\n",eps))
reject("changed_object_boundary",lambda:gate.require_compiled_object("1"*64,"2"*64,"source_review"))
reject("old111_attempt_cannot_be_reused",lambda:gate.reuse_prefix(W/"accepted_originalbindings37_recovery/artifact/gate","irrelevant","4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"))
env=gate.tool_environment(Path("/review/official-runtime"),Path("/review/core37-first-root"))
ck("real_first_root_LEAN_PATH",env["LEAN_PATH"]=="/review/core37-first-root" and env["LEAN_SYSROOT"]=="/review/official-runtime")
ck("limits_preserved",gate.LIMITS==intake["limits"]=={"address_space_bytes":8589934592,"wall_seconds_per_stage":1200,"cpu_seconds_per_stage":1200,"threads":1,"cpu_affinity_count":1,"stack_bytes":67108864})
wf=yaml.safe_load(workflow);job=wf["jobs"]["originalcore37"];steps=job["steps"];we=job["env"]
ck("one_job_only",list(wf["jobs"])==["originalcore37"])
ck("read_only_workflow_permissions",wf["permissions"]=={"contents":"read","actions":"read"})
ck("fresh_single_target_concurrency",wf["concurrency"]=={"group":"p196-serotine59-native22-originalcore37-9bef19e3","cancel-in-progress":False})
newpaths=wf["on"]["push"]["paths"]
ck("exact_push_paths",newpaths==["research/checkpoints/serotine59-native22-20040-20103/original_core37_ci.tar.gz",".github/workflows/research-serotine59-native22-originalcore37.yml"])
for oldpath in [W/"original_bindings37_delivery/original_bindings37_standalone.yml",W/"portable_local37_standalone.yml"]:
 oldwf=yaml.safe_load(rd(oldpath).decode());oldon=oldwf.get("on",oldwf.get(True))
 ck("disjoint_push_paths:"+oldpath.name,set(newpaths).isdisjoint(oldon["push"]["paths"]))
ck("workflow_archive_pin",we["P196_ARCHIVE_SHA256"]==sha(archive) and int(we["P196_ARCHIVE_BYTES"])==len(archive) and int(we["P196_MEMBER_COUNT"])==15)
ck("workflow_intake_inventory_pin",we["P196_CONTENTS_SHA256"]==sha((P/"CONTENTS.json").read_bytes()))
ck("workflow_accepted111_package_pin",we["P196_BINDINGS37_PACKAGE_SHA256"]==accepted.PACKAGE_SHA256 and int(we["P196_BINDINGS37_PACKAGE_BYTES"])==accepted.PACKAGE_BYTES)
checkout=[x for x in steps if str(x.get("uses","")).startswith("actions/checkout@")][0]
ck("checkout_immutable_commit_no_credentials",checkout["with"]["ref"]=="$"+"{{ github.sha }}" and checkout["with"]["persist-credentials"] is False)
calls=re.findall(r'python3 -B "\$RUNNER_TEMP/([^"]+)"',workflow)
ck("only_restore_and_new_controller_invoked",calls==["p196-originalcore37-intake/programs/continuation_inputs.py","p196-originalcore37-intake/programs/run_original_core37_ci.py"])
ck("reuse_actual_checker_without_build","--reuse-prerequisite-checker" in workflow and "--checker \"$RUNNER_TEMP/p196-originalcore37-output/gate/checker_reuse/lean4checker\"" in workflow and "lake build" not in workflow and "prepare_ci_tools.py" not in workflow)
ck("official_release_is_pinned","6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" in workflow and "343842845" in workflow and "--proto '=https'" in workflow)
ck("new_prefix_reuse_path","--reuse-from \"$RUNNER_TEMP/p196-originalcore37-reuse/gate\"" in workflow)
ck("secure_archive_extraction","not member.isfile()" in workflow and "name.is_absolute()" in workflow and "'..' in name.parts" in workflow and "name.as_posix()!=member.name" in workflow and "len(names)!=len(set(names))" in workflow and "with dest.open('xb')" in workflow and "extractall(" not in workflow)
ck("no_secret_prints","set -x" not in workflow and "print(os.environ" not in workflow and "env |" not in workflow)
ck("redirect_strips_auth","redirected.remove_header('Authorization')" in workflow and "Non-HTTPS redirect refused" in workflow)
code_blocks=[]
for step in steps:
 for match in re.finditer(r"python3 - <<'([A-Z]+)'\n(.*?)^\1$",step.get("run",""),re.M|re.S):
  ast.parse(match[2]);code_blocks.append(sha(match[2].encode()))
ck("all_five_embedded_python_blocks_parse",len(code_blocks)==5)
uploads=[x for x in steps if str(x.get("uses","")).startswith("actions/upload-artifact@")]
ck("always_upload_evidence",len(uploads)==1 and uploads[0]["if"]=="always()" and uploads[0]["with"]["include-hidden-files"] is True)
upl=uploads[0]["with"]["path"]
for suffix in ["gate/receipt.json","gate/.runner.lock","gate/*.log","gate/ImportedAudit.lean","gate/prerequisite/","gate/checker_reuse/","restoration-evidence/","gate/lean_env/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103OriginalCore37.lean","gate/lean_env/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103OriginalCore37.olean","OriginalBindings37_PACKAGE.json"]:
 ck("retained_output:"+suffix,"p196-originalcore37-output/"+suffix in upl)
ck("no_full_import_tree_artifact","accepted-imports" not in upl and "gate/lean_env/\n" not in upl)
fails=[x for x in checks if not x["pass"]]
report={
"schema":"p196-r59-core37-independent-controller-review-v1",
"status":"SOURCE_CONTROLLER_REVIEW_PASS_NATIVE_PENDING" if not fails else "SOURCE_CONTROLLER_REVIEW_FAILED",
"review_script_sha256":sha(Path(__file__).read_bytes()),"inputs":pins,
"checks_total":len(checks),"checks_passed":len(checks)-len(fails),"failures":fails,
"target":{"module":gate.MOD,"source_sha256":gate.PIN,"endpoints":eps,"endpoint_sequence_sha256":gate.ENDPOINTS_PIN},
"native_tail_comparison":{"start":"env = tool_environment(lean_root, envroot)","end":"end of file","bytes":len(tail.encode()),"sha256":sha(tail.encode()),"byte_identical_to_accepted111":tail==oldrunner[oldrunner.index(marker):]},
"prerequisite_preservation":{
"actual111_package_sha256":accepted.PACKAGE_SHA256,"actual111_receipt_sha256":accepted.RECEIPT_SHA256,"actual111_source_sha256":accepted.SOURCE_SHA256,"actual111_object_sha256":accepted.OBJECT_SHA256,
"old104_dependency_map_required_before_restore":True,"new_dependency_files":106,"accepted_global_modules":39,"accepted_Local37_modules":1,"accepted_OriginalBindings37_modules":1,
"exact_old_stage_commands_modes_and_log_pins_checked":True,"old_receipt_audit_and_three_logs_preserved":True,
"official_checker_relocation":"Unchanged accepted continuation helper reuses actual Local37 checker bytes and original build provenance; no checker build."},
"helper_functional_tests":helper_test,"parser_negative_controls":negative_controls,
"embedded_python_sha256":code_blocks,
"manual_review":{
"scope":"Only OriginalCore37 source9bef and its three public endpoints enter new native stages.",
"proof_imports":"Accepted39, actual Local37 and accepted111 source/object pairs are restored exactly; no old proof compile or replay is invoked.",
"same_object":"The unchanged native stage tail freezes the compiled object and verifies it before and after every later stage and final acceptance.",
"evidence":"Bound package/helper/prerequisite hashes are rechecked at all stage boundaries; atomic receipts and raw logs persist on failure.",
"workflow":"One job; disjoint push paths; pinned intakes; regular-member extraction; official pinned Lean release; imported actual checker; no secret prints.",
"formal_acceptance":"This is source/controller review only. Actual Core37 compile, official same-object replay and imported audits remain pending."
},
"native_runs":0,"archive_restorations":0,"downloads":0,"ref_mutations":0,"ci_dispatches":0}
out=W/"reviews/core37_independent_controller_review.json"
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"failures":fails,"report":str(out),"report_sha256":sha(out.read_bytes()),"script_sha256":report["review_script_sha256"]},indent=2))
if fails:raise SystemExit(1)
