#!/usr/bin/env python3
"""Independent Completion24 metadata review. No proof, intake, or network."""
import ast,copy,hashlib,importlib.util,json,os,pathlib,socket,subprocess,sys
sys.dont_write_bytecode=True
ROOT=pathlib.Path("/workspace/scratch/ffba608bf883/provenance/completion24_root_static/checkout").resolve()
OUT=pathlib.Path(__file__).resolve().parent
P=pathlib.Path("research/checkpoints/ffba-left-tail-verified52")
CP=P/"completion24-hosted-20261224"
SP=P/"completion24-source-20261224"
IP=P/"accepted352-intake-controls-20261224"
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest()
def write(name,obj):
 (OUT/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
def read(rel):return (ROOT/rel).read_bytes()
def record(path,raw):return {"path":str(path),"sha256":sha(raw),"bytes":len(raw),"git_blob_sha":blob(raw)}
trees=json.loads((OUT/"actual_tree_reads.json").read_bytes())
commit=json.loads((OUT/"actual_candidate_commit.json").read_bytes())
source_commit=json.loads((OUT/"actual_source_commit.json").read_bytes())
assert commit["sha"]=="3d8dceb36674e975335a5bdac99cb234a9ea6a83"
assert commit["tree"]["sha"]=="28575d72e50233bbbcce202f69b8686c60ddd62c"
assert [x["sha"] for x in commit["parents"]]==["0199296cb3cab764de58462bca6678873c319412","4cc9db83f960be568fd29613836ca5930fdd0cff"]
assert source_commit["sha"]==commit["parents"][0]["sha"]
assert source_commit["tree"]["sha"]=="5a6c1a3f25450301c3ed171f548f0efe589a7883"
assert [x["sha"] for x in source_commit["parents"]]==["a60a30e26f50216d2190395a869e7c9fc82a8f82"]
artifact=json.loads((OUT/"actual_original_artifact.json").read_bytes())
run=json.loads((OUT/"actual_original_run.json").read_bytes())
job=json.loads((OUT/"actual_original_job.json").read_bytes())
assert artifact["id"]==17814918344 and artifact["size_in_bytes"]==213179101
assert artifact["digest"]=="sha256:9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57"
assert artifact["expired"] is False
assert artifact["workflow_run"]["id"]==51701830893
assert artifact["workflow_run"]["head_sha"]=="791a06c7a41d482bba3deb0f59484bb0ecdf7e42"
assert run["id"]==51701830893 and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["id"]==159824839353 and job["run_id"]==51701830893
assert job["status"]=="completed" and job["conclusion"]=="failure"
source_walk=json.loads((OUT/"actual_source_tree_path.json").read_bytes())
walk_sha=source_commit["tree"]["sha"]
for step in source_walk:
 assert step["parent_tree"]==step["response"]["sha"]==walk_sha
 assert step["response"]["truncated"] is False
 entry=next(x for x in step["response"]["tree"] if x["path"]==step["path"])
 assert entry["type"]=="tree" and entry["sha"]==step["child_tree"]
 walk_sha=step["child_tree"]
assert walk_sha=="f437d65a367226eb9748235943183b7095c4e27d"
assert trees[str(SP)]["sha"]==walk_sha
for key,v in trees.items():
 assert v.get("truncated") is False,key
 if key:
  found=False
  for parent in sorted(trees,key=len,reverse=True):
   if parent==key or (parent and not key.startswith(parent+"/")):continue
   rel=key[len(parent)+1:] if parent else key
   matches=[x for x in trees[parent]["tree"] if x["path"]==rel and x["type"]=="tree"]
   if matches:
    assert matches[0]["sha"]==v["sha"],key
    found=True;break
  assert found,key
assert trees[""]["sha"]==commit["tree"]["sha"]
all_rows={}
for prefix in [str(CP),str(SP),str(IP),str(P/"accepted222-artifact-inventory-preparation-20261224"),".github/workflows"]:
 for x in trees[prefix]["tree"]:
  if x["type"]!="blob":continue
  rel=prefix+"/"+x["path"]
  if prefix==".github/workflows" and x["path"]!="ffba-completion24.yml":continue
  all_rows[rel]=x
assert len(all_rows)==437,len(all_rows)
before={}
bindings=[]
for rel,e in sorted(all_rows.items()):
 local=ROOT/rel
 actual=local if local.is_file() else OUT/"remote_supplemental"/rel
 raw=actual.read_bytes()
 assert e["mode"]=="100644" and len(raw)==e["size"] and blob(raw)==e["sha"],rel
 row=record(rel,raw);row["read_location"]=str(actual)
 bindings.append(row)
 if local.is_file():before[rel]=sha(raw)
assert len(before)==430,len(before)
write("actual_tree_file_bindings.json",{"status":"ALL437_ACTUAL_TREE_BYTES_MATCH","candidate_commit":commit["sha"],"candidate_tree":commit["tree"]["sha"],"files":bindings})
control=json.loads(read(CP/"control_manifest.json"))
assert len(control["files"])==len({x["path"] for x in control["files"]})==427
for r in control["files"]:
 b=read(r["path"])
 assert sha(b)==r["sha256"] and len(b)==r["bytes"],r["path"]
 assert blob(b)==all_rows[r["path"]]["sha"],r["path"]
 assert not pathlib.PurePosixPath(r["path"]).is_absolute() and ".." not in pathlib.PurePosixPath(r["path"]).parts
 if r["path"].endswith(".py"):ast.parse(b)
assert sha(read(CP/"control_manifest.json"))=="091d3369be0d05b5fb362eda9b1f7f7b15badbe52919effc383943319b662b1b"
assert sha(read(CP/"completion24_runner.py"))=="e21863839753e082b2725958c163e6db744f0ec05089b303408e716a1d847bf8"
assert sha(read(CP/"validate_static.py"))=="7aaf7d81222b29bd41cccab56dcc6eabed4c5ce9af1d55018065322974fdbd53"
assert sha(read(".github/workflows/ffba-completion24.yml"))=="31d500aa62fa188e56981542c11c35af72907b14e676bd303836a56d1c49b336"
current=read(CP/"completion24_runner.py").decode()
baseline=read(CP/"baseline_completion13_runner.py").decode()
assert sha(baseline.encode())=="f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45"
functions=lambda text:{n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(text,n)) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
old,new=functions(baseline),functions(current)
assert set(old)==set(new)
for name in ["gate_targets","read_plan","main"]:assert old[name]==new[name],name
write("baseline_function_bindings.json",{"unchanged_functions":{n:{"ast_sha256":sha(new[n][0].encode()),"text_sha256":sha(new[n][1].encode())} for n in ["gate_targets","read_plan","main"]},"changed_functions":[n for n in new if new[n]!=old[n]],"baseline_sha256":sha(baseline.encode()),"current_sha256":sha(current.encode())})
blocked=[]
def forbidden(*args,**kw):
 blocked.append({"args":repr(args)[:250]})
 raise AssertionError("Peer review forbids process, proof, full intake, and network")
for name in ["Popen","run","call","check_call","check_output"]:setattr(subprocess,name,forbidden)
for name in ["system","popen","fork","forkpty","posix_spawn","posix_spawnp"]:
 if hasattr(os,name):setattr(os,name,forbidden)
socket.create_connection=forbidden
socket.socket.connect=forbidden
socket.socket.connect_ex=forbidden
spec=importlib.util.spec_from_file_location("completion24_peer_metadata",ROOT/CP/"completion24_runner.py")
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.prepare=m.read_plan=m.gate_targets=forbidden
m.intake_adapter.prepare=m.intake_adapter.read_intake=forbidden
manifest=json.loads(read(SP/"manifest.json"))
registry=json.loads(read(SP/"registry.json"))
core=json.loads(read(IP/"accepted352_core.json"))
source_review,intake_review=m.reviews()
rows=m.target_rows(manifest,registry,core["pairs"])
assert len(rows)==26 and sum(len(x["endpoints"]) for x in rows)==62
assert len(core["pairs"])==352
assert len(manifest["accepted_direct_dependencies"])==31
selected={r["module"] for r in rows}
registry_roots=selected-{d for r in rows for d in r["imports"] if d in selected}
assert len(registry_roots)==10
assert set(r["module"] for r in rows).isdisjoint(r["module"] for r in core["pairs"])
assert len([r for r in rows if r["provenance"]["scope"]=="repaired_actual_failure"])==4
assert len([r for r in rows if r["provenance"]["scope"]=="unchanged_original_blocked_target"])==11
assert len(rows)-16==10
assert len([r for r in rows if r["provenance"]["scope"]=="preventive_original_blocked_target"])==1
for excluded in ["RootEightPhaseTenFourteenPrefix","RootEightPhaseTenFourteenPhysical","RootEightClosingSixEighteenTwelvePrefix","RootEightPhaseEightReverseHead","RootEightPhaseTenTwelvePorts","RootEightClosingSeventeenEighteenTwelvePrefix","RootEightPhaseTwelvePrefix","RootEightPhaseTwelvePhysical"]:
 assert not any(r["module"].endswith("."+excluded) for r in rows),excluded
assert m.LIMITS=={"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200}
assert m.intake_adapter.ARTIFACT_ID==17814918344
assert m.intake_adapter.ARTIFACT_BYTES==213179101
assert m.intake_adapter.ARTIFACT_SHA=="9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57"
assert m.PRIOR_GATE_SHA=="f98cb3937009cd83001e59d6e8ceec6763bbf4ff0452f6c807713eed8939ea4b"
assert m.INTAKE_ADAPTER_SHA=="31a43fbd2362dec928a5e33ef46bd2d1ce9add3c35360a8f17ac7cf53aa4f8ff"
parser=m.load_python(ROOT/IP/m.intake_adapter.PARSER_RELATIVE,m.PARSER_SHA,"completion24_peer_source_parser")
for r in rows:
 raw=read(SP/r["source_path"])
 assert sha(raw)==r["source_sha256"] and len(raw)==r["source_utf8_bytes"]
 m.validate_imports(parser,raw,r["imports"],new=True)
binding=json.loads(read(CP/"source_tree_binding.json"))
assert len(binding["actual_tree_file_readbacks"])==115
for r in binding["actual_tree_file_readbacks"]:
 raw=read(r["path"])
 assert sha(raw)==r["source_sha256"] and len(raw)==r["utf8_bytes"]
 assert blob(raw)==r["git_blob_sha"]==all_rows[r["path"]]["sha"]
assert {r["path"] for r in binding["actual_tree_file_readbacks"]}=={p for p in all_rows if p.startswith(str(SP)+"/")}
fixtures=[]
def reject(name,fn):
 try:fn()
 except (Exception,SystemExit) as e:
  fixtures.append({"name":name,"rejected":True,"error_class":type(e).__name__,"error":str(e)[:400]})
 else:raise AssertionError("Fixture accepted: "+name)
def target_case(name,edit):
 a,b,c=copy.deepcopy(manifest),copy.deepcopy(registry),copy.deepcopy(core["pairs"])
 edit(a,b,c)
 reject(name,lambda:m.target_rows(a,b,c))
target_case("wrong_new_module_count",lambda a,b,c:a.update(new_module_count=25))
target_case("wrong_endpoint_count",lambda a,b,c:a.update(endpoint_audit_count=61))
target_case("wrong_accepted_count",lambda a,b,c:a.update(accepted_count=351))
target_case("wrong_total_count",lambda a,b,c:a.update(total_module_count=377))
target_case("premature_pass_status",lambda a,b,c:a.update(status="PASSED"))
target_case("unexpected_source_schema",lambda a,b,c:a.update(schema="other"))
target_case("wrong_original_run",lambda a,b,c:a["accepted_context"]["completion23"].update(original_run=1))
target_case("false_whole_original_gate_pass",lambda a,b,c:a["accepted_context"]["completion23"].update(whole_original_gate_passed=True))
target_case("accepted15_selected",lambda a,b,c:a["scope"].update(accepted15_selected=1))
target_case("accepted_module_collision",lambda a,b,c:a["targets"][0].update(module=c[0]["module"]))
target_case("source_path_escape",lambda a,b,c:a["targets"][0].update(source_path="../escape.lean"))
target_case("target_path_mismatch",lambda a,b,c:a["targets"][0].update(target_source_path="P196/Other.lean"))
target_case("forward_new_import",lambda a,b,c:a["targets"][0]["imports"].append(a["targets"][-1]["module"]))
target_case("unknown_new_import",lambda a,b,c:a["targets"][0]["imports"].append("P196.Unknown"))
target_case("empty_endpoint_list",lambda a,b,c:a["targets"][0].update(endpoints=[]))
target_case("invalid_endpoint",lambda a,b,c:a["targets"][0]["endpoints"].__setitem__(0,"invalid endpoint"))
target_case("duplicate_endpoint",lambda a,b,c:a["targets"][1]["endpoints"].__setitem__(0,a["targets"][0]["endpoints"][0]))
target_case("changed_source_hash",lambda a,b,c:a["targets"][0].update(source_sha256="0"*64))
target_case("changed_source_size",lambda a,b,c:a["targets"][0].update(source_utf8_bytes=1))
target_case("changed_original_failure_scope",lambda a,b,c:a["targets"][0]["provenance"].update(scope="PASSED"))
target_case("missing_direct_tuple",lambda a,b,c:a["accepted_direct_dependencies"].pop())
target_case("direct_source_mismatch",lambda a,b,c:a["accepted_direct_dependencies"][0].update(source_sha256="0"*64))
target_case("direct_object_mismatch",lambda a,b,c:a["accepted_direct_dependencies"][0].update(object_sha256="0"*64))
target_case("direct_import_mismatch",lambda a,b,c:a["accepted_direct_dependencies"][0].update(imports=[]))
target_case("duplicate_accepted_module",lambda a,b,c:c.__setitem__(1,copy.deepcopy(c[0])))
target_case("missing_accepted_tuple",lambda a,b,c:c.pop())
target_case("unexpected_registry_group",lambda a,b,c:b.update(Extra={}))
target_case("registry_module_order",lambda a,b,c:b["Completion24"]["modules"].reverse())
target_case("registry_endpoint_order",lambda a,b,c:b["Completion24"]["endpoints"].reverse())
target_case("registry_endpoint_owner",lambda a,b,c:b["Completion24"]["endpoint_modules"].update({a["targets"][0]["endpoints"][0]:a["targets"][-1]["module"]}))
direct_module=manifest["accepted_direct_dependencies"][0]["module"]
def break_accepted_tuple(a,b,c):
 next(r for r in c if r["module"]==direct_module)["object_sha256"]="0"*64
target_case("accepted_direct_object_tuple_mismatch",break_accepted_tuple)
original_pinned=m.pinned
def review_case(name,filename,edit):
 value=json.loads(read(CP/filename));edit(value);raw=json.dumps(value).encode();hits=[]
 def substitute(path,pin):
  if pathlib.Path(path).resolve()==(ROOT/CP/filename).resolve():
   hits.append(str(path));return raw
  return original_pinned(path,pin)
 m.pinned=substitute
 try:
  reject(name,m.reviews)
  assert len(hits)==1,(name,hits)
 finally:m.pinned=original_pinned
review_case("intake_review_false_status","intake_independent_review.json",lambda x:x.update(status="UNREVIEWED"))
review_case("intake_review_wrong_gate","intake_independent_review.json",lambda x:x["original_evidence"].update(gate_sha256="0"*64))
review_case("intake_review_wrong_config_alias","intake_independent_review.json",lambda x:x["pins"].update(config_sha256="0"*64))
review_case("source_review_wrong_count","source_interface_review.json",lambda x:x["scope"].update(new_modules=25))
review_case("source_binding_wrong_tree","source_tree_binding.json",lambda x:x.update(actual_tree="0"*40))
review_case("source_binding_extra_ref_update","source_tree_binding.json",lambda x:x.update(branch_or_ref_updated=True))
review_case("source_binding_false_acceptance","source_tree_binding.json",lambda x:x.update(all_new_proof_checks="PASSED"))
fixtures_dir=OUT/"fixtures";fixtures_dir.mkdir(exist_ok=True)
changed_registry=copy.deepcopy(registry);changed_registry["Completion24"]["modules"]=sorted(registry_roots)
fixture=fixtures_dir/"deliberately_incomplete_registry_modules.json"
fixture.write_text(json.dumps(changed_registry)+"\n")
reject("registry_modules_replaced_by_DAG_roots_rejected_by_exact_file_pin",lambda:original_pinned(fixture,m.REGISTRY_SHA))
changed_control=fixtures_dir/"deliberately_invalid_source_manifest.json"
changed_control.write_bytes(read(SP/"manifest.json")+b" ")
reject("changed_manifest_bytes_rejected_by_exact_file_pin",lambda:original_pinned(changed_control,m.MANIFEST_SHA))
assert not blocked,blocked
after={p:sha(read(p)) for p in before}
assert before==after
write("negative_fixtures.json",{"status":"ALL_TARGETED_NEGATIVE_FIXTURES_REJECTED","count":len(fixtures),"fixtures":fixtures,"semantic_review_fixtures_in_memory_only":True,"accepted_tuple_or_registry_byte_checks_use_original_pinned_function":True,"gate_prepare_or_intake_calls":0})
write("frozen_postflight.json",{"status":"ALL430_LOCAL_FROZEN_FILES_UNCHANGED","files":[{"path":p,"sha256":before[p]} for p in sorted(before)]})
report={"schema":"p196-completion24-independent-peer-metadata-validation/v1","status":"PASS_LOCAL_DATA_ONLY","candidate_commit":commit["sha"],"actual_tree":commit["tree"]["sha"],"ordered_parents":[x["sha"] for x in commit["parents"]],"actual_tree_files_checked":437,"local_frozen_files_unchanged":430,"remote_supplemental_files":7,"pinned_execution_inputs":427,"source_files":115,"intake_files":305,"accepted_pairs":352,"new_modules":26,"new_endpoint_audits":62,"accepted_direct_dependencies":31,"new_registry_roots":10,"negative_fixtures_rejected":len(fixtures),"unchanged_baseline_functions":["read_plan","gate_targets","main"],"original_artifact":{"id":m.intake_adapter.ARTIFACT_ID,"bytes":m.intake_adapter.ARTIFACT_BYTES,"sha256":m.intake_adapter.ARTIFACT_SHA},"limits":m.LIMITS,"trusted_build_sha256":m.BUILD_SHA,"parser_sha256":m.PARSER_SHA,"lean_sha256":m.LEAN_SHA,"checker_sha256":m.CHECKER_SHA,"new_or_accepted_proof_calls":0,"prepare_calls":0,"read_intake_calls":0,"gate_targets_calls":0,"artifact_downloads":0,"numeric_queries":0,"process_or_network_attempts":blocked,"ref_updates":0,"p196_decided":False}
write("peer_validation.json",report)
print(json.dumps(report),flush=True)
