#!/usr/bin/env python3
"""Independent Completion26 metadata review. No proof, intake, or network."""
import ast,copy,hashlib,importlib.util,json,os,pathlib,socket,subprocess,sys
sys.dont_write_bytecode=True
ROOT=pathlib.Path("/tmp/p196_completion26_root_static_checkout").resolve()
OUT=pathlib.Path(__file__).resolve().parent
P=pathlib.Path("research/checkpoints/ffba-left-tail-verified52")
CP=P/"completion26-hosted-20261224"
SP=P/"completion26-source-20261224"
IP=P/"accepted380-intake-controls-20261224"
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest()
def write(name,obj):
 (OUT/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
def read(rel):return (ROOT/rel).read_bytes()
def record(path,raw):return {"path":str(path),"sha256":sha(raw),"bytes":len(raw),"git_blob_sha":blob(raw)}
trees=json.loads((OUT/"actual_tree_reads.json").read_bytes())
commit=json.loads((OUT/"actual_candidate_commit.json").read_bytes())
source_commit=json.loads((OUT/"actual_source_commit.json").read_bytes())
assert commit["sha"]=="9fb7cbfb520058f5eec1acc08e7d6907d45c8d42"
assert commit["tree"]["sha"]=="1761edb55f35f418daa0df56216857e74616f894"
assert [x["sha"] for x in commit["parents"]]==["782d4a4c0966ac6be397adf81e3750c7915ad189"]
assert source_commit["sha"]==commit["parents"][0]["sha"]
assert source_commit["tree"]["sha"]=="1ad43942815ce23debfa91c5ea755a990dcd3849"
assert [x["sha"] for x in source_commit["parents"]]==["474a7c204656fc4ea3168fa2eff930335c26d975"]
artifact=json.loads((OUT/"actual_original_artifact.json").read_bytes())
run=json.loads((OUT/"actual_original_run.json").read_bytes())
job=json.loads((OUT/"actual_original_job.json").read_bytes())
assert artifact["id"]==17820976277 and artifact["size_in_bytes"]==249564181
assert artifact["digest"]=="sha256:a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c"
assert artifact["expired"] is False
assert artifact["workflow_run"]["id"]==51714347724
assert artifact["workflow_run"]["head_sha"]=="2a50f44ed2fc3669dc1e34027b0c5534081c85d0"
assert run["id"]==51714347724 and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["id"]==159865672109 and job["run_id"]==51714347724
assert job["status"]=="completed" and job["conclusion"]=="failure"
source_walk=json.loads((OUT/"actual_source_tree_path.json").read_bytes())
walk_sha=source_commit["tree"]["sha"]
for step in source_walk:
 assert step["parent_tree"]==step["response"]["sha"]==walk_sha
 assert step["response"]["truncated"] is False
 entry=next(x for x in step["response"]["tree"] if x["path"]==step["path"])
 assert entry["type"]=="tree" and entry["sha"]==step["child_tree"]
 walk_sha=step["child_tree"]
assert walk_sha=="99f2f02dc5c53e52000e2c1190a066aff8f9a91b"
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
  if prefix==".github/workflows" and x["path"]!="ffba-completion26.yml":continue
  all_rows[rel]=x
assert len(all_rows)==620,len(all_rows)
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
assert len(before)==620,len(before)
write("actual_tree_file_bindings.json",{"status":"ALL620_ACTUAL_TREE_BYTES_MATCH","candidate_commit":commit["sha"],"candidate_tree":commit["tree"]["sha"],"files":bindings})
control=json.loads(read(CP/"control_manifest.json"))
assert len(control["files"])==len({x["path"] for x in control["files"]})==610
for r in control["files"]:
 b=read(r["path"])
 assert sha(b)==r["sha256"] and len(b)==r["bytes"],r["path"]
 assert blob(b)==all_rows[r["path"]]["sha"],r["path"]
 assert not pathlib.PurePosixPath(r["path"]).is_absolute() and ".." not in pathlib.PurePosixPath(r["path"]).parts
 if r["path"].endswith(".py"):ast.parse(b)
assert sha(read(CP/"control_manifest.json"))=="36005a2b795893fc7299488788448f2d34c8449e9cd0361ab6e3d502430f98ad"
assert sha(read(CP/"completion26_runner.py"))=="ffd47fe2c69f46c745e82bbea7018254f7c16a7bd128abf81fee54400d32dfbe"
assert sha(read(CP/"validate_static.py"))=="e95978bcb2a37ecdffac7c4c901a01a3eb122b041f1034ecf5d62245276b3f7e"
assert sha(read(".github/workflows/ffba-completion26.yml"))=="b739e9581b486264cccee4193e201234546ad5a14604e9a1f5cbd8f41cf2cf9b"
current=read(CP/"completion26_runner.py").decode()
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
spec=importlib.util.spec_from_file_location("completion26_peer_metadata",ROOT/CP/"completion26_runner.py")
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.prepare=m.read_plan=m.gate_targets=forbidden
m.intake_adapter.prepare=m.intake_adapter.read_intake=forbidden
manifest=json.loads(read(SP/"manifest.json"))
registry=json.loads(read(SP/"registry.json"))
core=json.loads(read(IP/"accepted380_core.json"))
source_review,intake_review=m.reviews()
rows=m.target_rows(manifest,registry,core["pairs"])
assert len(rows)==28 and sum(len(x["endpoints"]) for x in rows)==49
assert len(core["pairs"])==380
assert len(manifest["accepted_direct_dependencies"])==20
selected={r["module"] for r in rows}
registry_roots=selected-{d for r in rows for d in r["imports"] if d in selected}
assert len(registry_roots)==9
assert set(r["module"] for r in rows).isdisjoint(r["module"] for r in core["pairs"])
assert len([r for r in rows if r["provenance"]["scope"]=="repaired_actual_failure"])==6
assert len([r for r in rows if r["provenance"]["scope"]=="unchanged_original_blocked_target"])==10
assert len([r for r in rows if r["provenance"]["scope"].startswith("new_")])==12
for excluded in ["RootEightPhaseFourteenSecondHead","RootEightPhaseFifteenTailHead","RootEightPhaseTwentyFourPrefix","RootEightPhaseTwentyFourPhysical","RootEightPhaseTwentyEightPrefix","RootEightPhaseTwentyEightPhysical"]:
 assert not any(r["module"].endswith("."+excluded) for r in rows),excluded
assert m.LIMITS=={"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200}
assert m.intake_adapter.ARTIFACT_ID==17820976277
assert m.intake_adapter.ARTIFACT_BYTES==249564181
assert m.intake_adapter.ARTIFACT_SHA=="a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c"
assert m.PRIOR_GATE_SHA=="4ee7b304f1bf6d5a0651e22963a1ce995709fff1eeb2a70ff0a06e1d21482fc5"
assert m.INTAKE_ADAPTER_SHA=="468469450d665c557e869afe54c48735b7eecca97a3c67f339421d0a8cd79490"
parser=m.load_python(ROOT/IP/m.intake_adapter.PARSER_RELATIVE,m.PARSER_SHA,"completion26_peer_source_parser")
for r in rows:
 raw=read(SP/r["source_path"])
 assert sha(raw)==r["source_sha256"] and len(raw)==r["source_utf8_bytes"]
 m.validate_imports(parser,raw,r["imports"],new=True)
binding=json.loads(read(CP/"source_tree_binding.json"))
assert len(binding["actual_tree_file_readbacks"])==154
for r in binding["actual_tree_file_readbacks"]:
 raw=read(r["path"])
 assert sha(raw)==r["source_sha256"] and len(raw)==r["utf8_bytes"]
 assert blob(raw)==r["git_blob_sha"]==all_rows[r["path"]]["sha"]
assert {r["path"] for r in binding["actual_tree_file_readbacks"]}=={p for p in all_rows if p.startswith(str(SP)+"/")}
plan=m.plan_binding(pathlib.Path('/NONEXISTENT_METADATA_ONLY_COMPLETION25'))
assert plan['accepted_to_restore']==[] and plan['accepted_source_compilations']==plan['accepted_object_replays']==0
assert plan['new_modules']==28 and plan['new_endpoints']==49 and plan['limits']==m.LIMITS
assert plan['source_commit']==source_commit['sha'] and plan['source_tree']==source_commit['tree']['sha']
assert plan['prior_artifact_id']==artifact['id'] and plan['prior_artifact_sha256']==artifact['digest'].split(':',1)[1]
write('plan_binding_metadata_only.json',plan)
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
target_case("wrong_new_module_count",lambda a,b,c:a.update(new_module_count=27))
target_case("wrong_endpoint_count",lambda a,b,c:a.update(endpoint_audit_count=48))
target_case("wrong_accepted_count",lambda a,b,c:a.update(accepted_count=379))
target_case("wrong_total_count",lambda a,b,c:a.update(total_module_count=407))
target_case("premature_pass_status",lambda a,b,c:a.update(status="PASSED"))
target_case("unexpected_source_schema",lambda a,b,c:a.update(schema="other"))
target_case("wrong_original_run",lambda a,b,c:a["accepted_context"]["completion25"].update(original_run=1))
target_case("false_whole_original_gate_pass",lambda a,b,c:a["accepted_context"]["completion25"].update(whole_original_gate_passed=True))
target_case("accepted16_selected",lambda a,b,c:a["scope"].update(accepted16_selected=1))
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
target_case("registry_module_order",lambda a,b,c:b["Completion26"]["modules"].reverse())
target_case("registry_endpoint_order",lambda a,b,c:b["Completion26"]["endpoints"].reverse())
target_case("registry_endpoint_owner",lambda a,b,c:b["Completion26"]["endpoint_modules"].update({a["targets"][0]["endpoints"][0]:a["targets"][-1]["module"]}))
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
review_case("source_review_wrong_count","source_interface_review.json",lambda x:x["scope"].update(new_modules=27))
review_case("source_binding_wrong_tree","source_tree_binding.json",lambda x:x.update(actual_tree="0"*40))
review_case("source_binding_extra_ref_update","source_tree_binding.json",lambda x:x.update(branch_or_ref_updated=True))
review_case("source_binding_false_acceptance","source_tree_binding.json",lambda x:x.update(all_new_proof_checks="PASSED"))
fixtures_dir=OUT/"fixtures";fixtures_dir.mkdir(exist_ok=True)
changed_registry=copy.deepcopy(registry);changed_registry["Completion26"]["modules"]=sorted(registry_roots)
fixture=fixtures_dir/"deliberately_incomplete_registry_modules.json"
fixture.write_text(json.dumps(changed_registry)+"\n")
reject("registry_modules_replaced_by_DAG_roots_rejected_by_exact_file_pin",lambda:original_pinned(fixture,m.REGISTRY_SHA))
changed_control=fixtures_dir/"deliberately_invalid_source_manifest.json"
changed_control.write_bytes(read(SP/"manifest.json")+b" ")
reject("changed_manifest_bytes_rejected_by_exact_file_pin",lambda:original_pinned(changed_control,m.MANIFEST_SHA))
assert len(fixtures)==40,len(fixtures)
assert not blocked,blocked
after={p:sha(read(p)) for p in before}
assert before==after
write("negative_fixtures.json",{"status":"ALL_TARGETED_NEGATIVE_FIXTURES_REJECTED","count":len(fixtures),"fixtures":fixtures,"semantic_review_fixtures_in_memory_only":True,"accepted_tuple_or_registry_byte_checks_use_original_pinned_function":True,"gate_prepare_or_intake_calls":0})
write("frozen_postflight.json",{"status":"ALL620_LOCAL_FROZEN_FILES_UNCHANGED","files":[{"path":p,"sha256":before[p]} for p in sorted(before)]})
report={"schema":"p196-completion26-independent-peer-metadata-validation/v1","status":"PASS_LOCAL_DATA_ONLY","candidate_commit":commit["sha"],"actual_tree":commit["tree"]["sha"],"ordered_parents":[x["sha"] for x in commit["parents"]],"actual_tree_files_checked":620,"local_frozen_files_unchanged":620,"remote_supplemental_files":0,"pinned_execution_inputs":610,"source_files":154,"intake_files":449,"accepted_pairs":380,"new_modules":28,"new_endpoint_audits":49,"accepted_direct_dependencies":20,"new_registry_roots":9,"negative_fixtures_rejected":len(fixtures),"unchanged_baseline_functions":["read_plan","gate_targets","main"],"original_artifact":{"id":m.intake_adapter.ARTIFACT_ID,"bytes":m.intake_adapter.ARTIFACT_BYTES,"sha256":m.intake_adapter.ARTIFACT_SHA},"limits":m.LIMITS,"trusted_build_sha256":m.BUILD_SHA,"parser_sha256":m.PARSER_SHA,"lean_sha256":m.LEAN_SHA,"checker_sha256":m.CHECKER_SHA,"new_or_accepted_proof_calls":0,"prepare_calls":0,"read_intake_calls":0,"gate_targets_calls":0,"artifact_downloads":0,"numeric_queries":0,"process_or_network_attempts":blocked,"ref_updates":0,"p196_decided":False}
write("peer_validation.json",report)
print(json.dumps(report),flush=True)

