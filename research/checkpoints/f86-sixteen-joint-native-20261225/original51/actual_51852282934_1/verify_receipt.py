from pathlib import Path
import json,hashlib,re
BASE=Path("/workspace/scratch/f86b97150128/root_third_growth51_retry1_original_51852282934")
B=BASE/"r64-third-growth-zero-actual-bootstrap"
N=BASE/"r64-third-growth-zero-actual-native"
R=json.loads((N/"evidence/run.json").read_text())
M=json.loads((B/"accepted_imports.json").read_text())
I=json.loads((N/"evidence/imports/intake.json").read_text())
checks=[]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(ok,claim,**evidence):
 checks.append(dict(claim=claim,passed=bool(ok),**evidence))
 if not ok:raise AssertionError(claim)
need(R["status"]=="passed","original receipt passed")
need(R["source_commit"]=="75062574b632db66bf6b92602f1fb44bfe427991","exact final head")
need(R["pins_sha256"]==sha(B/"gate_pins.json")=="2de087e51b76d66d9e26f7c066311938b9ef7893881ae5f5c90a3187ab3309fd","exact final enabled pins")
need(R["scope"]=={"accepted_inputs":51,"new_modules":2,"new_endpoints":3,"native_stages":5},"exact 51/2/3/5 scope")
need(R["native_processes_started"]==R["native_launch_attempts"]==5 and R["new_object_compilations"]==1,"exact five launches and one new compile")
need(all(R[k]==0 for k in ["old_source_compilations","old_replays","canonical_key_updates","version_probes"]),"no old recompiles replays keys or version probes")
need(R["finite_original_compile_repeated"] is False,"retained finite never recompiled")
need(len(M["imports"])==len(I["modules"])==51 and M["schema"]=="p196-r71-global-accepted-provider-manifest-v1","complete 51 imported records in actual accepted schema")
need(sha(B/"accepted_imports.json")==I["manifest_sha256"]=="9996961d4a24260e0875d510649cb2a0e6a5ee9eaa07d19a5bf761c9aee5f091","operative manifest exactly reviewed")
need(sha(N/"evidence/imports/intake.json")==R["intake_sha256"],"original intake hash")
im={x["module"]:x for x in I["modules"]}
need(len(im)==51 and I["native_commands_run"]==0 and I["context_conflicts"]==[],"unique pure restoration intake")
snapshot={}
for row in M["imports"]:
 name=row["module"];actual=im[name]
 need(actual["imports"]==row["imports"] and actual["source_provider"]==row["source"] and actual["object_provider"]==row["object"] and actual["original_acceptance"]==row["original_acceptance"],"unchanged full input authority "+name)
 need(actual["source_sha256"]==row["source"]["sha256"] and actual["object_sha256"]==row["object"]["sha256"] and actual["source_bytes"]==row["source"]["bytes"] and actual["object_bytes"]==row["object"]["bytes"],"exact source/object identities "+name)
 source=Path(actual["source_path"]).relative_to("/home/runner/work/_temp/r64-third-growth-zero-actual-native")
 need(sha(N/source)==row["source"]["sha256"],"exported original input source "+name)
 key=name.replace(".","/")+".olean";snapshot[key]=row["object"]["sha256"]
 need(R["accepted_import_links"][key]["object_sha256"]==snapshot[key] and R["source_graph"][name]==row["imports"],"original link and dependency graph "+name)
need(snapshot==R["accepted_import_snapshot"]==I["object_snapshot"],"exact complete original 51-object snapshots")
small="ThirdGrowthZeroSupport";big="P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth"
wanted=[(small,"official_replay"),(small,"imported_audit"),(big,"compile"),(big,"official_replay"),(big,"imported_audit")]
need([(x["module"],x["stage"]) for x in R["stages"]]==wanted,"exact finite replay/audit then bridge compile/replay/audit")
fsha="fe473d51b08633e10b20a03384be6219179e3fc11be0d29cca6ca890e76e0c4a"
bsha="d2af1685b1053ffc6a600cd3303c9c72fcb3389d807a24a7b72b9d6358d37527"
for n,s in enumerate(R["stages"]):
 pc=s["postcheck"];rt=pc["runtime"]
 need(s["returncode"]==0 and s["status"]=="passed" and sha(N/"evidence"/s["log"])==s["log_sha256"],"successful original stage and exact log "+str(n+1))
 need(pc["status"]=="passed" and pc["failures"]==[] and pc["mode_failures"]==[] and pc["accepted_import_count"]==pc["actual_link_count"]==51 and pc["restored_objects"]=={"status":"passed","count":51},"complete accepted-input preservation stage "+str(n+1))
 need(pc["retained_original_object_hashes"]=={"ThirdGrowthZeroSupport.olean":fsha} and pc["retained_original_object_boundary"]=={"status":"passed","original_sha256":fsha,"recompiled":False},"same finite retained object stage "+str(n+1))
 need(rt["status"]=="passed" and rt["actual_entries"]==5151 and rt["missing"]==rt["extra"]==rt["changed"]==[] and rt["expected_records_sha256"]==rt["actual_records_sha256"],"full runtime bytes modes links preserved stage "+str(n+1))
 need(pc["current_runtime_symlink_observations"]=={"status":"passed","count":12,"historical_mode_claim":False},"separate observed symlinks and historical unknowns stage "+str(n+1))
 expected_new={} if n<2 else {big.replace(".","/")+".olean":bsha}
 need(pc["newly_compiled_object_hashes"]==expected_new,"exact fresh object boundary stage "+str(n+1))
targets={x["module"]:x for x in R["targets"]}
need(set(targets)=={small,big},"exact two target modules")
need(targets[small]["object_sha256"]==sha(N/"objects/ThirdGrowthZeroSupport.olean")==fsha and targets[small]["compiled_this_run"] is False,"finite retained object complete bytes and no recompile")
need(targets[big]["object_sha256"]==sha(N/("objects/"+big.replace(".","/")+".olean"))==bsha and targets[big]["compiled_this_run"] is True,"new bridge object complete bytes")
for name,src,audit,srcsha,asha in [
(small,"ThirdGrowthZeroSupport.lean","ThirdGrowthZeroSupport.lean","18523e78391614c14f894c30d460f19f8d9c0c093ee58de399e3f9180e811eb0","41d82af8bf26b0ada0e0ceebe20fcee057dc9070b64cdfbb64092dc2801229f4"),
(big,big.replace(".","/")+".lean","OuterElevenTenNinthZeroThirdGrowth.lean","b13fa22a255ec189087b6a44c9871d9f97259e77c4f5ecb263a410a2e22bd740","ede3c64bb88d4d180125509a83ecb8393f568a890bbd950b50b982301c93d486")]:
 t=targets[name]
 need(t["status"]=="passed" and t["source_sha256"]==sha(N/"lean"/src)==srcsha and t["audit_sha256"]==sha(N/"lean/Audits"/audit)==asha,"exact independently reviewed full source and imported audit "+name)
 need(t["trace_sha256"] is None and t["canonical_replay_key"] is None,"original new-target null trace/key "+name)
 need(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",(N/"lean"/src).read_text()),"no forbidden source proof escape "+name)
need(targets[small]["endpoint_axioms"]=={"ThirdGrowthZeroSupport.finite_certificate":["propext"],"ThirdGrowthZeroSupport.third_growth_zero_seventh":["propext"]},"both finite full-type endpoints propext only")
need(targets[big]["endpoint_axioms"]=={big+".actual196_0001000_ten_ninth_zero_third_growth":["propext","Classical.choice","Quot.sound"]},"bridge full original 17/14 endpoint standard axioms only")
ret=R["retained_original_object"]
need(ret["recompiled"] is False and ret["original_compile"]["object"]["sha256"]==fsha and ret["original_compile"]["returncode"]==0 and ret["original_compile"]["official_replays"]==0,"actual first replay of exact previously compiled finite object")
need(ret["original_runtime_subset"]["file_matches"]==1491 and ret["original_runtime_subset"]["symlink_target_matches"]==12 and len(ret["original_runtime_subset"]["unknown_historical_symlink_modes"])==12 and R["original_unknown_runtime_fields_preserved"] is True,"original finite runtime coverage and all unknown mode fields retained")
need(len(R["legacy_trace_key_checks"])==3 and all(x["new_key"] is None and x["ledger_written"] is False for x in R["legacy_trace_key_checks"]),"three original legacy keys verified without new keys")
need(len(R["current_runtime_symlink_observations"])==12,"all current observations separately recorded")
report={"status":"PASS_ORIGINAL_THIRD_GROWTH51_RETRY1","checks":checks,"check_count":len(checks),"source_commit":R["source_commit"],"original":{"run":51852282934,"job":160307705963,"attempt":1},"scope":R["scope"],"stage_seconds":[s["seconds"] for s in R["stages"]],"finite_recompiled":False,"actual_bridge_original_binders":17,"actual_bridge_original_premises":14,"new_native_commands":0,"new_provider_acquisitions":0,"conjecture":"UNDECIDED"}
(BASE/"ROOT_CHECKS.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k!="checks"}))
