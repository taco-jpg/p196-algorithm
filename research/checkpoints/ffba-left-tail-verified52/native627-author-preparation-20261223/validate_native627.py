#!/usr/bin/env python3
"""Source/metadata validation only; never imports provider/runtime/project code."""
from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parents[2];P=ROOT/"native627/provider";C=ROOT/"native627/controls";B=ROOT/"native624"
checks=[]
def ck(label,condition):checks.append({"check":label,"pass":bool(condition)})
def data(p):return p.read_bytes()
def js(p):return json.loads(data(p))
def digest(b):return hashlib.sha256(b).hexdigest()
def gid(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def identity(p,pin):
 b=data(p);return len(b)==pin["bytes"] and digest(b)==pin["sha256"]
core=js(C/"core626.json");plan=js(C/"target_plan.json");closure=js(C/"accepted291_closure.json")
spec=js(P/"copy624_spec.json");selected=js(P/"selected291_pairs.json");prior=js(P/"prior_selected288_pairs.json")
acceptance=js(P/"original624_acceptance.json");oldplan=js(B/"controls/target_plan.json")
provider=(P/"copy_original624_selected291.py").read_text()
harness=(C/"run_new_targets.py").read_text();runtime=(C/"restore_runtime36.py").read_text();workflow=(C/"workflow.template.yml.txt").read_text()
def funcs(s):
 return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def consts(s):
 result={}
 def number(n):
  if isinstance(n,ast.Constant):return n.value
  if isinstance(n,ast.Name) and n.id in result:return result[n.id]
  if isinstance(n,ast.BinOp):
   a,b=number(n.left),number(n.right)
   if isinstance(n.op,ast.Mult):return a*b
   if isinstance(n.op,ast.Add):return a+b
  raise ValueError
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:result[n.targets[0].id]=number(n.value)
   except (ValueError,KeyError,TypeError):pass
 return result
pc=consts(provider);hc=consts(harness);rc=consts(runtime)
migration={
 "artifact_id":(pc["ARTIFACT_ID"],17929338815),
 "artifact_bytes":(pc["ARTIFACT_BYTES"],3864514010),
 "artifact_sha":(pc["ARTIFACT_SHA"],"a1d503acbffa6b6f7a9c98f831751d61581ae92a34ffca1c1bf7a032e992b9bf"),
 "core_sha":(pc["CORE_SHA"],digest(data(C/"core626.json"))),
 "spec_sha":(pc["SPEC_SHA"],digest(data(P/"copy624_spec.json"))),
 "expanded_bound":(pc["MAX_ARCHIVE_EXPANDED"],3864514010),
 "proof_member_limit":(pc["MAX_MEMBER"],67108864),
 "selected_pair_bytes":(pc["PAIR_BYTES"],180314958),
 "selected_total_bytes":(pc["MAX_TOTAL"],740731536),
 "runtime_bytes":(pc["RUNTIME_BYTES"],560416578),
 "main_root":(pc["MAIN_ROOT"],"p196_native624_three_same_j_remaining/lean"),
 "runtime_suffix":(pc["RUNTIME_SUFFIX"],"p196_native624_original621_copy288/runtime/P196_Completion36_Runtime_51818078399.zip"),
 "original_head":(pc["ORIGINAL_HEAD"],"1dab08287d846de6d5e32665ffb211034b12651f"),
 "harness_core":(hc["CORE_SHA"],digest(data(C/"core626.json"))),
 "harness_plan":(hc["PLAN_SHA"],digest(data(C/"target_plan.json"))),
 "runtime_plan":(rc["PLAN_SHA"],digest(data(C/"target_plan.json")))}
for field,(actual,expected) in migration.items():ck("literal-field-"+field,actual==expected)
for text,label in [
 ('acceptance["accepted_ordinals"] == [624, 625, 626]',"accepted624-626"),
 ('(51994212083, 160759202976, 1, ORIGINAL_HEAD)',"original-run-job"),
 ('"P196_Original624_51994212083.zip"',"original-download-basename")]:
 ck("provider-"+label,text in provider)
ck("no-wrong-retained-runtime-root","p196_native624_original624_copy288" not in provider)
for text,label in [('== 180314958',"selected-pair-bytes"),('len(actual_staged) == 582',"staged582"),
 ('"PASS_27_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"',"pass27-status"),('"Incomplete27-target originals"',"incomplete27-label")]:
 ck("harness-"+label,text in harness)
ck("runtime-transport-artifact",'rec["transport_artifact_id"] = 17929338815' in runtime)
ck("shared-current-runtime-label",'"ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP"' in harness and '"ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP"' in runtime)
for old in ["ORIGINAL621_PROVIDER_SAVED_RUNTIME_ZIP","Original621","PASS_30","Incomplete30","173040532","== 576","17926018862"]:
 ck("no-stale-current-control-"+old,old not in harness and old not in runtime)
ck("626-authority",core["accepted_count"]==len(core["pairs"])==626)
ck("three-accepted-prefix",acceptance["accepted_ordinals"]==[624,625,626] and acceptance["new_pairs"]==core["pairs"][623:])
ck("30-executed-baseline",len(oldplan["targets"])==30 and sum(len(t["expected_audits"]) for t in oldplan["targets"])==117)
ck("27-current-targets",len(plan["targets"])==27)
ck("109-current-audits",sum(len(t["expected_audits"]) for t in plan["targets"])==109)
ck("355404-current-source-bytes",sum(t["source_bytes"] for t in plan["targets"])==355404)
ck("literal-old5-to30",plan["targets"][1:]==oldplan["targets"][4:])
ck("291-selected",len(selected)==len(closure["pairs"])==291)
ck("literal-old288",all(p in closure["pairs"] for p in js(B/"controls/accepted288_closure.json")["pairs"]))

prior_by={p["module"]:p for p in prior};success={p["module"]:p for p in acceptance["successful_targets"]}
source_plans={t["module"]:t for t in oldplan["targets"][:3]}
emitted=set();total=0;ordinals=[];groups={}
for row in selected:
 m=row["module"];i=row["ordinal"];ordinals.append(i)
 ck(m+"-current626-tuple",{k:row[k] for k in ["module","imports","source_sha256","object_sha256"]}==core["pairs"][i-1])
 ck(m+"-accepted-closure-order",all(not d.startswith("P196.") or d in emitted for d in row["imports"]))
 emitted.add(m);groups[row["provenance"]]=groups.get(row["provenance"],0)+1
 for kind,suffix in [("source",".lean"),("object",".olean")]:
  p=row[kind];relative=m.replace(".","/")+suffix
  ck(m+"-"+kind+"-suffix",p["relative"]==relative and p["archive_suffix"]==pc["MAIN_ROOT"]+"/"+relative and p["original_absolute_path"]=="/home/runner/work/_temp/"+pc["MAIN_ROOT"]+"/"+relative)
  ck(m+"-"+kind+"-hash-mode",p["sha256"]==row[kind+"_sha256"] and p["mode"]=="0444" and p["full_archive_member"] is None)
  expected=(source_plans[m]["source_bytes"] if kind=="source" else success[m]["object_bytes"]) if m in success else prior_by[m][kind]["bytes"]
  ck(m+"-"+kind+"-size",p["bytes"]==expected and 0<expected<=67108864)
  total+=p["bytes"]
ck("ordered-unique291",ordinals==sorted(set(ordinals)) and len(emitted)==291)
ck("selected-provenance",groups=={"ORIGINAL624_SELECTED288_INPUT":288,"ORIGINAL624_ACCEPTED_PREFIX_TARGET":3})
ck("selected-total180314958",total==180314958)
ck("selected-runtime-total740731536",total+spec["auxiliary_runtime_archive"]["bytes"]==740731536)
ck("no-failed-target",acceptance["failed_target"]["module"] not in emitted)
for name,p in spec["input_pins"].items():ck("provider-input-"+name,identity(P/name,p))
ck("exact-original624-compression0",b"          compression-level: 0\n" in data(P/"evidence/original_workflow.yml.txt"))
ck("exact-original624-workflow",gid(data(P/"evidence/original_workflow.yml.txt"))=="d6e7c41a2f12a4141b54a70dc41bea20425969a8")
for root in ["p196_native624_three_same_j_remaining","p196_native624_original621_copy288"]:
 ck("executed-retention-"+root,("            $"+"{{ runner.temp }}/"+root+"\n").encode() in data(P/"evidence/original_workflow.yml.txt"))
ck("guard10000",spec["guards"]["max_archive_members"]==10000 and "len(infos) <= 10000" in provider)
ck("guard583bodies",spec["opened_member_body_limit"]==583 and 'len(resolved) == 583' in provider)
ck("guard582selected",spec["selected_source_object_members"]==582)
ck("explicit-disk-bound",spec["guards"]["transport_disk_free_minimum_bytes"]==3864514010+740731536+67108864)
ck("unobserved-prefix-crc",spec["member_identity"]["full_zip_prefix_observed"] is False and spec["member_identity"]["crc32_observed"] is False)
ck("nested-zip-not-opened",spec["explicit_transport_bound_delta"]["nested_original621_zip"]["body_open_or_extraction_allowed"] is False)
old_provider=(P/"history/copy_original621_selected288.py").read_text()
oldf,newf=funcs(old_provider),funcs(provider)
ck("provider12functions",len(oldf)==len(newf)==12)
for name in ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"]:
 ck("literal-provider-utility-"+name,oldf[name]==newf[name])
pd=js(P/"source_delta.json");inverse=provider
for step in reversed(pd["stages"]):
 if step["kind"]=="literal":inverse=inverse.replace(step["after"],step["before"])
 else:
  mapping={v:k for k,v in step["mapping"].items()}
  inverse=re.sub(r"\b(?:"+"|".join(sorted(mapping,key=len,reverse=True))+r")\b",lambda m:mapping[m.group(0)],inverse)
ck("complete-provider-inverse",inverse==old_provider)
for t in plan["targets"]:
 p=C/t["source_file"];s=p.read_text();b=data(p)
 ck(t["module"]+"-source-pin",digest(b)==t["source_sha256"] and len(b)==t["source_bytes"] and gid(b)==t["source_git_blob"])
 imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)",s,re.M)
 ck(t["module"]+"-imports",imports==t["direct_imports"])
 audits=re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)",s,re.M)
 ck(t["module"]+"-audit-names",len(audits)==len(t["expected_audits"]) and all(a==e or e.endswith("."+a) for a,e in zip(audits,t["expected_audits"])))
 if t is not plan["targets"][0]:ck(t["module"]+"-literal-old-source",b==data(B/"controls"/t["source_file"]))
ck("exact27-source-bank",len(list((C/"source").glob("*.lean")))==27)
accepted={p["module"]:p for p in core["pairs"]};pending={t["module"]:t for t in plan["targets"]};seen=set();required=set()
def reach(m):
 if not m.startswith("P196.") or m in seen:return
 seen.add(m)
 if m in pending:
  for d in pending[m]["direct_imports"]:reach(d)
 else:
  required.add(m)
  for d in accepted[m]["imports"]:reach(d)
for m in pending:reach(m)
ck("exact-transitive291",required==emitted and len(required)==291)
ck("no-accepted-target",set(pending).isdisjoint(accepted))

delta=js(C/"complete_execution_inverse.json")
for row in delta["files"]:
 new=(C/row["path"]).read_text();old=(C/"history"/("original624_"+row["path"]+".txt")).read_text();inverse=new
 for step in reversed(row["stages"]):
  spans=([{"before":step["before"],"after":step["after"],"position_after":p} for p in step["positions_after"]] if step["kind"]=="literal" else step["matches"])
  for item in reversed(spans):
   pos=item["position_after"];after=item["after"]
   ck(row["path"]+"-inverse-span-"+str(pos),inverse[pos:pos+len(after)]==after)
   inverse=inverse[:pos]+item["before"]+inverse[pos+len(after):]
 ck(row["path"]+"-whole-inverse",inverse==old)
 ck(row["path"]+"-actual-baseline",old.encode()==data(B/"controls"/row["path"]))
 ck(row["path"]+"-new-pin",identity(C/row["path"],row["new"]))
for row in delta["unchanged_files"]:
 ck("unchanged-"+row["path"],data(C/row["path"])==data(B/"controls"/row["path"]) and identity(C/row["path"],row))
ck("all-native-resource-fields-literal",plan["resources"]==oldplan["resources"])
ck("native8GiB",plan["resources"]["rlimit_as_bytes"]==8589934592)
ck("native1200s",plan["resources"]["rlimit_cpu_seconds"]==plan["resources"]["subprocess_wall_timeout_seconds"]==1200)
ck("same-compiler-checker",all(plan["runtime"][k]==oldplan["runtime"][k] for k in ["root","lean","checker","lean_sha256","checker_sha256","installer_sha256"]))
manifest=js(C/"controls_manifest.json")
for row in manifest["files"]:ck("execution-file-"+row["path"],identity(C/row["path"],row))
ck("workflow-final-manifest",digest(data(C/"controls_manifest.json")) in workflow)
for name in manifest["python_asts"]:
 ast.parse((C/name).read_text());ck("ast-only-"+name,True)
provider_input=js(C/plan["providers"][0]["input_manifest_file"])
ck("provider-manifest-pin",digest(data(C/plan["providers"][0]["input_manifest_file"]))==plan["providers"][0]["input_manifest_sha256"])
for row in provider_input["files"]:ck("provider-attachment-"+row["path"],identity(P/row["path"],row))
for name in provider_input["python_asts"]:ast.parse((P/name).read_text());ck("provider-ast-only-"+name,True)
ck("provider-script-plan-pin",digest(data(P/plan["providers"][0]["script"]))==plan["providers"][0]["script_sha256"])
expected=plan["providers"][0]["receipt_expected"]
ck("receipt-291-582-583",expected["copied_pairs"]==expected["copied_source_files"]==expected["copied_object_files"]==291 and expected["opened_archive_member_bodies"]==583)
ck("receipt-byte-totals",expected["selected_pair_bytes"]==180314958 and expected["selected_bytes"]==740731536)
ck("receipt-current-artifact",expected["artifact_id"]==17929338815 and expected["artifact_run_id"]==51994212083 and expected["expected_zip_bytes"]==3864514010)
ck("receipt-core626",expected["core626_sha256"]==digest(data(C/"core626.json")))
ck("receipt-spec-pin",expected["copy_spec_sha256"]==digest(data(P/"copy624_spec.json")))
ck("runtime-plan-transport",plan["runtime"]["transport"]["kind"]=="ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP" and plan["runtime"]["transport"]["transport_artifact_id"]==17929338815)

ck("single-fresh-branch",re.findall(r"^      - (ci/[^\s]+)$",workflow,re.M)==[plan["activation_branch"]])
ck("attempt-one", "github.run_attempt == 1" in workflow)
ck("cancel-false", "cancel-in-progress: false" in workflow)
ck("read-permissions", "  contents: read\n  actions: read\n" in workflow)
ck("always-retention", "if: always()" in workflow and "include-hidden-files: true" in workflow and "compression-level: 0" in workflow)
parent="research/checkpoints/ffba-left-tail-verified52"
control_dir="native627-trailing-pairs-runtime-controls-20261223"
provider_dir="original624-selected291-byte-provider-20261223"
ck("exact-two-sparse-checkout-siblings", workflow.count("            "+parent+"/"+control_dir+"\n")==1 and workflow.count("            "+parent+"/"+provider_dir+"\n")==1)
ck("provider-sibling-name", plan["providers"][0]["packet_directory"]==provider_dir and provider_input["provider_prefix"]==parent+"/"+provider_dir)
paths=plan["paths"]
roots=[paths["preflight_work_child"],paths["provider_work_children"]["original624"],paths["runtime_work_child"],paths["new_target_work_child"]]
for root in roots:ck("always-upload-"+root,("            $"+"{{ runner.temp }}/"+root+"\n") in workflow)
ck("no-current-reassessment",plan["authority"]["current_assessment_reexecuted"] is False)
ck("no-accepted-replay",plan["acceptance"]["recompile_accepted"] is False and plan["acceptance"]["replay_accepted"] is False and plan["acceptance"]["accepted_compile_or_checker_targets"]==[])
auth=js(ROOT/"native627/preparation/transport_bound_authorization.json")
ck("root-specific-bound",auth["artifact_bytes"]==auth["expanded_member_total_bound"]==pc["ARTIFACT_BYTES"] and auth["artifact_sha256"]==pc["ARTIFACT_SHA"])
ck("root-no-execution-authority",auth["download_authorized_to_repair_agent"] is False and auth["activation_authorized_to_repair_agent"] is False)
inventory=js(C/"inherited60_workflow_inventory.json")
ck("60-inherited-workflow-identities",inventory["count"]==len(inventory["files"])==60 and len({r["path"] for r in inventory["files"]})==60)
ck("no-fresh-trigger-claim",inventory["full_old_trigger_body_review_claim"] is False and inventory["final_candidate_review_owner"]=="Root")
migration.update({
 "accepted_ordinals":(acceptance["accepted_ordinals"],[624,625,626]),
 "selected_pairs":(len(selected),291),
 "source_object_files":(len(selected)*2,582),
 "opened_selected_bodies":(len(selected)*2+1,583),
 "target_count":(len(plan["targets"]),27),
 "audit_count":(sum(len(t["expected_audits"]) for t in plan["targets"]),109),
 "future_copy_destination":(paths["provider_work_children"]["original624"],"p196_native627_original624_copy291")})
checklist={"schema":"p196-native627-field-by-field-migration-checklist/v1",
 "status":"PASS" if all(a==e for a,e in migration.values()) else "FAIL",
 "fields":[{"field":k,"actual":a,"expected":e,"pass":a==e} for k,(a,e) in migration.items()],
 "retained_source_root_distinction":"The original624 workflow retained runtime under original621_copy288. Its name is historical and remains literal. The future destination is native627_original624_copy291.",
 "runtime_authority_distinction":"The original runtime archive retains artifact17860608186/run51818078399; the enclosing original624 transport is artifact17929338815/run51994212083.",
 "unchanged_native_resources":plan["resources"],
 "source_computation":"Read-only JSON, text, AST and hash evaluation. No subject import or execution."}
out=ROOT/"native627/preparation"
(out/"scope_migration_checklist.json").write_text(json.dumps(checklist,indent=2)+"\n")
failed=[c for c in checks if not c["pass"]]
report={"schema":"p196-native627-author-source-data-validation/v1","status":"PASS" if not failed else "FAIL",
 "check_count":len(checks),"failed":failed,"checks":checks,
 "method":"Independent text, metadata, AST and identity checks only. No provider, runtime, preflight, builder or project module was imported or executed.",
 "execution":{"provider":0,"payload":0,"archive":0,"native":0,"compiler":0,"checker":0,"original_log":0,"ref":0,"workflow_activation":0}}
(out/"author_validation.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"failed":failed},indent=2))
raise SystemExit(bool(failed))
