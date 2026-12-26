#!/usr/bin/env python3
"""Independent data-only native624 review. Never imports project controls."""
from pathlib import Path
import ast,hashlib,json,re
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91/native624")
O=Path("/workspace/scratch/ffba608bf883/ffba_recovery91/native624_tail_peer")
checks=[]
def ck(n,v):checks.append({"name":n,"pass":bool(v)})
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def raw(p):return (R/p).read_bytes()
def txt(p):return raw(p).decode()
def js(p):return json.loads(raw(p))
def ident(b,p,n):
 ck(n+"/bytes",len(b)==p["bytes"]);ck(n+"/sha256",sha(b)==p["sha256"])
 if p.get("git_blob",p.get("computed_git_blob")):ck(n+"/git",git(b)==p.get("git_blob",p.get("computed_git_blob")))
def funcs(s):
 ls=s.splitlines(keepends=True)
 return {n.name:"".join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def sections(s):
 ms=list(re.finditer(r"^def (\w+)\(",s,re.M));d={"header":s[:ms[0].start()]}
 for i,m in enumerate(ms):d[m[1]]=s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)]
 return d
def edits(s,rows,label):
 for i,x in enumerate(rows):
  ck(label+"/"+str(i),s.count(x["before"])==x["occurrences"]);s=s.replace(x["before"],x["after"])
 return s
b=js("LOCAL_BINDING.json")
ck("frozen_binding",sha(raw("LOCAL_BINDING.json"))=="001aca217f6a2dcef3a9ebfcdf24ad04311248d531053fcee3de4e3bbb0330a9")
seen=set();total=0;readbacks=[]
for x in b["files"]:
 p=x["section"]+"/"+x["path"];q=R/p;y=raw(p)
 ck("bound_path/"+p,q.is_file() and not q.is_symlink() and R in q.parents and p not in seen)
 ident(y,x,"bound/"+p);seen.add(p);total+=len(y)
 readbacks.append({"path":p,"bytes":len(y),"sha256":sha(y),"git_blob":git(y)})
ck("complete82",len(seen)==82 and total==4875741)
plan=js("controls/target_plan.json");oldplan=js("provider/original621_target_plan.json")
core=js("controls/core623.json");closure=js("controls/accepted288_closure.json")
sel=js("provider/selected288_pairs.json");prior=js("provider/prior_selected285_pairs.json")
spec=js("provider/copy621_spec.json");catalog=js("controls/provider_catalog.json")
acc=js("provider/original621_acceptance.json");auth={x["module"]:x for x in core["pairs"]}
ck("core623",len(auth)==len(core["pairs"])==core["accepted_count"]==623)
ck("core_duplicate_literal",raw("controls/core623.json")==raw("provider/core623.json"))
ck("acceptance_duplicate_literal",raw("provider/original621_acceptance.json")==raw("controls/adopted_authority/current_native_acceptance.json"))
ck("accepted_prefix_only",acc["accepted_ordinals"]==[621,622,623] and acc["new_pairs"]==core["pairs"][620:] and acc["whole_batch_passed"] is False)
pmap={x["module"]:x for x in prior};nmap={x["module"]:x for x in acc["successful_targets"]};op={x["module"]:x for x in oldplan["targets"][:3]}
ck("exact285plus3",len(prior)==285 and len(sel)==288 and len(nmap)==3 and set(pmap).isdisjoint(nmap) and {x["module"] for x in sel}==set(pmap)|set(nmap))
emitted=set();last=0;pairbytes=0;paths=set()
for x in sel:
 m=x["module"];o=x["ordinal"];n="pair/"+str(o);isnew=m in nmap
 ck(n+"/order",last<o<=623 and m not in emitted and core["pairs"][o-1]["module"]==m);last=o
 ck(n+"/tuple",all(x[k]==auth[m][k] for k in ("module","imports","source_sha256","object_sha256")))
 ck(n+"/closure",all(not d.startswith("P196.") or d in emitted for d in x["imports"]))
 ck(n+"/provenance",x["provenance"]==("ORIGINAL621_ACCEPTED_PREFIX_TARGET" if isnew else "ORIGINAL621_SELECTED285_INPUT"))
 if isnew:
  a=nmap[m];cmd=a["original_builder_result"]["steps"][0]["command"]
  ck(n+"/new_origin",o==620+a["position"] and all(x[k]==a[k] for k in ("source_sha256","object_sha256")) and cmd[-3]=="-o" and a["object_path"]==cmd[-2])
 else:ck(n+"/prior_tuple",all(x[k]==pmap[m][k] for k in ("ordinal","module","imports","source_sha256","object_sha256")))
 for k,e in [("source",".lean"),("object",".olean")]:
  z=x[k];relative=m.replace(".","/")+e;suffix="p196_native621_k7_same_c/lean/"+relative
  size=(op[m]["source_bytes"] if k=="source" else nmap[m]["object_bytes"]) if isnew else pmap[m][k]["bytes"]
  ck(n+"/"+k+"/paths",z["relative"]==relative and z["archive_suffix"]==suffix and z["original_absolute_path"]=="/home/runner/work/_temp/"+suffix and relative not in paths)
  ck(n+"/"+k+"/bytes",z["bytes"]==size and 0<size<=67108864 and z["sha256"]==x[k+"_sha256"])
  ck(n+"/"+k+"/unobserved_readonly",z["mode"]=="0444" and z["full_archive_member"] is None)
  paths.add(relative);pairbytes+=size
 emitted.add(m)
ck("pair_total",pairbytes==173040532 and len(paths)==576)
ck("provider_catalog",catalog["providers"]["original621"]==sel and catalog["union_pairs"]==catalog["selected_pairs"]==288 and catalog["excluded_superset_modules"]==[])
rt=spec["auxiliary_runtime_archive"]
ck("runtime_exact",rt["bytes"]==560416578 and rt["sha256"]=="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38" and rt["mode"]=="0444")
ck("577_bodies",spec["opened_member_body_limit"]==577 and pairbytes+rt["bytes"]==spec["selected_total_bytes"]==733457110)
ck("exact_transport_limit",spec["artifact"]["id"]==17926018862 and spec["artifact"]["size_in_bytes"]==spec["guards"]["max_archive_expanded_bytes"]==2941267084)
ck("old_member_limits",spec["guards"]["max_archive_members"]==10000 and spec["guards"]["max_accepted_source_or_object_member_bytes"]==67108864)
ck("disk_guard",spec["guards"]["transport_disk_free_minimum_bytes"]==2941267084+733457110+67108864)

ck("old33_127",len(oldplan["targets"])==33 and sum(len(t["expected_audits"]) for t in oldplan["targets"])==127)
ck("new30_117",len(plan["targets"])==30 and sum(len(t["expected_audits"]) for t in plan["targets"])==117)
ck("old5_through33_literal",plan["targets"][1:]==oldplan["targets"][4:])
ck("repair_same_interface",plan["targets"][0]["module"]==oldplan["targets"][3]["module"] and plan["targets"][0]["direct_imports"]==oldplan["targets"][3]["direct_imports"] and plan["targets"][0]["expected_audits"]==oldplan["targets"][3]["expected_audits"])
ck("repair8898",plan["targets"][0]["source_sha256"]=="88986b83724100d6128ee9a15ab53632d518fd17bca591812b404b60c6b9720d")
ck("resources_literal",plan["resources"]==oldplan["resources"])
ck("proof_limits",plan["resources"]["rlimit_as_bytes"]==8589934592 and plan["resources"]["rlimit_cpu_seconds"]==plan["resources"]["subprocess_wall_timeout_seconds"]==1200 and plan["resources"]["lean_threads"]==1)
reach=set()
def visit(m):
 if not m.startswith("P196.") or m in reach:return
 ck("dependency_known/"+m,m in auth)
 if m not in auth:return
 reach.add(m)
 for c in auth[m]["imports"]:visit(c)
priornew=set();targetbytes=0;targetrows=[]
for i,t in enumerate(plan["targets"],1):
 y=raw("controls/"+t["source_file"]);s=y.decode();m=t["module"]
 ident(y,{"bytes":t["source_bytes"],"sha256":t["source_sha256"],"git_blob":t["source_git_blob"]},"target/"+str(i))
 imports=re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",s,re.M)
 audits=[];blocks=[]
 for line in s.splitlines():
  mm=re.fullmatch(r"(namespace|section)(?:\s+([A-Za-z_][A-Za-z_0-9.']*))?\s*",line)
  if mm:blocks.append((mm[1],mm[2] or ""));continue
  mm=re.fullmatch(r"end(?:\s+([A-Za-z_][A-Za-z_0-9.']*))?\s*",line)
  if mm and blocks:
   kind,name=blocks.pop();ck("target/"+str(i)+"/scope_close/"+name,mm[1] is None or mm[1]==name);continue
  mm=re.fullmatch(r"#print\s+axioms\s+(\S+)\s*",line)
  if mm:
   n=mm[1];prefix=".".join(z for k,z in blocks if k=="namespace")
   audits.append(n if n.startswith("UniformCapLeftTailDynamics.") else (prefix+"."+n if prefix else n))
 ck("target/"+str(i)+"/imports",imports==t["direct_imports"])
 ck("target/"+str(i)+"/audits",audits==t["expected_audits"] and len(audits)==len(set(audits)))
 ck("target/"+str(i)+"/unaccepted",m not in auth and m not in priornew)
 ck("target/"+str(i)+"/path",t["source_file"]=="source/"+m.split(".")[-1]+".lean")
 for c in imports:
  if c not in priornew:visit(c)
 priornew.add(m);targetbytes+=len(y)
 targetrows.append({"position":i,"original_position":i+3,"module":m,"sha256":sha(y),"bytes":len(y),"audits":audits})
ck("derived_actual288",reach==emitted and len(reach)==288)
keys=("module","imports","source_sha256","object_sha256")
ck("closure_exact_tuples",[{k:x[k] for k in keys} for x in closure["pairs"]]==[{k:x[k] for k in keys} for x in sel])
ck("target_total_bytes",targetbytes==394876)
selection=js("controls/source_selection.json")
ck("selection_header",selection["target_count"]==30 and selection["expected_audits"]==117 and selection["accepted_input_count"]==288 and selection["source_bytes"]==394876)
for i,(x,t) in enumerate(zip(selection["ordered_targets"],plan["targets"]),1):
 ck("selection/"+str(i),x["position"]==i and x["original_position"]==i+3 and all(x[k]==t[k] for k in ("module","source_sha256","source_bytes","source_git_blob","expected_audits","source_file")) and x["imports"]==t["direct_imports"])
man=js("controls/controls_manifest.json");pm=js("controls/provider_inputs/original621.json")
for section,mm in [("controls",man),("provider",pm)]:
 for row in mm["files"]:ident(raw(section+"/"+row["path"]),row,"manifest/"+section+"/"+row["path"])
 for p in mm["python_asts"]:
  ast.parse(txt(section+"/"+p),filename=p);ck("ast_only/"+section+"/"+p,True)
for p,pin in spec["input_pins"].items():ident(raw("provider/"+p),pin,"spec/"+p)
delta=js("controls/control_delta.json")
oldh=txt("provider/evidence/original_run_new_targets.py.txt");newh=txt("controls/run_new_targets.py")
parts=sections(oldh);undo=[]
for i,x in enumerate(delta["harness_literal_substitutions"]):
 k=x["section"];a,z=x["before"],x["after"];positions=[m.start() for m in re.finditer(re.escape(a),parts[k])]
 ck("harness_edit/"+str(i),len(positions)==x["occurrences"])
 current_positions=[pos+j*(len(z)-len(a)) for j,pos in enumerate(positions)]
 undo.append((k,a,z,current_positions));parts[k]=parts[k].replace(a,z)
ck("harness_complete_forward","".join(parts.values())==newh)
parts=sections(newh)
for k,a,z,positions in reversed(undo):
 for pos in reversed(positions):
  ck("harness_inverse_position/"+k+"/"+str(pos),parts[k][pos:pos+len(z)]==z)
  parts[k]=parts[k][:pos]+a+parts[k][pos+len(z):]
ck("harness_complete_inverse","".join(parts.values())==oldh)
oldr=txt("provider/evidence/original_restore_runtime36.py.txt");newr=txt("controls/restore_runtime36.py")
oldw=txt("provider/evidence/original_workflow.yml.txt");neww=txt("controls/workflow.template.yml.txt")
for label,old,new,rows in [("runtime",oldr,newr,delta["runtime_literal_substitutions"]),("workflow",oldw,neww,delta["workflow_literal_substitutions"])]:
 ck(label+"/forward",edits(old,rows,label)==new);back=new
 for x in reversed(rows):back=back.replace(x["after"],x["before"])
 ck(label+"/inverse",back==old)
pd=js("provider/source_delta.json");oldp=txt("provider/history/copy_original616_selected285.py");newp=txt("provider/copy_original621_selected288.py")
forward=oldp
for i,x in enumerate(pd["changed_complete_sections"]):
 a=x["complete_baseline_text"];z=x["complete_current_text"]
 ident(a.encode(),x["baseline"],"provider_delta/"+str(i)+"/old");ident(z.encode(),x["current"],"provider_delta/"+str(i)+"/new")
 ck("provider_delta/"+str(i)+"/unique",forward.count(a)==1);forward=forward.replace(a,z,1)
ck("provider_whole_forward",forward==newp)
back=newp
for x in reversed(pd["changed_complete_sections"]):back=back.replace(x["complete_current_text"],x["complete_baseline_text"],1)
ck("provider_whole_inverse",back==oldp)
of,nf=funcs(oldp),funcs(newp)
ck("provider12_bodies",len(nf)==12)
for x in pd["unchanged_complete_sections"]:ck("provider_literal_utility/"+x["section"],of[x["section"]]==nf[x["section"]])

inverse=js("controls/complete_execution_inverse.json")
ck("inverse_exact_file",len(raw("controls/complete_execution_inverse.json"))==1208098 and sha(raw("controls/complete_execution_inverse.json"))=="07aeddf212fd0a441b0613116f2de1ecb2cbbd17193b32fafa6f3067feba0388")
ck("inverse_counts",inverse["baseline_file_count"]==50 and inverse["current_file_count"]==47 and len(inverse["unchanged_files"])==36 and len(inverse["changed_files"])==11 and len(inverse["removed_files"])==3 and inverse["added_files"]==[])
baseline={};current=set()
for x in inverse["unchanged_files"]:
 p=x["path"];y=raw("controls/"+p);ident(y,x,"inverse_unchanged/"+p);baseline[p]=y;current.add(p)
for x in inverse["changed_files"]:
 p=x["baseline_path"];y=x["complete_baseline_text"].encode();ident(y,x["baseline"],"inverse_baseline/"+p)
 ident(raw("controls/"+x["current_path"]),x["current"],"inverse_current/"+x["current_path"]);baseline[p]=y;current.add(x["current_path"])
for x in inverse["removed_files"]:
 y=x["complete_original_text"].encode();ident(y,x,"inverse_removed/"+x["path"]);baseline[x["path"]]=y
bm=json.loads(baseline["controls_manifest.json"])
ck("baseline_manifest_exact",sha(baseline["controls_manifest.json"])==inverse["baseline_manifest_sha256"]=="9b25c2cb82e1605451b1604d90a25534524f2ebfcb5aa1d7f39f1d4e6fa15b6d")
ck("baseline50_current47",len(baseline)==50 and len(current)==47 and set(baseline)=={"controls_manifest.json"}|{x["path"] for x in bm["files"]} and current=={"controls_manifest.json"}|{x["path"] for x in man["files"]})
for x in bm["files"]:ident(baseline[x["path"]],x,"baseline_manifest/"+x["path"])
ck("actual33_baseline",baseline["target_plan.json"]==raw("provider/original621_target_plan.json") and inverse["baseline_commit"]==plan["reuse_history"]["baseline_candidate_commit"]=="e6f5ed05b0e50c219984975546a579cf6101062e")
bc=json.loads(baseline["core620.json"]);ck("core620_prefix_literal",bc["pairs"]==core["pairs"][:620])
ap=js("controls/action_pins.json")
ck("workflow_actions",re.findall(r"uses: actions/checkout@([0-9a-f]{40})",neww)==[ap["checkout"]["object"]["sha"]] and re.findall(r"uses: actions/upload-artifact@([0-9a-f]{40})",neww)==[ap["upload_artifact"]["object"]["sha"]])
for x in ["ref: "+"$"+"{{ github.sha }}","persist-credentials: false","contents: read","actions: read","github.run_attempt == 1","if: always()","include-hidden-files: true","compression-level: 0","retention-days: 90"]:ck("workflow_clause/"+x,x in neww)
ck("workflow_branch",neww.count("ci/ffba-three-same-j-repair624-20261223")==2 and "workflow_dispatch:" not in neww)
ck("workflow_budgets",[int(x) for x in re.findall(r"timeout-minutes: (\d+)",neww)]==[120,10,5,10,25,45,15])
for child in ["p196_native624_preflight","p196_native624_original621_copy288","p196_native624_runtime36_restore","p196_native624_three_same_j_remaining"]:
 ck("always_upload/"+child,"$"+"{{ runner.temp }}/"+child in neww.split("if: always()",1)[1])
ck("workflow_controls_complete",all(x in neww for x in ["native624-three-same-j-runtime-controls-20261223","original621-selected288-byte-provider-20261223","/dev/shm/p196-native-runtime36-files_manifest.json","/dev/shm/p196-native-runtime36-install-receipt.json"]))
builder=txt("controls/trusted_build.py")
ck("trusted_builder_exact",sha(builder.encode())=="28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00")
for x in ["resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3)","resource.RLIMIT_CPU, (1200, 1200)","timeout=1200","'-j1'"]:ck("unchanged_builder_guard/"+x,x in builder)
for x in ["sys.argv = [str(helper_path)]",'builder.ENV.pop("P196_GITHUB_TOKEN", None)','builder.ENV.pop("GITHUB_TOKEN", None)','"accepted_compile_targets": []','"accepted_checker_targets": []','"staged_pairs_after"','"sources_after"','"tools_after"','"completed_objects_after"','"provider_evidence_after"']:
 ck("harness_source_clause/"+x,x in newh)
ck("provider_one_download",newp.count("module.download_artifact(")==1)
ck("provider_no_extractall","extractall" not in newp and "subprocess" not in newp)
for x in ['MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES','MAX_MEMBER = 64 * 1024 * 1024','receipt["selected_bytes"] == MAX_TOTAL','file_sha(download) == ARTIFACT_SHA','destination.open("xb")']:
 ck("provider_source_clause/"+x,x in newp)
ck("runtime_no_download","download_artifact(" not in newr and "requests." not in newr)
ck("final_trigger_owner",plan["scope_revision"]["final_candidate_and59_trigger_authentication"]=="PENDING_ROOT_ONLY" and b["candidate"]["inherited_workflows"]==59 and b["candidate"]["ref_created"] is False)
O.mkdir(parents=True,exist_ok=True)
def write(n,d):(O/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+"\n")
failures=[x for x in checks if not x["pass"]]
result={"schema":"p196-native624-tail-data-validation/v1","date":"2026-12-23","status":"PASS" if not failures else "FAIL_REVIEWER_DATA_CHECK","checks":len(checks),"failures":failures,"all_checks":checks,"scope":{"targets":30,"audits":117,"accepted_inputs":288,"authority":623,"bound_files":len(readbacks),"bound_bytes":total},"execution":{"project_control_imports":0,"provider_calls":0,"downloads":0,"compiler_calls":0,"checker_calls":0,"original_log_reads":0,"ref_actions":0,"mode":"Independent standard-library data checks and Python AST parsing only."}}
write("validation.json",result);write("input_readbacks.json",readbacks);write("target_order.json",targetrows)
print(json.dumps({"status":result["status"],"checks":len(checks),"failures":failures,"bound_files":len(readbacks),"bound_bytes":total,"targets":len(targetrows),"audits":sum(len(x["audits"]) for x in targetrows),"derived_accepted":len(reach)}))
