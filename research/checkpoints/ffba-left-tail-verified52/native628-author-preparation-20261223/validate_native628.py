"""Data/AST validation only; never import or execute a subject."""
from pathlib import Path
import ast, hashlib, json, re
BASE=Path(__file__).resolve().parents[2]
ROOT=BASE/"native628"
OLD=BASE/"native627"
checks=[]

def check(ok,name):
    checks.append({"name":name,"pass":bool(ok)})

def raw(p): return p.read_bytes()
def txt(p): return p.read_text()
def read(p): return json.loads(txt(p))
def ident(v):
    b=v.encode() if isinstance(v,str) else v
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def fn(s,n):
    a=next(x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef) and x.name==n)
    return ast.get_source_segment(s,a)
def const(s):
    out={}
    for n in ast.parse(s).body:
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
            try: out[n.targets[0].id]=ast.literal_eval(n.value)
            except (ValueError,TypeError): pass
    return out
def inverse(a,b,d,label):
    check(ident(a)==d["before"] and ident(b)==d["after"],label+": endpoint identities")
    f=a.splitlines(keepends=True); r=b.splitlines(keepends=True); ok=len(f)==len(r)
    for e in d["edits"]:
        i=e["line"]-1
        ok=ok and f[i]==e["before"] and r[i]==e["after"]
        f[i],r[i]=e["after"],e["before"]
    check(ok and "".join(f)==b and "".join(r)==a,label+": exact whole inverse")

core=read(ROOT/"controls/core627.json"); plan=read(ROOT/"controls/target_plan.json")
closure=read(ROOT/"controls/accepted292_closure.json")
selected=read(ROOT/"provider/selected292_pairs.json")
catalog=read(ROOT/"controls/provider_catalog.json"); spec=read(ROOT/"provider/copy627_spec.json")
accept=read(ROOT/"provider/original627_acceptance.json")
oldplan=read(OLD/"controls/target_plan.json"); oldsel=read(OLD/"provider/selected291_pairs.json")
oldclosure=read(OLD/"controls/accepted291_closure.json")
authority={r["module"]:(i+1,r) for i,r in enumerate(core["pairs"])}
check(len(authority)==len(core["pairs"])==core["accepted_count"]==627,"Exact627 cardinality")
check(ident(raw(ROOT/"controls/core627.json"))["sha256"]=="acec0d9ccfe133b9ed33e03aaf939a7deb3dc392b9c9379c54d4ee656e572e3f","Current627 hash")
check(core["pairs"][:-1]==read(OLD/"controls/core626.json")["pairs"],"Literal old626 authority")
check(plan["targets"][1:]==oldplan["targets"][2:],"Literal old627 targets3-27 records")
check(len(plan["targets"])==len({t["module"] for t in plan["targets"]})==26,"26 unique new targets")
check(sum(len(t["expected_audits"]) for t in plan["targets"])==107,"107 exact audits")
check(sum(t["source_bytes"] for t in plan["targets"])==341281,"341281 new source bytes")
check(plan["targets"][0]["source_sha256"]=="567c25f926138a4eb689d61c98c3c5d0ff290ecc8dbb04ec9bd866e3f2ed651c","Repaired567c first")
check(closure["pairs"][:-1]==oldclosure["pairs"],"Literal old291 selected tuple prefix")
check(len(closure["pairs"])==len(selected)==292 and closure["pairs"][-1]["ordinal"]==627,"Only627 added")
prior=set(); reachable=set()
def visit(m):
    if not m.startswith("P196.") or m in reachable: return
    check(m in authority,"Accepted dependency "+m)
    if m not in authority: return
    reachable.add(m)
    for d in authority[m][1]["imports"]: visit(d)
for i,t in enumerate(plan["targets"]):
    s=txt(ROOT/"controls"/t["source_file"]); p=ident(s)
    check(p=={"bytes":t["source_bytes"],"sha256":t["source_sha256"],"git_blob":t["source_git_blob"]},"Target bytes "+str(i+1))
    imports=re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",s,re.M)
    check(imports==t["direct_imports"],"Target imports "+str(i+1))
    audits=re.findall(r"^#print axioms[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",s,re.M)
    check(len(audits)==len(t["expected_audits"]) and all(a.endswith("."+b) or a==b for a,b in zip(t["expected_audits"],audits)),"Target named audits "+str(i+1))
    check("set_option autoImplicit false" in s and "set_option maxHeartbeats 4000000" in s,"Target options "+str(i+1))
    check(t["module"] not in authority and t["module"] not in prior,"No accepted or duplicate target "+str(i+1))
    if i: check(raw(ROOT/"controls"/t["source_file"])==raw(OLD/"controls"/t["source_file"]),"Literal old source "+str(i+1))
    for d in imports:
        if d not in prior: visit(d)
    prior.add(t["module"])
check(reachable=={r["module"] for r in closure["pairs"]},"Exact transitive closure")
check(catalog["providers"]["original627"]==selected and catalog["union_pairs"]==catalog["selected_pairs"]==292 and catalog["excluded_superset_modules"]==[],"Exact provider selection")
emitted=set(); old_by={r["module"]:r for r in oldsel}; total=0
for row,pair in zip(selected,closure["pairs"]):
    n=row["ordinal"]
    check({k:row[k] for k in pair}==pair and (n,{k:pair[k] for k in ("module","imports","source_sha256","object_sha256")})==authority[row["module"]],"Current tuple "+str(n))
    check(all(not d.startswith("P196.") or d in emitted for d in row["imports"]),"Dependency order "+str(n))
    emitted.add(row["module"])
    check(row["original_location"]=="p196_native627_trailing_pairs_remaining/lean","Original627 root "+str(n))
    check(row["provenance"]==("ORIGINAL627_ACCEPTED_PREFIX_TARGET" if n==627 else "ORIGINAL627_SELECTED291_INPUT"),"Provenance "+str(n))
    for kind,ext in (("source",".lean"),("object",".olean")):
        q=row[kind]; suffix="p196_native627_trailing_pairs_remaining/lean/"+row["module"].replace(".","/")+ext
        check(q["archive_suffix"]==suffix and q["original_absolute_path"]=="/home/runner/work/_temp/"+suffix and q["full_archive_member"] is None,"Exact unobserved suffix "+str(n)+"/"+kind)
        check(q["relative"]==row["module"].replace(".","/")+ext and q["sha256"]==row[kind+"_sha256"] and q["mode"]=="0444" and 0<q["bytes"]<=67108864,"Member identity/limit "+str(n)+"/"+kind)
        if n!=627: check(all(q[k]==old_by[row["module"]][kind][k] for k in ("relative","bytes","sha256","mode")),"Preserved old bytes "+str(n)+"/"+kind)
        total+=q["bytes"]
check(total==181483281 and total+560416578==741899859,"Exact selected byte totals")
check(accept["accepted_ordinals"]==[627] and accept["previous_accepted_count"]==626 and accept["accepted_count"]==627 and len(accept["successful_targets"])==1 and accept["failed_target"]["position"]==2 and accept["new_pairs"]==core["pairs"][626:627],"Exact one accepted original prefix")
last=selected[-1]; original=accept["successful_targets"][0]
check(last["source"]["bytes"]==oldplan["targets"][0]["source_bytes"]==15963 and last["object"]["bytes"]==original["object_bytes"]==1152360,"Accepted627 body sizes")
check(last["source"]["original_absolute_path"]==original["original_builder_result"]["source"] and last["object"]["original_absolute_path"]==original["object_path"] and last["object"]["sha256"]==original["object_sha256"],"Accepted627 original paths/hash")
for name,pin in spec["input_pins"].items(): check(ident(raw(ROOT/"provider"/name))==pin,"Provider input "+name)
manifest=read(ROOT/"controls/controls_manifest.json")
for r in manifest["files"]:
    p=ident(raw(ROOT/"controls"/r["path"]))
    check(p["bytes"]==r["bytes"] and p["sha256"]==r["sha256"],"Execution input "+r["path"])
pm=read(ROOT/"controls/provider_inputs/original627.json")
for r in pm["files"]: check(ident(raw(ROOT/"provider"/r["path"]))=={k:r[k] for k in ("bytes","sha256","git_blob")},"Provider sibling "+r["path"])
check({r["path"] for r in pm["files"]}==set(spec["input_pins"])|{"copy627_spec.json","copy_original627_selected292.py"},"Complete sparse sibling closure")
for section,names in [("controls",manifest["python_asts"]),("provider",pm["python_asts"])]:
    for name in names:
        ast.parse(txt(ROOT/section/name),filename=name)
        check(True,"Subject AST only "+section+"/"+name)

provider=txt(ROOT/"provider/copy_original627_selected292.py"); oldprovider=txt(OLD/"provider/copy_original624_selected291.py"); pc=const(provider)
for name,want in {
 "ARTIFACT_ID":17931748875,"ARTIFACT_BYTES":4794640486,
 "ARTIFACT_SHA":"3a38b6b211b7a5e87d724cb895c703a0cec59622d2b148f441ff38f96f7e22c8",
 "CORE_SHA":ident(raw(ROOT/"controls/core627.json"))["sha256"],
 "SPEC_SHA":ident(raw(ROOT/"provider/copy627_spec.json"))["sha256"],
 "PAIR_BYTES":181483281,"MAX_TOTAL":741899859,"RUNTIME_BYTES":560416578,
 "MAIN_ROOT":"p196_native627_trailing_pairs_remaining/lean",
 "RUNTIME_SUFFIX":"p196_native627_original624_copy291/runtime/P196_Completion36_Runtime_51818078399.zip",
 "ORIGINAL_HEAD":"2d43c20a4df3cec55ac5c0718f47bcb8999dabb9"}.items():
    check(pc[name]==want,"Provider constant "+name)
for name in ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"]:
    check(fn(provider,name)==fn(oldprovider,name),"Literal provider utility "+name)
for snippet in [
 'acceptance["accepted_ordinals"] == [627]','core["pairs"][626:627]',
 'len(originals) == 1','plan["targets"][:1]','acceptance["failed_target"]["position"] == 2',
 'prior_spec["selected_pair_bytes"] == 180314958',
 '"ORIGINAL627_SELECTED291_INPUT": 291, "ORIGINAL627_ACCEPTED_PREFIX_TARGET": 1',
 'len(selected) == spec["selected_pairs"] == 292','spec["selected_source_object_members"] == 584',
 'spec["opened_member_body_limit"] == 585','plan["providers"][0]["id"] == "original624"',
 'download = work / "P196_Original627_52000184635.zip"',
 'PASS_BYTE_COPY_ORIGINAL627_SELECTED292_AND_RUNTIME_ONLY','expected["mode"] == "0444"','runtime["mode"] == "0444"']:
    check(snippet in provider,"Provider migration clause "+snippet)
inverse(oldprovider,provider,read(ROOT/"provider/source_delta.json")["line_inverse"],"Provider")
check(spec["guards"]["max_archive_expanded_bytes"]==spec["artifact"]["size_in_bytes"]==4794640486 and spec["guards"]["max_archive_members"]==10000 and spec["guards"]["max_accepted_source_or_object_member_bytes"]==67108864 and spec["guards"]["transport_disk_free_minimum_bytes"]==5603649209,"Exact authorized transport limits")
check(spec["member_identity"]["full_zip_prefix_observed"] is False and spec["member_identity"]["crc32_observed"] is False,"No fabricated prefix/CRC")
check(plan["resources"]==oldplan["resources"],"All native resource guards literal")
ed=read(ROOT/"preparation/execution_delta.json")
for name in ["run_new_targets.py","restore_runtime36.py"]:
    now=txt(ROOT/"controls"/name); old=txt(OLD/"controls"/name)
    inverse(old,now,ed["files"][name],name)
    check(const(now)["PLAN_SHA"]==ident(raw(ROOT/"controls/target_plan.json"))["sha256"],name+": plan hash")
for name in ed["unchanged_execution_files"]:
    check(raw(ROOT/"controls"/name)==raw(OLD/"controls"/name),"Literal executed tool "+name)
harness=txt(ROOT/"controls/run_new_targets.py"); runtime=txt(ROOT/"controls/restore_runtime36.py")
for snippet in ['== 181483281','len(actual_staged) == 584','== 26','== 107',
 'all292_provider_pairs_runtime_zip_and_receipts_unchanged',
 'all292_and26_sources_tools_and_verified_prefix_unchanged',
 'PASS_26_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING',
 '"completed_targets": report["completed_targets"]','"original_result_sha256": sha(output)',
 '"ORIGINAL627_PROVIDER_SAVED_RUNTIME_ZIP"']:
    check(snippet in harness,"Harness migration "+snippet)
check('rec["transport_artifact_id"] = 17931748875' in runtime and '"ORIGINAL627_PROVIDER_SAVED_RUNTIME_ZIP"' in runtime,"Runtime actual transport")
p=plan["providers"][0]
check(p["receipt_expected"]["status"] in provider,"Provider and consumer PASS status")
check(p["script_sha256"]==ident(provider)["sha256"] and p["input_manifest_sha256"]==ident(raw(ROOT/"controls/provider_inputs/original627.json"))["sha256"],"Provider plan pins")
check(plan["authority"]["closure_sha256"]==ident(raw(ROOT/"controls/accepted292_closure.json"))["sha256"] and plan["provider_catalog"]["sha256"]==ident(raw(ROOT/"controls/provider_catalog.json"))["sha256"],"Closure/catalog pins")
workflow=txt(ROOT/"controls/workflow.template.yml.txt"); oldworkflow=txt(OLD/"controls/workflow.template.yml.txt")
wd=ed["files"]["workflow.template.yml.txt"]; excluded=wd["upload_only_insertion"]
check(workflow.count(excluded)==1 and workflow.count("\n            !")==1,"One literal upload exclusion")
inverse(oldworkflow,workflow.replace(excluded,""),wd["metadata_line_inverse_before_single_insertion"],"Workflow metadata")
check(excluded=="            !$"+"{{ runner.temp }}/p196_native628_original627_copy292/P196_Original627_52000184635.zip\n","Exact provider destination excluded")
for snippet in ["if: always()","compression-level: 0","include-hidden-files: true","retention-days: 90",
 "persist-credentials: false","fetch-depth: 1","contents: read","actions: read","github.run_attempt == 1",
 "actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"]:
    check(snippet in workflow and snippet in oldworkflow,"Literal workflow protection "+snippet)
check(re.findall(r"timeout-minutes: ([0-9]+)",workflow)==re.findall(r"timeout-minutes: ([0-9]+)",oldworkflow),"All workflow timeouts literal")
check(workflow.count(plan["activation_branch"])==2,"Exact push and job branch")
check(ident(raw(ROOT/"controls/controls_manifest.json"))["sha256"] in workflow,"Workflow manifest pin")
inventory=read(ROOT/"controls/inherited61_workflow_inventory.json"); oi=read(OLD/"controls/inherited60_workflow_inventory.json")
check(inventory["files"][:-1]==oi["files"] and len(inventory["files"])==61,"61 inherited workflow identities")
check(ident(raw(ROOT/"controls/adopted_peers/target_01_repair_cap_peer.json"))["sha256"]=="808c535e8a7b43ce49919ca3807a87d0d13d976b0a98bc05792def9e8d9f3888","Full Cap140 repair peer")
check(ident(raw(ROOT/"controls/adopted_peers/native627_cap_full_review.json"))["sha256"]=="d601aafd6fcac8e2e07cb4521e72bcc89edd0a3a5950226128bff92834d10869","Full Cap2880 executed control peer")
for section in ["provider","controls","preparation"]:
    old_manifest=read(OLD/section/"SECTION_MANIFEST.json")
    for row in old_manifest["files"]:
        p=ident(raw(OLD/section/row["path"]))
        check(p["bytes"]==row["bytes"] and p["sha256"]==row["sha256"],"Unchanged627 "+section+"/"+row["path"])
result={"schema":"p196-native628-author-static-validation/v1",
 "status":"PASS" if all(x["pass"] for x in checks) else "FAIL",
 "checks":len(checks),"passed":sum(x["pass"] for x in checks),
 "failed":[x for x in checks if not x["pass"]],"details":checks,
 "scope":{"targets":26,"audits":107,"accepted_inputs":292,"source_bytes":341281,
          "selected_files":584,"pair_bytes":181483281,"selected_bodies_with_runtime":585,"selected_total_bytes":741899859},
 "execution":{"subject_import":0,"provider":0,"payload":0,"original_log":0,"lean":0,"checker":0,"native":0,"ref":0},
 "limitations":"Static data and AST only. Root owns actual candidate binding, trigger authentication and first native result."}
(ROOT/"preparation/author_validation.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:result[k] for k in ["status","checks","passed","failed","scope"]},indent=2))
raise SystemExit(0 if result["status"]=="PASS" else 1)

