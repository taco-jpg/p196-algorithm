#!/usr/bin/env python3
"""Read-only source/ABI comparison; never import a reviewed helper."""
from pathlib import Path
import ast, hashlib, json
N=Path("/workspace/library-files/.scratch-e8e69f9d0f3e-native")
P=N/"tooling/native11_foundation_prepare_v1"
S=N/"tooling/native11_foundation_staging_v1"
OUT=N/"tooling/native11_foundation_driver_abi_review_v1"
def h(data): return hashlib.sha256(data).hexdigest()
def read(path): return path.read_bytes()
def desc(path):
    b=read(path)
    return {"path":str(path),"sha256":h(b),"bytes":len(b)}
driver=P/"source/hosted_foundation_prepare.py"
baseline=P/"history/hosted_prefix_intake.b978.py"
stager=S/"source/stage_native11_foundation.py"
ds=read(driver).decode(); bs=read(baseline).decode(); ss=read(stager).decode()
assert h(ds.encode())=="35418f4283de11ef0d0a2a1524475f6f7ad641c9e33fcb281b65435f7916464d"
assert h(ss.encode())=="72d5ccb5eb64485cabb6ea51ae57c99923be360e81d3dec0642280d55503c816"
assert h(bs.encode())=="b9787900f41cb343c357bc438f46ee0389e5fb83222163fcf1f2333eda8c6802"
replacements=json.loads(read(P/"EXACT_REPLACEMENTS.json"))
forward=bs
for row in replacements:
    assert forward.count(row["old"])==1, row["label"]
    forward=forward.replace(row["old"],row["new"],1)
assert forward==ds
inverse=ds
for row in reversed(replacements):
    assert inverse.count(row["new"])==1,row["label"]
    inverse=inverse.replace(row["new"],row["old"],1)
assert inverse==bs
dt,bt,st=(ast.parse(x) for x in (ds,bs,ss))
def functions(t,s):
    return {x.name:ast.get_source_segment(s,x) for x in t.body if isinstance(x,ast.FunctionDef)}
df,bf,sf=functions(dt,ds),functions(bt,bs),functions(st,ss)
reconciliation=json.loads(read(P/"SOURCE_RECONCILIATION.json"))
unchanged=reconciliation["unchanged_function_names"]
assert len(unchanged)==20
for name in unchanged: assert df[name]==bf[name],name
required=json.loads(read(S/"REQUIRED_SPEC_FIELDS.json"))
build=next(x for x in dt.body if isinstance(x,ast.FunctionDef) and x.name=="build_actual_specification")
specs=[x.value for x in ast.walk(build) if isinstance(x,ast.Assign)
       and any(isinstance(t,ast.Name) and t.id=="spec" for t in x.targets)]
assert len(specs)==1 and isinstance(specs[0],ast.Dict)
keys=[ast.literal_eval(k) for k in specs[0].keys]
assert len(keys)==len(set(keys)) and set(keys)==set(required["required_top_level"])
assembly=specs[0].values[keys.index("assembly")]
assert isinstance(assembly,ast.Dict)
assembly_fields=[ast.literal_eval(k) for k in assembly.keys]
assert set(assembly_fields)==set(required["assembly_when_true"]["required_fields"])
fixed_assembly={ast.literal_eval(k):ast.literal_eval(v) for k,v in zip(assembly.keys,assembly.values)}
manifest=json.loads(read(P/"STATIC_FILES.json"))
assert h(read(P/"STATIC_FILES.json"))=="566ee9c9c842f56135565b05a8d773620d327ac0f151dcf107b29aaafbcac4c5"
members=[]
for row in manifest["files"]:
    p=P/row["path"]; b=read(p)
    assert p.resolve()==p and not p.is_symlink()
    assert len(b)==row["bytes"] and h(b)==row["sha256"],row["path"]
    members.append(dict(row))
assert len(members)==141
assert {x.relative_to(P).as_posix() for x in (P/"static").rglob("*") if x.is_file()}=={x["path"] for x in members}
for row in [
    ("static/stager/source/stage_native11_foundation.py",read(stager)),
    ("static/stager/REQUIRED_SPEC_FIELDS.json",read(S/"REQUIRED_SPEC_FIELDS.json"))]:
    assert read(P/row[0])==row[1]
for name in ["assembler_source","manifest_builder_source","expected_leaves"]:
    assert fixed_assembly[name] in {x["path"] for x in members}
d3source=read(P/"static/d3_stage/source/prepare_d3_sources.py")
assert h(d3source)=="7225957b23ec0bf345b4263bd27d581e494eb04bf4748797878ac99acfab8521"
catalog=N/"repo/tools/research_catalog.py"; verifier=N/"repo/tools/verify.py"
assert h(read(catalog))=="63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
assert h(read(verifier))=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
ct=ast.parse(read(catalog).decode())
catalog_values=[ast.literal_eval(x.value) for x in ct.body if isinstance(x,ast.Assign) and
                any(isinstance(t,ast.Name) and t.id=="OUTPUTS" for t in x.targets)]
assert len(catalog_values)==1 and len(catalog_values[0])==12
result={
 "schema":"e8-native11-foundation-driver-stager-abi-static-review-v1",
 "status":"PASS_SOURCE_ABI_AND_FREEZE_CONTRACT_REVIEW_ONLY_NOT_INVOKED",
 "source":desc(driver),"baseline":desc(baseline),"stager":desc(stager),
 "exact_forward_and_inverse":True,"replacement_groups":len(replacements),
 "unchanged_original_functions":unchanged,
 "specification_top_level_keys":keys,"assembly_fields":fixed_assembly,
 "static_manifest":desc(P/"STATIC_FILES.json"),"checked_static_member_count":len(members),
 "checked_static_member_bytes":sum(x["bytes"] for x in members),
 "static_member_bindings":members,
 "selected_source_functions":{name:{"sha256":h(df[name].encode()),"bytes":len(df[name].encode())}
   for name in ["build_actual_specification","checked_staging","source_maintenance","freeze",
                "prepare","accepted_metadata","catalog_outputs","reuse_maintenance_tests"]},
 "original_source_validation_tools":[desc(catalog),desc(verifier)],
 "catalog_outputs":list(catalog_values[0]),
 "target_scope":{"targets":31,"literal_zero_endpoint_modules":23,
                 "unchanged_tree4_production4_modules":2,"d3_assembly_modules":6,
                 "endpoints":14,"accepted_input_pairs":615,"new_acceptance_claimed":False},
 "not_run":["reviewed driver","stager","D3 stage","bba","87ff","b00","transport","catalog",
            "canonical verifier","Git mutation or freeze","compiler","checker","predicate","query"],
 "limitations":["Static control/API review only; no actual D3 source output, specification, staged source plan, or freeze exists.",
                "Full final plan/workflow and original transport review belongs to the separate review lane.",
                "All31 selected new targets still require their original future strict/replay/imported-audit stages."]
}
destination=OUT/"STATIC_SOURCE_AND_ABI_CHECKS.json"
assert not destination.exists()
destination.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
assert h(read(driver))==result["source"]["sha256"]
print(json.dumps({"status":result["status"],"report":desc(destination)},sort_keys=True))

