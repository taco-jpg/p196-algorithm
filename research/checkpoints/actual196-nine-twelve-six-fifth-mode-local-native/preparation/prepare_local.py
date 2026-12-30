#!/usr/bin/env python3
import ast,base64,hashlib,json,os,pathlib,shutil
ROOT=pathlib.Path(__file__).resolve().parent
OLD=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-native-m253-146")
def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def check(data,want):
    got=pin(data)
    assert all(got[k]==want[k] for k in ["bytes","sha256","git_blob"]),(got,want)
    return got
def functions(path):
    source=path.read_text()
    lines=source.splitlines(keepends=True)
    return {n.name:"".join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)}
core_names=["pin_bytes","pin","write_json","save_state","checked","put","clean_env","_child_accounting_snapshot","_child_accounting_sampler","_wait_with_child_accounting","command","imports","check_known","run_target"]
old_functions=functions(pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-native15299-recovery144/original_controller.py"))
current_functions=functions(ROOT/"run_native_local.py")
assert all(current_functions[n]==old_functions[n] for n in core_names)
manifest=json.loads((ROOT/"NATIVE_MANIFEST.json").read_text())
old=json.loads((OLD/"RESTORE_RESULT.json").read_text())
old_rows={(x["module"],x["role"]):x for x in old["records"]}
dest=ROOT/"accepted-by-git"
dest.mkdir(exist_ok=False)
records=[]
for provider in manifest["providers"]:
    for role in ["source","object"]:
        expected=provider[role]
        target=dest/expected["git_blob"]
        previous=old_rows.get((provider["module"],role))
        if previous is not None:
            original=pathlib.Path(previous["path"])
            data=original.read_bytes()
            route={"kind":"EXISTING_LOCAL_ACCEPTED_CACHE","path":str(original),"prior_restore_result":pin((OLD/"RESTORE_RESULT.json").read_bytes())}
        elif provider["module"] in ["P196.Actual196NongrowthAdjacency.NineTwelveSixFifthGrowingIncoming","P196.Actual196NongrowthAdjacency.EighteenThreeTwelveNineExclusion"]:
            tag="m252" if provider["module"].endswith(".NineTwelveSixFifthGrowingIncoming") else "m253"
            original=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-native-"+tag+"-146/execution/durable/context")/(provider["module"].replace(".","/")+(".lean" if role=="source" else ".olean"))
            data=original.read_bytes()
            route={"kind":"EXISTING_LOCAL_ACCEPTED_PARENT_RAW","path":str(original)}
        elif provider["module"].endswith(".TwoEightFourSixteenThirdLowerBounds"):
            original=pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-native-m252-146/accepted-by-git")/expected["git_blob"]
            data=original.read_bytes()
            route={"kind":"EXISTING_LOCAL_ACCEPTED_M192_RAW","path":str(original)}
        else:
            incoming=ROOT/"incoming"/(expected["git_blob"]+(".b64" if role=="object" else ""))
            raw=incoming.read_bytes()
            data=base64.b64decode(raw,validate=False) if role=="object" else raw
            route={"kind":"EXISTING_GITHUB_FILE_BASE64" if role=="object" else "EXISTING_GITHUB_UTF8_SOURCE","input":str(incoming),"input_pin":pin(raw)}
        actual=check(data,expected)
        with target.open("xb") as out:out.write(data)
        records.append({"module":provider["module"],"role":role,"path":str(target),**actual,"route":route})
    source=(dest/provider["source"]["git_blob"]).read_text()
    actual_imports=[name for line in source.splitlines() if line.startswith("import ") for name in line[7:].split()]
    assert actual_imports==provider["imports"]
target=manifest["targets"][0]
check((ROOT/"source.lean.txt").read_bytes(),target["source"])
check((ROOT/"audit.lean.txt").read_bytes(),target["audit"])
check((ROOT/"SOURCE_API_REVIEW.json").read_bytes(),target["source_api_review"])
runtime=(OLD/"runtime_manifest.json").read_bytes()
check(runtime,manifest["runtime"]["manifest"])
with (ROOT/"runtime_manifest.json").open("xb") as out:out.write(runtime)
result={"schema":"p196-root95-m254-local-accepted-restoration-v1","status":"ALL_EXPECTED_BYTES_RESTORED","provider_count":116,"roles":232,"raw_bytes":sum(x["bytes"] for x in records),"records":records,"native_calls":0,"accepted_provider_builds":0,"accepted_provider_replays":0,"runtime_archive_downloads":0,"original_artifact_requests":0,"source_api_review":target["source_api_review"],"literal_core_functions":core_names,"original_controller":pin(pathlib.Path("/workspace/scratch/02f47ca1bccf/p196-root95-native15299-recovery144/original_controller.py").read_bytes()),"local_controller":pin((ROOT/"run_native_local.py").read_bytes())}
with (ROOT/"RESTORE_RESULT.json").open("x") as out:json.dump(result,out,indent=2);out.write("\n")
print(json.dumps({k:v for k,v in result.items() if k!="records"}))
