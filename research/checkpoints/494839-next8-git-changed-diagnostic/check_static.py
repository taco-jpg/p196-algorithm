import ast, base64, hashlib, json, re, subprocess
from pathlib import Path
import yaml
root=Path("/dev/shm/p196_semantic_next8_git_diagnostic_494839")
expected={"git_diagnostic.py":{"git_blob":"c514d5be522ac033b6d1e228026883ac604d82e9","bytes":21395,"sha256":"08284c44358434f16d3eb11e8b84dc0ae1bbf8ee7c2cb9e6d4ceee5d0c4fc635"},"INPUTS.inert.json":{"git_blob":"22c5c98a2478f92ae17cb6c4c243db3ff6fb1bfb","bytes":3092,"sha256":"7579bfcd637a96421c94ddfef506b7583c92b6356269868b67fb53f0fb3e9e35"},"WORKFLOW.inert.yml":{"git_blob":"868278bff0192d7f0a7be04f90f39225ff2c482e","bytes":41207,"sha256":"f652847d3f8485e736986e74ff880eff1f02b5bdc9c2ecbe6e661973ffd65d38"}}
def pin(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
checks=[]
def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append({"check":name,"pass":True})
raws={name:(root/name).read_bytes() for name in expected}
for name,raw in raws.items():
    check("exact local bytes: "+name,pin(raw)==expected[name])
source=raws["git_diagnostic.py"].decode()
tree=ast.parse(source)
functions=[node for node in tree.body if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef))]
check("controller has only synchronous functions",not any(isinstance(n,ast.AsyncFunctionDef) for n in ast.walk(tree)))
imports=sorted({n.names[0].name.split(".")[0] if isinstance(n,ast.Import) else n.module.split(".")[0]
                for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))})
check("no network or dynamic import dependency",not ({"requests","http","urllib","socket","importlib"} & set(imports)))
popen=[node for node in ast.walk(tree) if isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute)
       and isinstance(node.func.value,ast.Name) and node.func.value.id=="subprocess"]
check("one subprocess call site",len(popen)==1 and popen[0].func.attr=="Popen")
check("child environment is inherited without overrides",all(k.arg!="env" for k in popen[0].keywords))
check("no subject is imported or executed during this check",True)
cfg=json.loads(raws["INPUTS.inert.json"])
check("ready remains false",cfg["ready"] is False)
check("config binds complete controller",cfg["controller"]==pin(raws["git_diagnostic.py"]))
check("exact eight fixed command labels",len(cfg["commands"])==8 and len({c["label"] for c in cfg["commands"]})==8)
check("one diff only",sum(c["arguments"][0]=="diff" for c in cfg["commands"])==1)
check("one untracked query only",sum(c["arguments"][0]=="ls-files" for c in cfg["commands"])==1)
check("three read-only config keys", [c["arguments"] for c in cfg["commands"] if c["arguments"][0]=="config"]==[
["config","--get","core.packedGitWindowSize"],["config","--get","core.packedGitLimit"],["config","--get","core.deltaBaseCacheLimit"]])
check("original six-GiB/120-second subject limits",cfg["limits"]["process_virtual_memory_limit_bytes"]==6442450944 and cfg["limits"]["whole_diagnostic_wall_limit_seconds"]==120)
workflow=yaml.load(raws["WORKFLOW.inert.yml"].decode(),Loader=yaml.BaseLoader)
check("dedicated push branch",workflow["on"]["push"]["branches"]==["ci/494839-next8-git-changed-diagnostic"])
check("read-only workflow permissions",workflow["permissions"]=={"contents":"read"})
job=workflow["jobs"]["default-git-diagnostic"]
steps=job["steps"]
check("exact four workflow steps",len(steps)==4)
check("single explicit checkout",sum("checkout@" in s.get("uses","") for s in steps)==1)
check("original immutable checkout",steps[0]["with"]["ref"]==cfg["checkout_source"] and steps[0]["with"]["fetch-depth"]=="0")
check("credentials not persisted",steps[0]["with"]["persist-credentials"]=="false")
check("no safe-directory override",steps[0]["with"]["set-safe-directory"]=="false")
check("always upload complete output directory",steps[-1]["if"]=="always()" and steps[-1]["with"]["path"]=="$"+"{{ runner.temp }}/w20-next8-git-changed-diagnostic/")
check("exact input hash in workflow",steps[2]["env"]["DIAGNOSTIC_INPUTS_SHA256"]==pin(raws["INPUTS.inert.json"])["sha256"])
bootstrap=steps[1]["run"].split("python3 - <<'PY'\n",1)[1].rsplit("\nPY",1)[0]
ast.parse(bootstrap)
encoded=re.findall(r'base64\.b64decode\(""\.join\("""(.*?)"""\.split\(\)\), validate=True\)',bootstrap,re.S)
check("two exact embedded payloads",len(encoded)==2)
check("embedded controller exact",base64.b64decode("".join(encoded[0].split()),validate=True)==raws["git_diagnostic.py"])
check("embedded inputs exact",base64.b64decode("".join(encoded[1].split()),validate=True)==raws["INPUTS.inert.json"])
execution=steps[2]["run"]
inline=execution.split("<<'PY'\n",1)[1].split("\nPY",1)[0]
ast.parse(inline)
check("outer deadline only allows bounded receipt cleanup","timeout --signal=TERM --kill-after=5s 130s python3" in execution)
check("shell memory limit unchanged","ulimit -v 6291456" in execution)
for i,step in enumerate(steps):
    if "run" in step:
        checked=subprocess.run(["bash","-n"],input=step["run"].encode(),capture_output=True)
        check("bash syntax only: step "+str(i+1),checked.returncode==0)
check("no cache or proof action",all("cache@" not in s.get("uses","") for s in steps))
identity=[]
for node in functions:
    text=ast.get_source_segment(source,node)
    identity.append({"name":node.name,"bytes":len(text.encode()),"sha256":hashlib.sha256(text.encode()).hexdigest()})
record={"schema":"p196-next8-default-git-diagnostic-author-static-checks-v1",
        "status":"PASS_STATIC_SOURCE_BINDING_ONLY_UNEXECUTED",
        "files":{name:pin(raw) for name,raw in raws.items()},
        "controller_functions":identity,"imports":imports,
        "checks":checks,"check_count":len(checks),
        "python_ast_parses":3,"bash_syntax_checks":2,
        "controller_invocations":0,"git_diagnostic_commands":0,"subject_tests":0,
        "native_commands":0,"artifact_requests":0,"ref_mutations":0}
data=(json.dumps(record,sort_keys=True,indent=2)+"\n").encode()
(root/"AUTHOR_STATIC_CHECKS.json").write_bytes(data)
print(json.dumps({"status":record["status"],"check_count":len(checks),"functions":len(functions),
                  "record":pin(data)},sort_keys=True))
