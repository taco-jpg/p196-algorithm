import ast,concurrent.futures,hashlib,json,os,pathlib,re,resource,shutil,subprocess,sys,time,urllib.request
ROOT=pathlib.Path(__file__).resolve().parent
SPEC=json.loads((ROOT/"runtime_spec.json").read_text())
original_source=(ROOT/"original_controller.py").read_text()
selected={"pin_bytes","pin","write_json","checked","put","clean_env","_child_accounting_snapshot","_child_accounting_sampler","_wait_with_child_accounting","command"}
module=ast.parse(original_source)
definitions=[x for x in module.body if isinstance(x,ast.FunctionDef) and x.name in selected]
assert len(definitions)==len(selected)
exec(compile(ast.Module(body=definitions,type_ignores=[]),"<literal original runtime helpers>","exec"))
CPU=min(os.sched_getaffinity(0))
manifest_data=(ROOT/"runtime_manifest.json").read_bytes()
checked(manifest_data,SPEC["manifest"])
mf=json.loads(manifest_data)
arc=pin(ROOT/"lean-4.19.0-linux.tar.zst")
assert arc["bytes"]==SPEC["archive"]["bytes"] and arc["sha256"]==SPEC["archive"]["sha256"]
real=ROOT/"lean-4.19.0-linux"
alias=pathlib.Path("/workspace/shared/p196-d13-recovery641/runtime")
alias.mkdir(parents=True,exist_ok=True)
sysroot=alias/"lean4"
if not sysroot.exists():sysroot.symlink_to(real,target_is_directory=True)
assert sysroot.resolve()==real
verified=[]
for row in mf["files"]:
 if row["type"]!="file":continue
 rel=row["path"]
 if not(rel.endswith(".olean") or ".so" in rel or rel=="bin/lean"):continue
 current=pin(sysroot/rel)
 assert current["bytes"]==row["bytes"] and current["sha256"]==row["sha256"],rel
 verified.append({"path":rel,**current})
assert len(verified)==1491
for rel,sha in mf["pinned_executables"].items():assert pin(sysroot/rel)["sha256"]==sha
version=subprocess.run([str(sysroot/"bin/lean"),"--version"],env=clean_env(sysroot),capture_output=True,check=True,timeout=30)
assert version.stdout.decode().strip()==mf["version"]
checker_root=alias/"checker"
checker_root.mkdir(exist_ok=True)
def fetch(row):
 path=checker_root/row["path"];path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():data=path.read_bytes()
 else:
  url="https://raw.githubusercontent.com/leanprover/lean4checker/"+SPEC["checker_source_commit"]+"/"+row["path"]
  with urllib.request.urlopen(url,timeout=60) as response:data=response.read(row["bytes"]+1)
  checked(data,row);path.write_bytes(data)
 checked(data,row);return row["path"]
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(fetch,SPEC["checker_sources"]))
out=ROOT/"runtime-evidence";out.mkdir(exist_ok=True)
tmp=ROOT/"checker-tmp";tmp.mkdir(exist_ok=True)
build,text=command("checker-build",[str(sysroot/"bin/lake"),"build","lean4checker"],checker_root,clean_env(sysroot,tmp=tmp),out,memory=4*1024**3,wall=300)
write_json(out/"checker-build.json",build)
assert build["returncode"]==0 and not build["timed_out"],text[-4000:]
binary=pin(checker_root/".lake/build/bin/lean4checker")
assert binary["bytes"]==SPEC["checker"]["bytes"] and binary["sha256"]==SPEC["checker"]["sha256"],binary
receipt={"status":"PASS_EXACT_PINNED_RUNTIME_RECOVERED","official_manifest":pin_bytes(manifest_data),"archive":arc,"required_file_count":len(verified),"files":verified,"compiler":pin(sysroot/"bin/lean"),"checker":binary,"checker_source_commit":SPEC["checker_source_commit"],"version":version.stdout.decode().strip(),"checker_build":build,"accepted_provider_builds":0,"accepted_provider_replays":0}
write_json(out/"RUNTIME_VERIFICATION.json",receipt)
print(json.dumps({k:v for k,v in receipt.items() if k not in ["files","checker_build"]}),flush=True)
