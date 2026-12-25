from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run_check():
    spec=json.loads((HERE/"inputs.json").read_text())
    base=spec["base"]
    for rel,want in {**spec["file_sha256"],**spec["unchanged_policy_sha256"]}.items():
        p=ROOT/rel
        if not p.is_file() or sha(p)!=want:
            raise RuntimeError("input hash mismatch: "+rel)
    dependencies=spec["accepted_dependency_objects"]
    for module,want in dependencies.items():
        artifact=ROOT/"lean/.lake/build/lib/lean"/Path(*module.split(".")).with_suffix(".olean")
        if not artifact.is_file() or artifact.stat().st_size!=want["object_bytes"] or sha(artifact)!=want["object_sha256"]:
            raise RuntimeError("accepted Data40/Closed dependency cache unavailable or mismatched: "+module)
    protected=list(spec["unchanged_policy_sha256"])
    subprocess.run(["git","diff","--exit-code",base,"--",*protected],cwd=ROOT,check=True)
    for rel in spec["new_lean_sources"]:
        old=subprocess.run(["git","cat-file","-e",base+":"+rel],cwd=ROOT,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        if old.returncode==0: raise RuntimeError("attempted replacement of existing source: "+rel)
    changed=subprocess.check_output(["git","diff","--name-only",base,"--","lean/P196"],cwd=ROOT,text=True).splitlines()
    if set(changed)!=set(spec["new_lean_sources"]):
        raise RuntimeError("unexpected Lean source delta: "+repr(changed))
    sys.path.insert(0,str(ROOT/"tools"))
    from lean_source import imports,strip
    todo=spec["target_modules"][:]
    closure={}
    while todo:
        module=todo.pop()
        if module in closure: continue
        p=ROOT/"lean"/Path(*module.split(".")).with_suffix(".lean")
        if not p.is_file(): raise RuntimeError("missing exact import: "+module)
        closure[module]={"path":str(p.relative_to(ROOT)),"sha256":sha(p)}
        todo.extend(x for x in imports(strip(p.read_text())) if x.startswith("P196."))
    if set(closure)!=set(spec["source_closure"]):
        raise RuntimeError("unexpected actual import closure")
    out=Path(os.environ["RUNNER_TEMP"])/"13b-neutral-right6-leaf-batch05"
    out.mkdir(parents=True,exist_ok=True)
    for v in closure.values():
        p=ROOT/v["path"];dst=out/"source"/v["path"];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dst)
    for p in HERE.iterdir():
        if p.is_file(): shutil.copyfile(p,out/p.name)
    record={"status":"INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION","base":base,
      "head":subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip(),
      "module_count":len(closure),"modules":dict(sorted(closure.items())),
      "policy_sha256":spec["unchanged_policy_sha256"],
      "native_attempt_status":spec["native_attempt_status"],
      "accepted_dependency_objects_checked":len(dependencies)}
    (out/"input_check.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({"input_check":"PASS","closure_count":len(closure),"head":record["head"]}),flush=True)
    return spec,out
if __name__=="__main__": run_check()
