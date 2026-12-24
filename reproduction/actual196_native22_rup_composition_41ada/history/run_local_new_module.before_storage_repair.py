#!/usr/bin/env python3
"""Bounded compilation of one new owned Lean source. Does not build imports."""
import argparse, hashlib, json, os, pathlib, resource, shutil, subprocess, time
ROOT = pathlib.Path("/workspace/scratch/41adaf5a294f")
BASE = ROOT / "post_v13_defect_delta/local_lean"
LEAN = ROOT / "toolchains/lean-4.19.0-linux/bin/lean"
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f, "sha256").hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument("module");ap.add_argument("--group",required=True)
    ap.add_argument("--seconds",type=int,default=60);ap.add_argument("--stack-kib",type=int,default=65536)
    args=ap.parse_args()
    if not 1 <= args.seconds <= 1200: raise ValueError("per-file bound")
    if not 1 <= args.stack_kib <= 262144: raise ValueError("stack bound")
    if not args.module.startswith("P196.FoldedDFAMonitor.Native22Refutation."):raise ValueError("owned module only")
    src=BASE.joinpath(*args.module.split(".")).with_suffix(".lean")
    if not src.is_file():raise FileNotFoundError(src)
    history=ROOT/"post_v13_defect_delta"/args.group
    if not history.resolve().is_relative_to(ROOT/"post_v13_defect_delta"):raise ValueError("owned history only")
    history.mkdir(parents=True,exist_ok=True)
    attempts=[p for p in history.glob("attempt_[0-9][0-9][0-9][0-9]") if p.is_dir()]
    n=max([int(p.name[-4:])for p in attempts],default=0)+1
    attempt=history/f"attempt_{n:04d}";attempt.mkdir()
    shutil.copyfile(src,attempt/"source.lean.snapshot")
    output=attempt/"module.olean";cmd=[str(LEAN),"-j1",f"-s{args.stack_kib}","-o",str(output),str(src)]
    env=os.environ.copy();env["LEAN_PATH"]=str(BASE)
    def limits():resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    start=time.monotonic()
    with(attempt/"compiler.log").open("wb")as log:
        try:
            p=subprocess.run(cmd,cwd=BASE,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=args.seconds,preexec_fn=limits)
            rc=p.returncode;status="COMPILER_SUCCESS"if rc==0 else"COMPILER_ERROR"
        except subprocess.TimeoutExpired:rc=None;status="TIMEOUT"
    receipt={"schema":"p196-owned-new-module-local-compile-v1","module":args.module,
      "source_sha256":sha(src),"command":cmd,"returncode":rc,"wall_seconds":time.monotonic()-start,
      "status":status,"official_replay":False,"old_import_build":False,
      "virtual_memory_limit_bytes":8*1024**3,"timeout_seconds":args.seconds,
      "max_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    if rc==0:
        if not output.is_file():raise RuntimeError("successful compiler omitted object")
        receipt["object_sha256"]=sha(output);receipt["object_bytes"]=output.stat().st_size
        target=src.with_suffix(".olean");temporary=target.with_suffix(".olean.tmp")
        shutil.copyfile(output,temporary);os.replace(temporary,target)
    (attempt/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({"receipt_path":str(attempt/"receipt.json"),**receipt}))
    print((attempt/"compiler.log").read_text())
if __name__=="__main__":main()
