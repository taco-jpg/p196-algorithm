#!/usr/bin/env python3
"""Replay the checked retiming packet with hash-pinned original provider objects."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess, tempfile

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--provider",action="append",type=pathlib.Path,required=True)
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--checker",default="lean4checker")
    ap.add_argument("--verify-only",action="store_true")
    ap.add_argument("--output",type=pathlib.Path)
    args=ap.parse_args()
    here=pathlib.Path(__file__).resolve().parent
    receipt=json.loads((here/"evidence/retiming628/receipt.json").read_text())
    inputs={}
    for name,row in receipt["dependencies"].items():
        rel=pathlib.Path(name.replace(".","/")+".olean")
        found=[root/rel for root in args.provider if (root/rel).is_file()]
        if not found: raise SystemExit("Missing provider: "+name)
        matches=[path for path in found if digest(path)==row["object_sha256"]]
        if not matches: raise SystemExit("Provider hash mismatch: "+name)
        inputs[name]=matches[0].resolve()
    for name,row in receipt["modules"].items():
        if digest(here/(name+".lean.in"))!=row["source_sha256"]:
            raise SystemExit("Source hash mismatch: "+name)
    print("Verified",len(inputs),"original provider objects and",len(receipt["modules"]),"sources.")
    if args.verify_only:return
    lean=shutil.which(args.lean)
    checker=shutil.which(args.checker)
    if not lean or not checker:raise SystemExit("Lean and checker executables are required.")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if "version 4.19.0," not in version:raise SystemExit("Wrong Lean version: "+version)
    out=args.output.resolve() if args.output else pathlib.Path(tempfile.mkdtemp(prefix="p196-retiming-replay-"))
    if args.output and out.exists() and any(out.iterdir()):raise SystemExit("Output directory must be empty.")
    out.mkdir(parents=True,exist_ok=True)
    for name,source in inputs.items():
        dest=out/(name.replace(".","/")+".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.symlink_to(source)
    env={**os.environ,"LEAN_PATH":str(out),"LEAN_NUM_THREADS":"1"}
    env["PATH"]=str(pathlib.Path(lean).parent)+os.pathsep+env.get("PATH","")
    for name,row in receipt["modules"].items():
        shutil.copyfile(here/(name+".lean.in"),out/(name+".lean"))
        audit=here/"evidence/retiming628"/name/"Audit.lean.in"
        shutil.copyfile(audit,out/("Audit"+name+".lean"))
        stages=[
            ("compile",[lean,"-j1","-s131072","-DwarningAsError=true","-o",name+".olean",name+".lean"]),
            ("replay",[checker,"-v",name]),
            ("audit",[lean,"-j1","-DwarningAsError=true","Audit"+name+".lean"]),
        ]
        for stage,command in stages:
            cp=subprocess.run(command,cwd=out,env=env,text=True,capture_output=True)
            text=cp.stdout+cp.stderr
            (out/(name+"."+stage+".log")).write_text(text)
            if cp.returncode:raise SystemExit(name+" "+stage+" failed:\n"+text)
            if stage=="compile" and digest(out/(name+".olean"))!=row["object_sha256"]:
                raise SystemExit("Compiled object differs from the checked object: "+name)
            if stage=="audit":
                used=set()
                for line in text.splitlines():
                    if "depends on axioms:" in line:
                        used.update(x.strip() for x in line.rsplit("[",1)[1].split("]",1)[0].split(",") if x.strip())
                if not used <= {"propext","Classical.choice","Quot.sound"}:
                    raise SystemExit("Unexpected axiom set: "+repr(used))
        print("PASS",name)
    print("Complete replay logs:",out)

if __name__=="__main__":
    main()

