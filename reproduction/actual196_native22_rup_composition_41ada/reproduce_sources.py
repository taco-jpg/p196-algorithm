#!/usr/bin/env python3
"""Regenerate the published literal sources only; does not execute Lean or any proof checker."""
import argparse,hashlib,json,pathlib,shutil,subprocess,sys
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--output",required=True,type=pathlib.Path);args=ap.parse_args()
    packet=pathlib.Path(__file__).resolve().parent;out=args.output.resolve()
    if out.exists():raise ValueError("output must be a new directory")
    index=json.loads((packet/"source_index.json").read_text())
    manifest=json.loads((packet/"manifest.json").read_text())
    for row in manifest["files"]:
        path=packet/row["path"]
        if path.stat().st_size!=row["bytes"]or hashlib.sha256(path.read_bytes()).hexdigest()!=row["sha256"]:
            raise ValueError("published input mismatch: "+row["path"])
    inputs=out/"rup_bounded_controls";inputs.mkdir(parents=True)
    shutil.copyfile(packet/"data/saved_samples.json",inputs/"saved_samples.json")
    shutil.copyfile(packet/"reproduction/generate_with_semantics.py",inputs/"generate_with_semantics.py")
    target=out/"local_lean/P196/FoldedDFAMonitor/Native22Refutation";target.mkdir(parents=True)
    subprocess.run([sys.executable,str(inputs/"generate_with_semantics.py")],check=True)
    restored=[]
    for row in index["modules"]:
        source=packet/row["source_path"];dest=out/"local_lean"/pathlib.Path(row["source_path"]).relative_to("lean")
        if dest.exists()and dest.read_bytes()!=source.read_bytes():raise ValueError("generator source mismatch")
        shutil.copyfile(source,dest)
        digest=hashlib.sha256(dest.read_bytes()).hexdigest()
        if digest!=row["source_sha256"]:raise ValueError("source pin mismatch")
        restored.append({"module":row["module"],"path":str(dest),"sha256":digest})
    print(json.dumps({"status":"EXACT_SOURCE_REGENERATION_ONLY","modules":restored,
      "Lean_executions":0,"solver_calls":0,"trajectory_probes":0},indent=2))
if __name__=="__main__":main()
