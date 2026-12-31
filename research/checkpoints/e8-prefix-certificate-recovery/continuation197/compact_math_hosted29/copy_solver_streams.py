from pathlib import Path
import argparse, hashlib, json, os
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args()
 root=Path(a.root).resolve();c=json.loads((root/"controls/CONTROL.json").read_bytes())["original_solver_evidence"]
 source=Path(os.environ["RUNNER_TEMP"])/c["download_dir"]
 assert source.is_dir()
 for p in source.rglob("*"):assert not p.is_symlink()
 matches=[p for p in source.rglob("RESULT.json") if p.is_file() and p.stat().st_size==c["files"]["RESULT.json"]["bytes"] and pin(p.read_bytes())==c["files"]["RESULT.json"]]
 assert len(matches)==1
 old=matches[0].parent;r=json.loads(matches[0].read_bytes());m=json.loads((old/"OUTPUT_MANIFEST.json").read_bytes())
 assert r["attempt_id"]==c["attempt_id"] and r["solver_calls"]==1 and r["status"]=="UNKNOWN_NO_EXCLUSION"
 assert r["output_manifest_pin"]==c["files"]["OUTPUT_MANIFEST.json"]
 assert r["terminal"]["stdout"]==c["files"]["solver.stdout"] and r["terminal"]["stderr"]==c["files"]["solver.stderr"]
 assert json.loads((old/"SOLVER_TERMINAL.json").read_bytes())==r["terminal"]
 output=root/"evidence/two_lap_original";output.mkdir(parents=True,exist_ok=False);copied=[]
 for name,want in c["files"].items():
  assert Path(name).name==name
  path=old/name;assert path.is_file() and not path.is_symlink()
  raw=path.read_bytes();assert pin(raw)==want
  if name not in ("RESULT.json","OUTPUT_MANIFEST.json"):
   assert next(x["pin"] for x in m["outputs"] if x["relative_path"]==name)==want
  raw.decode("utf-8")
  dest=output/name;dest.write_bytes(raw);dest.chmod(0o444)
  assert pin(dest.read_bytes())==want
  copied.append({"original_member":path.relative_to(source).as_posix(),"retained_member":dest.relative_to(root).as_posix(),"pin":want})
 receipt={"schema":"root197-original-two-lap-stream-readback-v1","status":"EXACT_ORIGINAL_BYTES_COPIED_NO_EXECUTION","original_artifact":c["artifact"],"original_run_id":52889494317,"original_head":"77c16c3ebe21103fb3df4e367b0ae16c288fab57","copied":copied,"new_solver_calls":0,"new_encoder_calls":0,"new_native_calls":0,"original_outcome":"UNKNOWN_NO_EXCLUSION"}
 (output/"COPY_RECEIPT.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
 print(json.dumps({"status":receipt["status"],"copied":len(copied),"new_solver_calls":0}),flush=True)
if __name__=="__main__":main()
