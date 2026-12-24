#!/usr/bin/env python3
"""Restore exact accepted input bytes. No Lean build or mathematical replay."""
import argparse, hashlib, json, pathlib, shutil, subprocess
p=argparse.ArgumentParser()
p.add_argument("--packet",required=True)
p.add_argument("--output",required=True)
a=p.parse_args()
packet=pathlib.Path(a.packet).resolve()
output=pathlib.Path(a.output).resolve()
output.mkdir(parents=True,exist_ok=True)
root=pathlib.Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
inputs=json.loads((packet/"inputs.json").read_text())
records={
 "r92":("37e939127d4b814595dfe62a9826050ade0133ec","research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz"),
 "r8":("b0eb9317bad27bc4736e7201840eb21cb7fd3e7d","reports/research/Direct196NongrowthOverflow/accepted_import_cache.tar.gz"),
 "r93":("c5c68782bb6c6887eba404189c0f05a9ac4007e2","research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51663481521-1/actual-evidence.tar.gz"),
}
def check(data,pin):
 assert len(data)==pin["bytes"],"byte-length mismatch"
 assert hashlib.sha256(data).hexdigest()==pin["sha256"],"SHA256 mismatch"
receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],"native_proof_runs":0}
for name,(commit,path) in records.items():
 probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
 if probe.returncode:
  subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
 data=subprocess.check_output(["git","show",commit+":"+path],cwd=root)
 pin=inputs["carriers"][name];check(data,pin)
 dest=output/pin["path"];dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
 receipt["restored"].append({"carrier":name,"commit":commit,"git_path":path,**pin})
history=root/"docs/audit/active_full_92af_verification.json"
data=history.read_bytes()
check(data,{"bytes":4009636,"sha256":"8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"})
dest=packet/"evidence/original_92af_verification.json"
dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
receipt["original_historical_report"]={"source_commit":"92af573a93dc23479019fd189ca711318fb086a1","sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
(output/"restoration.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps(receipt,sort_keys=True))
