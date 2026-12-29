#!/usr/bin/env python3
"""Verify saved physical member bytes. This does not execute any member."""
import hashlib,json
from pathlib import Path
ROOT=Path("/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115/final-activation-preparation")
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def main():
    ip=ROOT/"CUSTODY_INPUT.json";source=ip.read_bytes();x=json.loads(source)
    rows=[];cache={};failures=[]
    for e in x["entries"]:
        p=Path(e["local_path"])
        if str(p) not in cache:
            try:cache[str(p)]=pin(p.read_bytes())
            except Exception as exc:cache[str(p)]={"error":repr(exc)}
        got=cache[str(p)]
        match=all(got.get(k)==e[k] for k in ("bytes","sha256","git_blob"))
        rows.append({"path":e["path"],"local_path":str(p),"expected_git_blob":e["git_blob"],"observed":got,"match":match,"producer_custody":e["custody"],"producer":e["producer"]})
        if not match:failures.append(e["path"])
    out={"schema":"support388-N1122-final-local-custody-report-v1",
      "status":"PASS_LOCAL_BYTES" if not failures else "LOCAL_CUSTODY_MISMATCH",
      "input":pin(source),"member_paths":len(rows),"unique_local_paths":len(cache),
      "unique_git_blobs":len({e["git_blob"] for e in x["entries"]}),
      "failures":failures,"rows":rows,
      "qualification":"This verifies local bytes only. Historical remote whole-read claims retain their named producer; this is not a fresh Git read, controller review, approval, or native result.",
      "execution":{"controller":0,"preflight":0,"native":0,"proof":0,"prior_comparison_replay":0},
      "current_claim":None,"final_grant":None,"fresh_prelaunch":None,"final_activation":None}
    raw=(json.dumps(out,indent=2)+"\n").encode()
    (ROOT/"CUSTODY_LOCAL_REPORT.json").write_bytes(raw)
    print(json.dumps({"status":out["status"],"members":len(rows),"unique_local_paths":len(cache),"failures":failures,"report":pin(raw)}))
    if failures:raise SystemExit(1)
if __name__=="__main__":main()
