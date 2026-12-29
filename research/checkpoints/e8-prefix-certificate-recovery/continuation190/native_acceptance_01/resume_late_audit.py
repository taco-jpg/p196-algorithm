#!/usr/bin/env python3
"""Resume only the interrupted imported audit of the already compiled/replayed Late object."""
from pathlib import Path
import json,hashlib,os
root=Path("/tmp/p196-root190-native")
driver=(root/"run_new_five.py").read_text()
ns={}
exec(compile(driver.split("parser=argparse.ArgumentParser()")[0],str(root/"run_new_five.py"),"exec"),ns)
sha=ns["sha"];save=ns["save"];run_stage=ns["run_stage"]
prior=root/"evidence/EightBulkTwelveCornerLateCarryRefinement/v04"
record=json.loads((prior/"RESULT.json").read_text())
stages=[json.loads((prior/n).read_text()) for n in ["strict-build.json","official-same-object-replay.json"]]
assert all(s["status"]=="PASS" and s["exit_code"]==0 for s in stages)
source=root/"sources/P196/NeutralNineCap/EightBulkTwelveCornerLateCarryRefinement.lean"
assert sha(source)==record["source"]["sha256"]=="8067bd852456814129152e983fa5408feb760fa17122dfc85cd45df5abb0b179"
obj=root/"objects/P196/NeutralNineCap/EightBulkTwelveCornerLateCarryRefinement.olean"
before=sha(obj)
folder=root/"evidence/EightBulkTwelveCornerLateCarryRefinement/v05-import-resume"
folder.mkdir(exist_ok=False)
audit=folder/"ImportedAudit.lean";audit.write_bytes((prior/"ImportedAudit.lean").read_bytes())
plan=json.loads((root/"FIVE_PLAN02.json").read_text());row=plan["modules"][1]
env=os.environ.copy()
lean=Path(plan["runtime"]["lean"])
assert sha(lean)==plan["runtime"]["lean_sha256"]
env["PATH"]=str(lean.parent)+os.pathsep+env.get("PATH","")
env["LEAN_PATH"]=str(root/"objects")+":"+str(lean.parent.parent/"lib/lean")
env["LEAN_NUM_THREADS"]="1"
stage,log=run_stage(folder,"imported-endpoint-audit",[str(lean),"-j1","-s131072",str(audit)],root/"sources",env)
import re
found={}
for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log.read_text()):
 found[m.group(1)]={x.strip() for x in m.group(2).split(",") if x.strip()}
ok=stage["status"]=="PASS" and sha(obj)==before and all(e in found and found[e]<={"propext","Classical.choice","Quot.sound"} for e in row["endpoints"])
record.update(status="PASS_STRICT_REPLAY_IMPORTED_AXIOMS" if ok else "AUDIT_RESUME_FAILED",
 stages=stages+[stage],object={"path":str(obj),"bytes":obj.stat().st_size,"sha256":before},
 endpoint_axioms={k:sorted(v) for k,v in found.items()},object_unchanged_after_import=sha(obj)==before,
 reused_prior_stages=str(prior),original_import_audit="No terminal receipt after execution-session state loss; preserved separately",new_compile=0,new_replay=0)
save(folder/"RESULT.json",record)
print(json.dumps(record),flush=True)
raise SystemExit(0 if ok else 1)
