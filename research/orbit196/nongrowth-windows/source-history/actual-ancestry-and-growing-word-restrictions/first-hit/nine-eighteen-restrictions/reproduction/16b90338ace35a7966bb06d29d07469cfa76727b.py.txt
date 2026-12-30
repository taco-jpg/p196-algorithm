#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,os,shutil,stat,subprocess,sys
BASE=Path(__file__).resolve().parent
ROOT=Path("/dev/shm/p196_2fda_native149/recovered158-orbit-nine-eighteen-local")
OLD=Path("/dev/shm/p196_2fda_native149/restored-live77/growing_nine")
WINDOWS=Path("/dev/shm/p196_2fda_native149/restored-live79/additions")
def pin(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def save(p,o):p.write_text(json.dumps(o,indent=2)+"\n")
assert not ROOT.exists()
ROOT.mkdir(parents=True)
recovery=json.loads((BASE/"recovery.json").read_bytes())
rows=[]
for row in recovery["rows"]:
 origin=WINDOWS if row["module"].endswith("GrowingWindows") else OLD
 for kind,prefix,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
  src=origin/prefix/(row["module"].replace(".","/")+suffix)
  assert src.is_file() and not src.is_symlink(),src
  body=src.read_bytes();assert pin(body)==row[kind],(row["module"],kind)
  source_mode=stat.S_IMODE(src.stat().st_mode)
  dst=ROOT/("accepted/sources" if kind=="source" else "lib")/(row["module"].replace(".","/")+suffix)
  dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists()
  dst.write_bytes(body);dst.chmod(0o444)
  assert pin(dst.read_bytes())==row[kind] and dst.stat().st_nlink==1
  rows.append({"module":row["module"],"kind":kind,"source":str(src),"destination":str(dst),"pin":row[kind],"source_original_mode":oct(source_mode),"destination_mode":"0444","links":1})
report={"schema":"p196.NineEighteen158.LocalExactParentReuse.v1","status":"PASS_EXACT16_EXISTING_FILES_NO_CODECS_OR_PROOFS","rows":rows,"input_pairs":8,"raw_bytes":sum(x["pin"]["bytes"] for x in rows),"object_codecs":0,"proof_invocations":0}
save(BASE/"local-parent-reuse.json",report)
cmd=[sys.executable,str(BASE/"prepare_hosted.py"),"--root",str(ROOT),"--recovery",str(BASE/"recovery.json"),"--source",str(BASE/"source.lean"),"--driver",str(BASE/"run_gate.py"),"--lean",recovery["compiler"]["path"],"--checker",recovery["checker"]["path"]]
subprocess.run(cmd,check=True)
print(json.dumps({"status":"PREPARED_NEW_CANDIDATE_NEVER_EXECUTED","root":str(ROOT),"input_members":16}),flush=True)
