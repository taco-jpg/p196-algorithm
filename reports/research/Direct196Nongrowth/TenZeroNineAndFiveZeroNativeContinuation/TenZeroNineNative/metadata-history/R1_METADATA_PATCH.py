import json,hashlib,sys,shutil,runpy
from pathlib import Path
payload=json.load(sys.stdin)
r=Path(payload["root"])
assert not (r/"RESULT.json").exists() and not (r/"NATIVE_ATTEMPT_STARTED.json").exists()
for name,sha in payload["old_hashes"].items():
 assert hashlib.sha256((r/name).read_bytes()).hexdigest()==sha,name
history=r/"metadata-history"/"r0"
history.mkdir(parents=True,exist_ok=False)
for name in ("INPUT.json","PLAN.json","MATERIALIZATION.json","ACTIVATION.json","PREPARATION_INPUT.json"):
 shutil.copyfile(r/name,history/name)
old=json.loads((r/"INPUT.json").read_text());new=json.loads(payload["new_input"])
restored=json.loads(payload["new_input"])
restored["dependency"]["acceptedKey"]=restored["dependency"].pop("historical_local_alias")
del restored["dependency"]["original_acceptance_receipt"]
assert restored==old
(r/"INPUT.json").write_text(payload["new_input"])
(r/"PLAN.json").unlink()
sys.argv=[str(r/"RUN.py"),str(r),"prepare"]
runpy.run_path(sys.argv[0],run_name="__main__")
assert not (r/"RESULT.json").exists()
assert json.loads((r/"ACTIVATION.json").read_text())["enabled"] is False
print(json.dumps({"status":"ACCEPTANCE_METADATA_R1_PREPARED_DISABLED","native_calls":0,"source_audit_runner_guard_changes":0,"actual_accepted_key":new["dependency"]["acceptedKey"]}))
