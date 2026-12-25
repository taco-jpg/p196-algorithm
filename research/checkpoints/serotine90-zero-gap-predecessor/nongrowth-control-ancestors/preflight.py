#!/usr/bin/env python3
"""Guard the exact two-module/two-audit control gate before any download."""
import hashlib, importlib.util, json, os, re, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(".")
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
def require(condition,message):
 if not condition: raise RuntimeError(message)
git=lambda *args: subprocess.check_output(["git",*args],text=True).strip()
sha=lambda data: hashlib.sha256(data).hexdigest()
is40=lambda value: isinstance(value,str) and re.fullmatch(r"[0-9a-f]{40}",value) is not None
base=manifest["base_commit"]
require(is40(base),"Pending exact direct base commit after the State21 gate")
require(is40(manifest["restorer_source_git_blob"]),"Pending final restorer blob")
require(git("hash-object",str(packet/"restore_inputs.py"))==manifest["restorer_source_git_blob"],
        "Restorer differs from the reviewed pinned source")
spec=importlib.util.spec_from_file_location("serotine90_control_ancestor_pins",packet/"restore_inputs.py")
require(spec is not None and spec.loader is not None,"Restorer metadata cannot be loaded")
restorer=importlib.util.module_from_spec(spec)
spec.loader.exec_module(restorer)
restorer.require_producer_acceptance_pins()
restorer.require_retry_target_source_pins()
producer=manifest["producer"]
expected_pins={
 "source_commit":restorer.PRODUCER_COMMIT,"base_commit":restorer.PRODUCER_BASE,
 "run_id":restorer.PRODUCER_RUN_ID,"run_attempt":restorer.PRODUCER_RUN_ATTEMPT,
 "artifact_id":restorer.PRODUCER_ARTIFACT_ID,"artifact_name":restorer.PRODUCER_ARTIFACT_NAME,
 "zip_bytes":restorer.PRODUCER_ZIP_BYTES,"zip_sha256":restorer.PRODUCER_ZIP_SHA256,
 "binding_count":restorer.PRODUCER_BINDING_COUNT,
 "binding_pin":list(restorer.PRODUCER_BINDING_PIN),
 "report_pin":list(restorer.PRODUCER_REPORT_PIN),
 "acceptance_pin":list(restorer.PRODUCER_ACCEPTANCE_PIN),
 "ledger_pin":list(restorer.PRODUCER_LEDGER_PIN),
 "source_git_blobs":restorer.PRODUCER_SOURCE_BLOBS,
 "accepted_keys":restorer.PRODUCER_ACCEPTED_KEYS}
require(producer==expected_pins,"Manifest and original-producer restorer pins differ")
compiled=manifest.get("compiled_unaccepted_three_inverses")
require(compiled==restorer.THREE_COMPILED_MANIFEST_METADATA,
        "Manifest and original unaccepted ThreeInverses pins differ")
require(all(is40(value) for value in producer["source_git_blobs"].values()),
        "Pending exact successful producer source")
require(manifest["registry_key"]==restorer.TARGET_PROJECT,"Wrong registry key")
targets=manifest["targets"]
require([t["module"] for t in targets]==restorer.TARGET_MODULES,"Wrong target scope/order")
require(len(targets)==2 and len(manifest["endpoints"])==2,"Two roots and two audits required")
keys={restorer.FOUNDATION:restorer.FOUNDATION_KEY,
      restorer.ONE_INVERSE:restorer.PRODUCER_ACCEPTED_KEYS[restorer.ONE_INVERSE]}
require(manifest["accepted_dependencies"]==keys,"Exactly two accepted imports required")
require(manifest["dependency_donors"]=={m:"neighbour" for m in restorer.MODULES},
        "Wrong accepted-donor mapping")
for key in ["expected_fresh_modules","expected_fresh_replays",
            "expected_audited_endpoints","expected_imported_project_modules"]:
 require(manifest[key]==2,"Wrong bounded scope: "+key)
require(git("rev-parse","HEAD^")==base,"Candidate is not the reviewed direct child")
if "GITHUB_SHA" in os.environ:
 require(git("rev-parse","HEAD")==os.environ["GITHUB_SHA"],"Workflow source identity mismatch")
changed=set(git("diff","--name-only",base,"HEAD").splitlines())
active={name for name in changed if name.startswith("lean/")}
expected={t["source_path"] for t in targets}|{manifest["registry_path"]}
require(active==expected,"Active changes must be exactly two sources and their registry")
for name in changed:
 require(name in active or name==manifest["workflow_path"] or
         (name.startswith("research/checkpoints/serotine90-zero-gap-predecessor/")
          and not name.endswith(".lean")),"Unexpected changed path: "+name)
protected=["tools/verify.py","tools/lean_source.py","lean/lakefile.lean","lean/lakefile.toml",
 "lean/lake-manifest.json","lean/lean-toolchain","lean/registry.json","lean/registry_policy.json",
 ".github/workflows/verify.yml","AGENTS.md"]
subprocess.run(["git","diff","--exit-code",base,"HEAD","--",*protected],check=True)
require(set(manifest["ownership_files"])==set(manifest["ownership_file_blobs"]),
        "Ownership pin coverage mismatch")
for name,blob in manifest["ownership_file_blobs"].items():
 require(is40(blob) and git("hash-object",name)==blob,"Original ownership file changed: "+name)
for target in targets:
 module=target["module"]
 require(target["source_path"]==restorer.source_path(module)
         and target["source_git_blob"]==restorer.TARGET_BLOBS[module]
         and target["imports"]==restorer.TARGET_IMPORTS[module]
         and target["endpoints"]==restorer.TARGET_ENDPOINTS[module],
         "Target metadata mismatch: "+module)
 path=root/target["source_path"]
 require(git("hash-object",str(path))==target["source_git_blob"],"Target source pin mismatch")
 require(path.read_bytes()==(root/target["source_checkpoint_path"]).read_bytes(),
         "Target checkpoint differs")
 require([line for line in path.read_text().splitlines() if line.startswith("import ")]
         ==["import "+name for name in target["imports"]],"Target imports changed")
 names=re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",path.read_text(),re.MULTILINE)
 require([n if n.startswith(module+".") else module+"."+n for n in names]==target["endpoints"],
         "Target audit declarations changed")
require(manifest["endpoints"]==restorer.ENDPOINTS,"Ordered audits changed")
registry=json.loads((root/manifest["registry_path"]).read_text())
require(list(registry)==[restorer.TARGET_PROJECT],"Wrong registry ownership")
entry=registry[restorer.TARGET_PROJECT]
require(entry["roots"]==entry["modules"]==restorer.TARGET_MODULES,"Registry root scope changed")
require(entry["endpoints"]==restorer.ENDPOINTS and
        entry["endpoint_modules"]=={e:t["module"] for t in targets for e in t["endpoints"]},
        "Registry endpoint ownership changed")
for name,digest in restorer.CONTROL_PINS.items():
 require(sha((root/name).read_bytes())==digest,"Canonical control changed: "+name)
require((root/"lean/lean-toolchain").read_text().strip()==restorer.TOOLCHAIN,"Toolchain changed")
outputs={"base_commit":base,"producer_run_id":str(producer["run_id"]),
 "producer_artifact_name":producer["artifact_name"],
 "producer_artifact_id":str(producer["artifact_id"]),
 "compiled_run_id":str(compiled["run_id"]),
 "compiled_artifact_name":compiled["artifact_name"],
 "compiled_artifact_id":str(compiled["artifact_id"])}
if os.environ.get("GITHUB_OUTPUT"):
 with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as stream:
  for key,value in outputs.items():
   require("\n" not in value and "\r" not in value,"Invalid workflow output")
   stream.write(key+"="+value+"\n")
print(json.dumps({"status":"EXACT_TWO_CONTROL_TARGETS_PINNED",**outputs},sort_keys=True))
