from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
OUT = Path(os.environ["RUNNER_TEMP"]) / "13b-neutral-right-constructive-converse"

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

raw_inputs = (HERE / "inputs.json").read_bytes()
require(digest(raw_inputs) == os.environ["INPUTS_SHA256"], "exact input pin mismatch")
spec = json.loads(raw_inputs)
head = os.environ["GITHUB_SHA"]
require(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "invalid source head")
raw_report = (OUT / "verification.json").read_bytes()
report = json.loads(raw_report)
wrapper = json.loads((OUT / "wrapper_receipt.json").read_bytes())
require(report.get("source_commit") == head, "official report source mismatch")
require(report.get("status") == "passed" and report.get("mode") == "changed",
        "official changed gate did not pass")
require(all(report.get("phases", {}).get(p, {}).get("status") == "passed"
            for p in ("rules", "build", "kernel_replay", "axioms")),
        "official gate phases incomplete")
require(wrapper.get("status") == "PASS" and wrapper.get("exit_code") == 0,
        "official wrapper did not pass")
require(wrapper.get("official_report_sha256") == digest(raw_report),
        "wrapper/report identity mismatch")
catalog_path = "tools/research_catalog.py"
catalog_sha = digest((ROOT / catalog_path).read_bytes())
require(catalog_sha == spec["file_sha256"][catalog_path], "catalog source mismatch")
sys.path.insert(0, str(ROOT / "tools"))
from research_catalog import OUTPUTS
require(isinstance(OUTPUTS, (tuple, list)) and len(OUTPUTS) > 0,
        "canonical outputs missing")
require(all(isinstance(p, str) for p in OUTPUTS) and len(set(OUTPUTS)) == len(OUTPUTS),
        "canonical output paths must be distinct strings")
target = OUT / "canonical_maintenance"
target.mkdir(exist_ok=False)
files = {}
for rel in OUTPUTS:
    pure = PurePosixPath(rel)
    require(not pure.is_absolute() and ".." not in pure.parts and str(pure) == rel,
            "unsafe canonical output path")
    src = (ROOT / rel).resolve()
    require(src.is_relative_to(ROOT) and src.is_file(), "missing canonical output: " + rel)
    data = src.read_bytes()
    dst = target / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(data)
    files[rel] = {
        "source_path": rel,
        "artifact_path": "canonical_maintenance/" + rel,
        "sha256": digest(data),
        "bytes": len(data),
    }
manifest = {
    "schema": "p196-count-flux-canonical-maintenance-export-v1",
    "status": "COPIED_ACTUAL_GENERATED_BYTES_AFTER_SUCCESSFUL_MAINTENANCE",
    "source_commit": head,
    "inputs_sha256": digest(raw_inputs),
    "official_report_sha256": digest(raw_report),
    "catalog_source_path": catalog_path,
    "catalog_source_sha256": catalog_sha,
    "outputs_source": "research_catalog.OUTPUTS",
    "output_count": len(files),
    "files": files,
    "new_generation": 0,
    "new_mathematical_execution": 0,
    "ref_updates": 0,
}
(target / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"status": manifest["status"], "output_count": len(files),
                  "source_commit": head}), flush=True)
