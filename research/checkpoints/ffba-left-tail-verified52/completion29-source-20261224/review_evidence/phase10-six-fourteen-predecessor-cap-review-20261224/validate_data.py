from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()
def imports(text):
    return re.findall(r"^import\s+(\S+)\s*$", text, re.M)

bindings = json.loads((BASE / "dependency_bindings.json").read_text())
manifest = json.loads((BASE / "author_manifest.json").read_text())
selected = bindings["selected"]
source_path = BASE / "source" / "RootEightPhaseTenSixFourteenPredecessor.lean"
data = source_path.read_bytes()
text = data.decode()
assert digest(data) == selected["source_sha256"] == "053dcee646c20f9c28e8c7739eb5a69f128dc691fe64572270c7a305c5eb83b6"
assert len(data) == selected["source_utf8_bytes"] == 5553
assert imports(text) == selected["imports"]
assert manifest["modules"] == [selected]
assert re.findall(r"^theorem\s+(\w+)", text, re.M) == [
    "phase10_eleven_fourteen_predecessor",
    "returning_phase10_six_fourteen_earlier_heads",
]
audits = ["UniformCapLeftTailDynamics.PhaseTenSixFourteen." + x
          for x in re.findall(r"^#print axioms (\S+)$", text, re.M)]
assert audits == selected["endpoints"]
accepted = []
for row in bindings["accepted_support"]:
    raw = (BASE / row["path"]).read_bytes()
    assert digest(raw) == row["source_sha256"]
    assert len(raw) == row["source_utf8_bytes"]
    assert imports(raw.decode()) == row["imports"]
    accepted.append({"module": row["module"], "source_sha256": digest(raw),
                     "source_and_imports_exact": True,
                     "object_sha256_metadata_only": row["object_sha256"]})
pending = bindings["pending_direct_dependency"]
assert digest((BASE / pending["path"]).read_bytes()) == pending["source_sha256"]
assert digest((BASE / "pending_dependency/independent_review.json").read_bytes()) == pending["independent_review_sha256"]
report = {
    "schema": "p196-independent-source-data-validation-v1",
    "status": "PASS_DATA_ONLY",
    "execution": "LOCAL_NATIVE_PYTHON_TEXT_AND_JSON_ONLY",
    "selected_module_count": 1, "selected_endpoint_count": 2,
    "source_sha256": digest(data), "source_utf8_bytes": len(data),
    "accepted_core_sha256_metadata": bindings["accepted_context"]["core_sha256"],
    "accepted_support": accepted,
    "pending_direct_dependency": pending["source_sha256"],
    "source_or_proof_execution": False,
    "compiler_calls": 0, "checker_calls": 0, "numeric_queries": 0,
    "object_reads": 0, "intake_calls": 0, "network_calls": 0
}
(BASE / "validation.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": report["status"], "source": digest(data),
                  "accepted_support": len(accepted), "endpoints": len(audits)}))
