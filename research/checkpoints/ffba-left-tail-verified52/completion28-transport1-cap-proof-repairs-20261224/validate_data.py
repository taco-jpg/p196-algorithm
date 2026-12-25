from pathlib import Path
import difflib
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(data).hexdigest()
def headers(text):
    rows = []
    for m in re.finditer(r"^(?:(private)\s+)?(theorem|def|abbrev)\s+([A-Za-z0-9_']+)", text, re.M):
        end = text.index(":=", m.start())
        rows.append({"name": m.group(3), "private": bool(m.group(1)),
                     "kind": m.group(2), "header": text[m.start():end].rstrip()})
    return rows
manifest = json.loads((BASE / "manifest.json").read_text())
reports = []
for item in manifest["selected_successors"]:
    name = item["module"].rsplit(".", 1)[1]
    directory = BASE / name
    old_raw = (directory / "original/source.lean").read_bytes()
    new_raw = (directory / (name + ".lean")).read_bytes()
    old = old_raw.decode()
    new = new_raw.decode()
    assert sha(old_raw) == item["original_source_sha256"]
    assert sha(new_raw) == item["successor_source_sha256"]
    assert len(new_raw) == item["successor_source_utf8_bytes"]
    expected = old
    for edit in item["exact_edits"]:
        assert expected.count(edit["old"]) == 1
        expected = expected.replace(edit["old"], edit["new"], 1)
    assert new == expected
    restored = new
    for edit in reversed(item["exact_edits"]):
        assert restored.count(edit["new"]) == 1
        restored = restored.replace(edit["new"], edit["old"], 1)
    assert restored == old
    for pattern in [r"^import .*$", r"^set_option .*$", r"^#print axioms .*$"]:
        assert re.findall(pattern, old, re.M) == re.findall(pattern, new, re.M)
    before = headers(old)
    after = headers(new)
    assert before == after
    assert len([x for x in before if not x["private"]]) == 1
    receipt_raw = (directory / "original/receipt.json").read_bytes()
    log_raw = (directory / "original/compile.log").read_bytes()
    binding_raw = (directory / "original/extraction_binding.json").read_bytes()
    assert sha(receipt_raw) == item["original_receipt_sha256"]
    assert sha(log_raw) == item["original_compile_log_sha256"]
    assert sha(binding_raw) == item["original_extraction_binding_sha256"]
    receipt = json.loads(receipt_raw)
    extraction = json.loads(binding_raw)
    assert receipt["source_sha256"] == sha(old_raw)
    assert receipt["passed"] is False
    assert len(receipt["steps"]) == 1
    assert receipt["steps"][0]["name"] == "compile"
    assert receipt["steps"][0]["exit_code"] == 1
    assert receipt["steps"][0]["log_sha256"] == sha(log_raw)
    actual_source = Path(extraction["directory"]) / (name + ".lean")
    assert actual_source.read_bytes() == old_raw
    diff = "".join(difflib.unified_diff(old.splitlines(keepends=True),
        new.splitlines(keepends=True), fromfile="original/source.lean",
        tofile=name + ".lean"))
    (directory / "proof_only.diff").write_text(diff)
    reports.append({
        "module": item["module"], "original_source_sha256": sha(old_raw),
        "successor_source_sha256": sha(new_raw),
        "actual_extracted_source_byte_equal": True,
        "headers_exact": True, "declaration_count": len(before),
        "public_endpoints": [x["name"] for x in before if not x["private"]],
        "imports_options_audits_exact": True,
        "inverse_delta_recovers_original_bytes": True,
        "changed_sites": len(item["exact_edits"]),
        "diff_sha256": sha(diff.encode()), "receipt_sha256": sha(receipt_raw),
        "compile_log_sha256": sha(log_raw)
    })
result = {
    "schema": "p196-proof-repair-data-validation-v1",
    "status": "PASS_DATA_ONLY",
    "execution": "LOCAL_NATIVE_PYTHON_TEXT_AND_JSON_ONLY",
    "original_run_id": manifest["original_run_id"],
    "modules": reports,
    "module_count": len(reports),
    "public_endpoint_count": sum(len(x["public_endpoints"]) for x in reports),
    "changed_proof_sites": sum(x["changed_sites"] for x in reports),
    "compiler_calls": 0, "checker_calls": 0, "numeric_queries": 0,
    "accepted_proof_reruns": 0, "object_reads": 0, "intake_calls": 0,
    "network_calls": 0
}
(BASE / "source_validation.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": result["status"], "modules": len(reports),
                  "public_endpoints": result["public_endpoint_count"],
                  "proof_sites": result["changed_proof_sites"]}))
