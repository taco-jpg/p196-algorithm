from pathlib import Path
import difflib, hashlib, json, re
B = Path(__file__).resolve().parent
progress = json.loads((B / "RUN_PROGRESS.json").read_text())
module = progress["failed_module"]
row = progress["module_records"][module]
assert row["status"] == "FAILED_LOCAL_DIAGNOSTIC"
log = Path(row["records"][-1]["log_path"]).read_text()
errors = [line for line in log.splitlines() if ": error:" in line]
assert errors and all(line.endswith("error: no goals to be solved") for line in errors), errors
numbers = [int(re.search(r":(\d+):\d+: error:", line).group(1)) for line in errors]
source_path = B / "work" / (module.replace(".", "/") + ".lean")
source = source_path.read_text()
digest = lambda text: hashlib.sha256(text.encode()).hexdigest()
assert digest(source) == row["source_sha256"]
lines = source.splitlines(True)
for number in numbers:
    assert lines[number - 1] == "    omega\n"
    assert lines[number - 2].strip().startswith("rw [")
repaired = "".join(line for number, line in enumerate(lines, 1) if number not in numbers)
short = module.rsplit(".", 1)[-1]
original_path = B / "repairs" / (short + "R1") / "original.lean.txt"
original = original_path.read_text()
assert digest(original) == row["original_source_sha256"]
dest = B / "repairs" / (short + "R2")
dest.mkdir(parents=True, exist_ok=True)
contents = {
    "original.lean.txt": original, "r1.lean.txt": source, "repaired.lean.txt": repaired,
    "R1_TO_R2.diff": "".join(difflib.unified_diff(source.splitlines(True), repaired.splitlines(True), fromfile="r1", tofile="r2")),
    "SOURCE.diff": "".join(difflib.unified_diff(original.splitlines(True), repaired.splitlines(True), fromfile="original", tofile="r2")),
}
for name, text in contents.items():
    path = dest / name
    if path.exists():
        assert path.read_text() == text
    else:
        path.write_text(text)
metadata = {
    "status": "R2_PROOF_SCRIPT_REPAIR_PENDING_NATIVE", "module": module,
    "original_sha256": digest(original), "r1_sha256": digest(source),
    "source_sha256": digest(repaired), "source_bytes": len(repaired.encode()),
    "r1_failure": row["records"][-1]["log_path"], "removed_r1_lines": numbers,
    "r2_change": "Delete only the concrete no-goals omega tactics after preceding rw already closes each numeral equation.",
    "public_types_and_full_audit_unchanged": True,
}
(dest / "REPAIR.json").write_text(json.dumps(metadata, indent=2) + "\n")
source_path.write_text(repaired)
print(json.dumps(metadata))
