"""Read original accepted-A proof keys without changing a ledger or invoking Lean."""
import hashlib, json, os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
mapping = json.loads((ROOT / "calculation/direct196_odd_overflow_5c8c/publication/accepted_A_main_publication_map.json").read_text())
lean = ROOT / "lean"
ledger_path = lean / ".lake/kernel-replay-ok.json"
ledger_bytes = ledger_path.read_bytes()
ledger_sha = hashlib.sha256(ledger_bytes).hexdigest()
assert ledger_sha == "5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09"
ledger = json.loads(ledger_bytes)
toolchain = (lean / "lean-toolchain").read_text().strip()
rows = []
assert len(mapping["additions"]) == 85
for entry in mapping["additions"]:
    module = entry["module"]
    source_match = hashlib.sha256((ROOT / entry["path"]).read_bytes()).hexdigest() == entry["source_sha256"]
    assert source_match, module
    base = lean / ".lake/build/lib/lean" / Path(*module.split("."))
    obj, trace = base.with_suffix(".olean"), base.with_suffix(".trace")
    key = None
    if obj.is_file():
        digest = hashlib.sha256(toolchain.encode())
        digest.update(obj.read_bytes())
        if trace.is_file():
            digest.update(trace.read_bytes())
        key = digest.hexdigest()
    rows.append({"module": module, "source_matches": source_match, "object_present": obj.is_file(), "trace_present": trace.is_file(), "ledger_key_present": module in ledger, "ledger_key_matches": key is not None and ledger.get(module) == key})
report = {"status": "READ_ONLY_ORIGINAL_NATIVE_LEDGER_INVENTORY", "source_commit": os.environ["GITHUB_SHA"], "accepted_source": mapping["accepted_snapshot"], "main_snapshot": mapping["main_snapshot"], "ledger_sha256": ledger_sha, "toolchain": toolchain, "lean_invocations": 0, "ledger_entries_modified": False, "counts": {field: sum(row[field] for row in rows) for field in ("source_matches", "object_present", "trace_present", "ledger_key_present", "ledger_key_matches")}, "modules": rows}
assert hashlib.sha256(ledger_path.read_bytes()).hexdigest() == ledger_sha
output = Path(os.environ["RUNNER_TEMP"]) / "x07-publication-native-inventory.json"
text = json.dumps(report, indent=2, sort_keys=True) + "\n"
output.write_text(text)
print("PUBLICATION_NATIVE_INVENTORY_BEGIN", flush=True)
print(text, end="", flush=True)
print("PUBLICATION_NATIVE_INVENTORY_END", flush=True)
print(json.dumps({"inventory_sha256": hashlib.sha256(text.encode()).hexdigest(), "bytes": len(text.encode()), "counts": report["counts"]}), flush=True)
