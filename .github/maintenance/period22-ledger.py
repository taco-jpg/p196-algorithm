"""Keep the original computation and report bytes individually recoverable."""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

base = sys.argv[1]
items = json.loads(Path(sys.argv[2]).read_bytes())

def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args])

def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

with Path("docs/audit/original-tree.tsv").open(newline="") as stream:
    original = {row["original_path"]: row["git_blob_sha1"]
                for row in csv.DictReader(stream, delimiter="\t")}
path = Path("docs/audit/preservation_changes.json")
ledger = json.loads(path.read_bytes())
mappings = ledger["path_mappings"]
by_current = {row["current_prefix"]: row for row in mappings}
changes = {row["path"]: row for row in ledger["changes"]}
reason = "Organize the period-twenty-two weighted cut-history computation with its independent control and reproducibility script. Change only filesystem references and document labels."
destinations = {}
for item in items:
    before, after = item["from"], item["to"]
    data_before = git("show", base + ":" + before)
    data_after = Path(after).read_bytes()
    assert blob(data_before) == item["before_git_blob"], before
    assert git("ls-tree", "HEAD", "--", after).decode().startswith(item["mode"] + " blob "), after
    mapped = by_current.get(before)
    name = mapped["original_prefix"] if mapped else before
    prior = original.get(name)
    if before != after:
        destinations[before] = after
        if prior and mapped is None:
            mapped = dict(original_prefix=name, retained_snapshot=base,
                          retained_git_blob=blob(data_before),
                          retained_sha256=hashlib.sha256(data_before).hexdigest())
            mappings.append(mapped)
        if mapped:
            mapped.update(current_prefix=after, current_sha256=hashlib.sha256(data_after).hexdigest(),
                          reason=(mapped.get("reason", "") + " " + reason).strip())
    if prior and prior != blob(data_after):
        record = changes.get(name, dict(path=name, original_git_blob=prior))
        record.update(current_path=after, current_sha256=hashlib.sha256(data_after).hexdigest(),
                      reason=(record.get("reason", "") + " " + reason).strip())
        changes[name] = record
for record in ledger["canonicalized_duplicates"]:
    for name in ("canonical", "redirect"):
        if record.get(name) in destinations:
            record[name] = destinations[record[name]]
ledger["changes"] = list(changes.values())
ledger["period_twenty_two_computation_organization"] = dict(base=base, moves=items)
path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n")
