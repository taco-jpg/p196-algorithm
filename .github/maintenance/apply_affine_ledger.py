"""Verify the exact source-and-path receipt and update the repository preservation ledger."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.run(["git", *args], check=True, capture_output=True).stdout


delta = json.loads(Path(sys.argv[1]).read_bytes())
summary = delta["summary"]
base = summary["baseline_commit"]
source = summary["lean_candidate"]
for row in summary["paths"]:
    old_path, new_path = row["from"], row["to"]
    old_entry = git("ls-tree", base, "--", old_path).split()
    new_entry = git("ls-tree", source, "--", new_path).split()
    assert old_entry[:3] == [row["git_mode"].encode(), b"blob", row["before_git_blob"].encode()], old_path
    assert new_entry[:3] == [row["git_mode"].encode(), b"blob", row["after_git_blob"].encode()], new_path
    assert sha256(git("show", base + ":" + old_path)) == row["before_sha256"], old_path
    assert sha256(Path(new_path).read_bytes()) == row["after_sha256"], new_path
    if old_path != new_path:
        assert not Path(old_path).exists(), old_path

path = Path("docs/audit/preservation_changes.json")
assert path.read_bytes() == git("show", base + ":" + str(path))
ledger = json.loads(path.read_bytes())
for name, field in (("changes", "path"), ("mappings", "original_prefix")):
    key = "changes" if name == "changes" else "path_mappings"
    changes = dict(delta[name])
    records = [changes.pop(row[field], row) for row in ledger[key]]
    records.extend(changes.values())
    ledger[key] = records
ledger["affine_run_subject_migration"] = summary
path.write_text(json.dumps(ledger, indent=2) + "\n")
