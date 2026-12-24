"""Recover one exact previously accepted dependency; never write a replay ledger."""
import base64, hashlib, io, json, os, urllib.request, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PINS = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/temporal_recovery_pins.json"
pins = json.loads(PINS.read_text())
def sha(data):
    return hashlib.sha256(data).hexdigest()
def require(condition, message):
    if not condition:
        raise RuntimeError(message)
ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
original_ledger = ledger_path.read_bytes()
require(sha(original_ledger) == pins["working_original_B_ledger_sha256"], "Original B ledger hash")
ledger = json.loads(original_ledger)
require(ledger.get(pins["module"]) == pins["replay_key"], "Existing accepted dependency key missing")
toolchain = (ROOT / "lean/lean-toolchain").read_text().strip()
require(toolchain == pins["toolchain"], "Toolchain mismatch")
url = "https://api.github.com/repos/" + pins["repository"] + "/git/blobs/" + pins["archive_git_blob"]
request = urllib.request.Request(url, headers={"Accept":"application/vnd.github+json", "Authorization":"Bearer " + os.environ["GITHUB_TOKEN"], "User-Agent":"p196-exact-existing-dependency"})
with urllib.request.urlopen(request, timeout=90) as response:
    payload = response.read(8000001)
require(len(payload) <= 8000000, "Archive response limit")
blob = json.loads(payload)
require(blob["sha"] == pins["archive_git_blob"] and blob["encoding"] == "base64", "Original Git blob identity")
archive = base64.b64decode("".join(blob["content"].split()), validate=True)
require(len(archive) == pins["archive_bytes"] and sha(archive) == pins["archive_sha256"], "Original archive integrity")
contents = {}
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    names = z.namelist()
    for entry in pins["files"]:
        member = entry["member"]
        require(names.count(member) == 1, "Duplicate or absent original member")
        require(z.getinfo(member).file_size <= 10000000, "Original member size limit")
        data = z.read(member)
        require(sha(data) == entry["sha256"], "Original member hash mismatch: " + member)
        if "bytes" in entry:
            require(len(data) == entry["bytes"], "Original member length")
        target = ROOT / entry["destination"]
        require(target.resolve().is_relative_to(ROOT), "Destination outside repository")
        if entry["action"] == "COMPARE_ONLY":
            require(target.read_bytes() == data, "Current source differs from accepted source")
        else:
            require(entry["action"] == "RESTORE_EXACT_BYTES", "Unknown restoration action")
        contents[member] = data
base = "lean/P196/Agent119EightFamilies/TemporalResidues"
digest = hashlib.sha256(toolchain.encode())
digest.update(contents[base + ".olean"])
digest.update(contents[base + ".trace"])
require(digest.hexdigest() == pins["replay_key"], "Original source-object-trace replay key mismatch")
for entry in pins["files"]:
    if entry["action"] != "RESTORE_EXACT_BYTES":
        continue
    target = ROOT / entry["destination"]
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_name(target.name + ".exact-restore-tmp")
    temporary.write_bytes(contents[entry["member"]])
    temporary.replace(target)
    require(sha(target.read_bytes()) == entry["sha256"], "Restored object changed")
require(ledger_path.read_bytes() == original_ledger, "Ledger changed during dependency restoration")
receipt = {"status":"EXACT_EXISTING_DEPENDENCY_RESTORED", "module":pins["module"], "source_commit":os.environ["GITHUB_SHA"], "archive_git_blob":pins["archive_git_blob"], "archive_sha256":pins["archive_sha256"], "source_sha256":pins["files"][0]["sha256"], "object_sha256":pins["files"][1]["sha256"], "trace_sha256":pins["files"][2]["sha256"], "existing_replay_key":pins["replay_key"], "unchanged_ledger_sha256":sha(original_ledger), "lean_invocations":0, "ledger_entries_modified":False, "new_proof_acceptance_claimed":False}
output = Path(os.environ["RUNNER_TEMP"]) / "x07-temporal-existing-reuse.json"
text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
output.write_text(text)
print(text, end="", flush=True)
