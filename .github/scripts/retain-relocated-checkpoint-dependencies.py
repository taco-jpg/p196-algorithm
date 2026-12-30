"""Keep moved checkpoint dependencies verifiable from their exact archived source."""
from pathlib import Path

def replace_file(path, old, new):
    target = Path(path)
    text = target.read_text()
    if new in text:
        return
    assert text.count(old) == 1, path
    target.write_text(text.replace(old, new))

name = "tools/audit_historical_organization.py"
replace_file(name, "import posixpath\n", "import posixpath\nfrom pathlib import PurePosixPath\n")
replace_file(name, "        if self.rows is None:\n            raw =", "        if self.rows is None:\n            if not (self.root / BINDINGS).exists():\n                self.rows = {}\n                return\n            raw =")
path = Path(name)
text = path.read_text()
if "def relocated_dependency(" not in text:
    path.write_text(text + '''

def relocated_dependency(root, manifest, target, expected, size, role,
                         historical=None, expected_git_blob=None):
    """Validate absent Lean source against the pre-relocation published snapshot."""
    live = root / target
    if live.is_symlink():
        return None
    if live.is_file():
        live_blob, live_digest, live_size = identity(live.read_bytes())
        if (live_digest, live_size) == (expected, size) and (expected_git_blob is None or live_blob == expected_git_blob):
            return None
    relative = PurePosixPath(target)
    if not (target.startswith("lean/P196/") and target.endswith(".lean")
            and relative.as_posix() == target and ".." not in relative.parts):
        return None
    snapshot = "085c86967571ba6478494e78f03100df3157c750"
    audit = RelocatedLeanAudit(root)
    audit.retained_ancestor(snapshot)
    original = audit.source(snapshot, target)
    file_blob, digest, length = identity(original)
    require(digest == expected and length == size
            and (expected_git_blob is None or expected_git_blob == file_blob),
            "Original moved dependency identity differs: " + target)
    return {"manifest": manifest, "declared_path": historical or target,
            "role": role, "resolved_path": target, "status": "verified-historical-git",
            "expected_sha256": expected, "expected_bytes": size,
            "snapshot_commit": snapshot, "snapshot_path": target,
            "snapshot_bytes": length, "snapshot_sha256": digest, "snapshot_git_blob_sha1": file_blob,
            "detail": "Exact archived source matched the frozen dependency record."}
''')

name = "tools/audit_current_mask_checkpoint.py"
replace_file(name, "import tarfile\n", "import tarfile\nfrom audit_historical_organization import relocated_dependency\n")
replace_file(name,
    "def live_result(root,rows,check,name,target,expected,size,historical=None):\n    raw=rawfile(root,target)",
    "def live_result(root,rows,check,name,target,expected,size,historical=None):\n"
    "    archived = relocated_dependency(root, name, target, expected, size,\n"
    "                                   'retained-current-mask-historical-payload', historical)\n"
    "    if archived is not None:\n"
    "        rows.append(archived)\n"
    "        return\n"
    "    raw=rawfile(root,target)")

name = "tools/audit_manager529_zero_orbit.py"
replace_file(name, "import re\n", "import re\nfrom audit_historical_organization import relocated_dependency\n")
replace_file(name,
    '            check(name,target,dig,size,historical=src,role="transported-file",\n'
    '                  expected_git_blob=dep["source_git_blob"] if dep else None)\n'
    '            rows[-1]["role"]="historical-reuse-retained-source"',
    '            expected_blob = dep["source_git_blob"] if dep else None\n'
    '            archived = relocated_dependency(root, name, target, dig, size,\n'
    '                                           "historical-reuse-retained-source", src, expected_blob)\n'
    '            if archived is not None:\n'
    '                rows.append(archived)\n'
    '            else:\n'
    '                check(name,target,dig,size,historical=src,role="transported-file",\n'
    '                      expected_git_blob=expected_blob)\n'
    '                rows[-1]["role"]="historical-reuse-retained-source"')
replace_file("tools/test_audit_manager529_zero_orbit.py",
    '        self.assertEqual(sum(r["status"]=="verified" for r in rows),36)',
    '        self.assertEqual(sum(r["status"] in {"verified", "verified-historical-git"} for r in rows),36)')

replace_file("tools/test_audit_current_mask_checkpoint.py",
    '            result,rows=self.run_manifest(sub)\n            self.assertEqual(result["status"],"inspected")',
    '            result,rows=self.run_manifest(sub)\n            self.assertEqual(result["status"],"inspected",result.get("errors"))')
replace_file("tools/test_audit_manager529_zero_orbit.py",
    '        result,rows=self.inspect("REUSE_MANIFEST.json")\n        self.assertEqual(result["status"],"inspected")',
    '        result,rows=self.inspect("REUSE_MANIFEST.json")\n        self.assertEqual(result["status"],"inspected",result.get("errors"))')

from pathlib import Path
import json
import subprocess

repo_root = Path(".")
historical_main = "085c86967571ba6478494e78f03100df3157c750"
requested = set()
for manifest in (repo_root / "research/checkpoints/current-mask-quotient-196").rglob("dependency-source-object-manifest.json"):
    requested.update("lean/" + row["source_path"] for row in json.loads(manifest.read_bytes()).values())
reuse_manifest = repo_root / "research/checkpoints/manager529-zero-orbit/REUSE_MANIFEST.json"
for row in json.loads(reuse_manifest.read_bytes())["files"]:
    name = row["source"].removeprefix("/tmp/src/")
    if name.startswith("lean/P196/") and name.endswith(".lean"):
        requested.add(name)
blobs = set()
for entry in subprocess.check_output(["git", "ls-tree", "-r", "-z", historical_main, "--", "lean/P196"]).split(b"\0"):
    if not entry:
        continue
    descriptor, name = entry.split(b"\t", 1)
    if name.decode() in requested:
        blobs.add(descriptor.split()[2])
object_list = b"\n".join(sorted(blobs)) + b"\n"
present = subprocess.check_output(["git", "--no-lazy-fetch", "cat-file", "--batch-check"], input=object_list)
missing = [line.split()[0].decode() for line in present.splitlines() if line.endswith(b" missing")]
if missing:
    import base64
    for oid in missing:
        response = subprocess.check_output(["gh", "api", "repos/taco-jpg/p196-algorithm/git/blobs/" + oid])
        item = json.loads(response)
        assert item["encoding"] == "base64" and item["sha"] == oid
        data = base64.b64decode(item["content"])
        written = subprocess.check_output(["git", "hash-object", "-w", "--stdin"], input=data).decode().strip()
        assert written == oid
print(f"Prepared {len(blobs)} exact frozen dependency blob identities.")
