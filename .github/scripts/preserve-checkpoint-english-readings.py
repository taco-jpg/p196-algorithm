"""Preserve frozen handoffs and render their English reading copies."""
from hashlib import sha1, sha256
from pathlib import Path
import gzip
import io
import json
import re
import subprocess
import tarfile

counts = {
  "research/checkpoints/494839-source-progress-cp432/frontier43_additional/HANDOFF.md": 6,
  "research/checkpoints/494839-source-progress-cp432/frontier43_repairs/HANDOFF.md": 5,
  "research/checkpoints/494839-source-progress-cp432/frontier_refined_peer/HANDOFF.md": 4,
  "research/checkpoints/494839-source-progress-cp432/semantic43_copied/HANDOFF.md": 4,
  "research/checkpoints/494839-source-progress-cp432/semantic43_repairs/HANDOFF.md": 5,
  "research/checkpoints/494839-source-progress-cp432/semantic69_future/HANDOFF.md": 6,
  "research/checkpoints/494839-source-progress-cp433/frontier17_sixth_nine/packet/HANDOFF.md": 4,
  "research/checkpoints/494839-source-progress-cp433/legacy39_zero_repair/packet/HANDOFF.md": 3,
  "research/checkpoints/494839-source-progress-cp433/root43_oom_peer/HANDOFF.md": 3,
  "research/checkpoints/494839-source-progress-cp433/semantic13_seven_late/HANDOFF.md": 5
}
ledger = Path("docs/audit/documentation_translation_provenance.json")
value = json.loads(ledger.read_bytes())
archive = Path(value["archive"]["path"])
assert sha256(archive.read_bytes()).hexdigest() == value["archive"]["sha256"]
with tarfile.open(archive, "r:gz") as packed:
    originals = {m.name: packed.extractfile(m).read() for m in packed if m.isfile()}
assert set(originals) == set(value["documents"])
base = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

def git_blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

updates = {}
for name, expected_lines in counts.items():
    path = Path(name)
    raw = path.read_bytes()
    source = raw.decode()
    assert name not in originals, name
    assert sum("\u548c" in line for line in source.splitlines()) == expected_lines, name
    assert raw.count("\u548c".encode()), name
    reading = re.sub(r"[ \t]*\u548c[ \t]*", " and ", source).encode()
    assert reading != raw and "\u548c".encode() not in reading
    updates[name] = raw, reading

all_digests = {sha256(original).hexdigest(): name for name, (original, _) in updates.items()}
matches = subprocess.run(
    ["git", "grep", "-I", "-l", "-F", "-f", "-", "--", ":(glob)**/*.json",
     ":(exclude)docs/catalog/**", ":(exclude)docs/audit/reference_audit.json",
     ":(exclude)docs/audit/checkpoint_audit.json"],
    input="".join(h + "\n" for h in all_digests).encode(), capture_output=True,
)
if matches.returncode not in (0, 1):
    raise RuntimeError(matches.stderr.decode())
manifests = {name: {} for name in updates}
for name in matches.stdout.decode().splitlines():
    raw = Path(name).read_bytes()
    for digest, document in all_digests.items():
        if digest.encode() in raw:
            manifests[document][name] = {"sha256": sha256(raw).hexdigest(), "git_blob_sha1": git_blob(raw)}
for name, (raw, reading) in updates.items():
    originals[name] = raw
    value["documents"][name] = {
        "archive_member": name,
        "source_commit": base,
        "original": {"bytes": len(raw), "sha256": sha256(raw).hexdigest(), "git_blob_sha1": git_blob(raw)},
        "current": {"bytes": len(reading), "sha256": sha256(reading).hexdigest()},
        "manifests": manifests[name],
    }
    Path(name).write_bytes(reading)

archive_bytes = io.BytesIO()
with gzip.GzipFile(filename="", mode="wb", fileobj=archive_bytes, mtime=0) as compressed:
    with tarfile.open(mode="w|", fileobj=compressed, format=tarfile.PAX_FORMAT) as packed:
        for name, raw in sorted(originals.items()):
            member = tarfile.TarInfo(name)
            member.size = len(raw)
            member.mode = 0o644
            packed.addfile(member, io.BytesIO(raw))
new_archive = archive_bytes.getvalue()
archive.write_bytes(new_archive)
value["archive"].update(bytes=len(new_archive), sha256=sha256(new_archive).hexdigest())
ledger.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

verifier = Path("tools/audit_checkpoints.py")
code = verifier.read_text()
guard = 'and isinstance(document, dict) and document.get("archive_member") == name,'
assert code.count(guard) == 1
code = code.replace(guard, 'and isinstance(document, dict) and document.get("archive_member") == name\n'
                           '                           and _digest(document.get("source_commit", value["source_commit"]), 40),')
old_report = 'provenance_path=self.PATH, recorded_source_commit=self.source_commit,'
assert code.count(old_report) == 1
code = code.replace(old_report, 'provenance_path=self.PATH, recorded_source_commit=document.get("source_commit", self.source_commit),')
protected = '         "tools/research_catalog.py", "tools/source_coverage.py"}),'
assert code.count(protected) == 1
code = code.replace(protected, '         "tools/research_catalog.py", "tools/source_coverage.py", "tools/audit_preservation.py"}),')
original_tool = Path("tools/audit_preservation.py").read_bytes()
assert len(original_tool) == 5533 and sha256(original_tool).hexdigest() == "93f7256e2bbbea09271bf9154836438dce3a6a7ace3b7718ec089b5f080971db"
assert git_blob(original_tool) == "fc2a41fb27c131aa281f14ef620837d1839575b4"
saved = Path("docs/audit/history/tooling/24312e30/audit_preservation.py.original")
assert not saved.exists()
saved.write_bytes(original_tool)
verifier.write_text(code)
print(f"Prepared exact English readings for {len(updates)} archived checkpoint handoffs.")
