"""Archive unreferenced empty compiler transcripts from frozen checkpoints."""
from collections import defaultdict
import csv
import gzip
import hashlib
from io import BytesIO
import json
from pathlib import Path
import subprocess
import tarfile

root = Path("research/checkpoints")
output = Path("docs/history/research")
archived = output / "checkpoint-empty-outputs.tar.gz"
manifest = output / "checkpoint-empty-output-restoration.json"
base = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
empty_blob = hashlib.sha1(b"blob 0\0").hexdigest()
uninteresting = {".log", ".stdout", ".stderr"}
scripts = {".bash", ".c", ".cc", ".cpp", ".js", ".py", ".sh", ".yaml", ".yml"}

with Path("docs/audit/original-tree.tsv").open(newline="") as stream:
    original_paths = {row["original_path"] for row in csv.DictReader(stream, delimiter="\t")}

rows = subprocess.check_output(["git", "ls-files", "-s", "-z"]).split(b"\0")
packages = defaultdict(list)
candidates = defaultdict(list)
for row in filter(None, rows):
    descriptor, name = row.split(b"\t", 1)
    path = Path(name.decode())
    if not path.is_relative_to(root) or len(path.parts) <= len(root.parts) + 1:
        continue
    file_mode, blob, stage = descriptor.decode().split()
    assert stage == "0"
    package = path.parts[len(root.parts)]
    packages[package].append(path)
    if (blob == empty_blob and file_mode == "100644" and path.suffix in uninteresting
            and path.as_posix() not in original_paths
            and len(path.parts) >= len(root.parts) + 3):
        candidates[package].append(path)

unreferenced = []
for package, paths in candidates.items():
    # Operational packages can enumerate output files without literal path references.
    if any(path.suffix.lower() in scripts for path in packages[package]):
        continue
    names = defaultdict(list)
    for path in paths:
        names[path.name.encode()].append(path)
    for path in packages[package]:
        if not names:
            break
        if path.suffix.lower() in {".gz", ".zip", ".pdf", ".bin", ".oleans", ".olean"}:
            continue
        if path.is_file() and not path.is_symlink() and path.stat().st_size:
            text = path.read_bytes()
            if b"\0" in text:
                continue
            for name in list(names):
                if name in text:
                    del names[name]
    unreferenced.extend(path for group in names.values() for path in group)

# Check literal paths outside their own packages, including live code, manifests
# and prose. Generated inventories are rebuilt from the final tracked tree.
patterns = BytesIO()
for path in sorted(unreferenced):
    patterns.write(path.as_posix().encode() + b"\n")
if unreferenced:
    grep = subprocess.run(["git", "grep", "-I", "-h", "-F", "-f", "-", "--", ".",
                           ":(exclude)docs/catalog/**", ":(exclude)docs/audit/reference_audit.json",
                           ":(exclude)docs/audit/checkpoint_inventory.tsv", ":(exclude)docs/RESEARCH_INDEX.md",
                           ":(exclude)docs/ARCHIVE_CONTENTS.md", ":(exclude)docs/FORMALIZATION_BACKLOG.md"],
                          input=patterns.getvalue(), capture_output=True)
    if grep.returncode not in {0, 1}:
        raise RuntimeError(grep.stderr.decode(errors="replace"))
    unreferenced = [p for p in unreferenced if p.as_posix().encode() not in grep.stdout]

kept = sorted(set(unreferenced))
if not kept:
    print("No unreferenced empty transcripts in the checked scope.")
    raise SystemExit(0)
assert not archived.exists() and not manifest.exists()
for path in kept:
    assert path.is_file() and not path.is_symlink() and path.stat().st_size == 0, path
with archived.open("xb") as file:
    with gzip.GzipFile(filename="", mode="wb", fileobj=file, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as tar:
            for path in kept:
                entry = tarfile.TarInfo(path.as_posix())
                entry.mode = 0o644
                tar.addfile(entry)
with tarfile.open(archived, "r:gz") as tar:
    members = tar.getmembers()
    assert [row.name for row in members] == [p.as_posix() for p in kept]
    assert all(row.size == 0 and row.isfile() and row.mode == 0o644 for row in members)

manifest.write_text(json.dumps({
    "source_commit": base,
    "archive": archived.name,
    "archive_sha256": hashlib.sha256(archived.read_bytes()).hexdigest(),
    "original_git_blob": empty_blob,
    "original_git_mode": "100644",
    "paths": [p.as_posix() for p in kept],
    "restoration": "Extract the archive into an empty directory to reproduce the listed Git paths, modes and bytes.",
}, indent=2) + "\n")
for path in kept:
    path.unlink()
print(f"Archived {len(kept)} empty transcripts in {archived.stat().st_size} bytes.")
