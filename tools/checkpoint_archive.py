"""Resolve exact archived checkpoint payloads from their recorded Git tree."""
from dataclasses import dataclass
import hashlib
import json
from pathlib import PurePosixPath
import re
import subprocess

MANIFEST = "docs/history/research/symbolic-carry-continuations/source_manifest.json"
SCHEMA = "p196-git-checkpoint-restoration-v1"
GIT_OBJECT = re.compile(r"[0-9a-f]{40}\Z")


@dataclass(frozen=True)
class ArchivedFile:
    commit: str
    path: str
    blob: str
    size: int


def repository_path(raw):
    path = PurePosixPath(raw)
    if not raw or path.is_absolute() or path.as_posix() != raw or "." in path.parts or ".." in path.parts:
        raise ValueError(f"Unsafe archived path: {raw!r}")
    return raw


def archived_files(root):
    manifest = root / MANIFEST
    if not manifest.is_file():
        return {}
    data = json.loads(manifest.read_bytes())
    if data.get("schema") != SCHEMA:
        raise ValueError(f"Unknown checkpoint restoration schema in {MANIFEST}")
    commit = data["source_commit"]
    directory = repository_path(data["source"]["directory"])
    tree = data["source"]["tree"]
    if not GIT_OBJECT.fullmatch(commit) or not GIT_OBJECT.fullmatch(tree):
        raise ValueError("Expected full Git object identities for checkpoint restoration")

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root)

    if git("rev-parse", commit + ":" + directory).decode("ascii").strip() != tree:
        raise ValueError("The original checkpoint tree differs from the restoration manifest")
    entries = {}
    for item in git("ls-tree", "-rlz", tree).split(b"\0"):
        if not item:
            continue
        identity, path = item.split(b"\t", 1)
        mode, kind, blob, size = identity.decode("ascii").split()
        if kind == "blob":
            entries[path.decode("utf-8")] = (mode, blob, int(size))

    records = {}
    removed = {entry["path"] for entry in data["removed"]}
    if len(removed) != len(data["removed"]):
        raise ValueError("Duplicate removed path in checkpoint restoration manifest")
    for entry in data["removed"]:
        relative = repository_path(entry["path"])
        original = entries.get(relative)
        expected = entry["mode"], entry["blob"], entry["bytes"]
        if original != expected:
            raise ValueError(f"Checkpoint restoration identity differs for {relative}")
        kept_as = entry["kept_as"]
        if kept_as is None:
            if entry["bytes"] != 0:
                raise ValueError(f"Nonempty checkpoint payload has no retained copy: {relative}")
        else:
            kept = repository_path(kept_as)
            if kept in removed or entries.get(kept) != original or not (root / directory / kept).is_file():
                raise ValueError(f"Checkpoint payload does not have its retained copy: {relative}")
        path = f"{directory}/{relative}"
        records[path] = ArchivedFile(commit, path, entry["blob"], entry["bytes"])
    return records


def read_archived_file(root, record):
    raw = subprocess.check_output(["git", "show", record.commit + ":" + record.path], cwd=root)
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if len(raw) != record.size or blob != record.blob:
        raise ValueError(f"Archived checkpoint has different bytes: {record.path}")
    return raw
