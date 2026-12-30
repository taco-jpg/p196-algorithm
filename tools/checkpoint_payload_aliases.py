"""Resolve exact historical checkpoint payloads kept at one canonical path."""

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat


RUNTIME_ROOT = "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation"


class PayloadAliases:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.directory = self.root / RUNTIME_ROOT
        self.rows = {}
        manifest = self.directory / "runtime-restoration.json"
        if not manifest.exists():
            return
        document = json.loads(manifest.read_text(encoding="utf-8"))
        if document["schema"] != 1 or document["root"] != RUNTIME_ROOT:
            raise ValueError("Invalid historical payload restoration manifest")
        if not re.fullmatch(r"[0-9a-f]{40}", document["source_commit"]):
            raise ValueError("Invalid historical payload source commit")
        for row in document["files"]:
            for key in ("path", "canonical_path"):
                name = row[key]
                relative = PurePosixPath(name)
                if (not relative.parts or relative.is_absolute() or ".." in relative.parts
                        or "\\" in name or relative.as_posix() != name):
                    raise ValueError("Unsafe historical payload path: " + name)
            if (row["path"] in self.rows or row["git_mode"] != "100644"
                    or type(row["bytes"]) is not int or row["bytes"] < 0
                    or not re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
                    or not re.fullmatch(r"[0-9a-f]{64}", row["sha256"])):
                raise ValueError("Invalid historical payload identity: " + row["path"])
            self.rows[row["path"]] = row
        if (len(self.rows) != document["removed_paths"]
                or sum(row["bytes"] for row in self.rows.values()) != document["removed_worktree_bytes"]
                or any(row["canonical_path"] in self.rows for row in self.rows.values())):
            raise ValueError("Inconsistent historical payload alias set")

    def resolve(self, original, sha256, *, size=None, git_blob=None):
        if sha256 is None or not self.rows:
            return None
        location = Path(original).resolve()
        if not location.is_relative_to(self.directory):
            return None
        row = self.rows.get(location.relative_to(self.directory).as_posix())
        if (row is None or sha256 != row["sha256"]
                or (size is not None and size != row["bytes"])
                or (git_blob is not None and git_blob != row["git_blob"])):
            return None
        retained = self.directory / row["canonical_path"]
        if (not retained.is_file() or retained.resolve() != retained
                or retained.stat().st_mode & stat.S_IXUSR):
            return None
        data = retained.read_bytes()
        if len(data) != row["bytes"] or hashlib.sha256(data).hexdigest() != row["sha256"]:
            return None
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        return retained if blob == row["git_blob"] else None
