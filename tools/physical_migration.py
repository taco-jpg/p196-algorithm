#!/usr/bin/env python3
"""Resolve and verify exact physical repository migrations.

The manifest is a path/byte correspondence, never evidence of Lean acceptance.
Old identities are bound to the named Git tree.  Changed payloads additionally
need an explicit edit record and recoverable old bytes; a replacement digest
alone does not establish what changed.  Optional reversible UTF-8 edit hunks
make that correspondence independently checkable without storing a second copy
of every migrated source.
"""

from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re
import stat
import subprocess

from historical_origins import HistoricalOrigins, verify_source_tuples


DEFAULT_MANIFEST = "docs/history/physical_migration.json"
_BLOB = re.compile(r"[0-9a-f]{40}\Z")
_MODES = {"100644", "100755"}
_ARCHIVE_ENDINGS = (".zip", ".tar", ".tar.gz", ".tgz", ".tar.bz2", ".tbz2",
                    ".tar.xz", ".txz", ".gz", ".bz2", ".xz", ".zst",
                    ".7z", ".bin", ".olean", ".ilean")
_GENERATED_COMPRESSED = {"docs/catalog/archives.csv.gz"}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def repository_path(name):
    """Reject ambiguous, escaping and platform-dependent repository names."""
    if not isinstance(name, str) or not name or "\0" in name or "\\" in name:
        raise ValueError("Unsafe repository path: " + repr(name))
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or not path.parts or str(path) != name:
        raise ValueError("Unsafe repository path: " + repr(name))
    return name


def restore_edits(after, edits):
    """Invert ordered byte-offset hunks and verify their exact forward replay.

    Each hunk has ``offset`` in the original UTF-8 bytes, ``old`` and ``new``
    text.  The offset, not a global string replacement, disambiguates repeated
    references and preexisting occurrences of the destination path.
    """
    if not isinstance(edits, list) or not edits:
        raise ValueError("content_edits must be a nonempty list")
    cursor = 0
    delta = 0
    previous_end = 0
    before_parts = []
    normalized = []
    for index, item in enumerate(edits):
        if not isinstance(item, dict):
            raise ValueError("Invalid content edit at index " + str(index))
        offset, old, new = item.get("offset"), item.get("old"), item.get("new")
        if isinstance(offset, bool) or not isinstance(offset, int) or offset < 0:
            raise ValueError("Invalid original byte offset at edit " + str(index))
        if not isinstance(old, str) or not isinstance(new, str) or old == new:
            raise ValueError("Invalid or ineffective content edit at index " + str(index))
        old_bytes, new_bytes = old.encode("utf-8"), new.encode("utf-8")
        if index and offset < previous_end:
            raise ValueError("Overlapping or unordered content edits")
        after_offset = offset + delta
        if after_offset < cursor or after_offset > len(after):
            raise ValueError("Content edit offset is outside the current payload")
        if after[after_offset:after_offset + len(new_bytes)] != new_bytes:
            raise ValueError("Current bytes do not match declared replacement at edit " + str(index))
        before_parts.extend((after[cursor:after_offset], old_bytes))
        cursor = after_offset + len(new_bytes)
        delta += len(new_bytes) - len(old_bytes)
        previous_end = offset + len(old_bytes)
        normalized.append((offset, old_bytes, new_bytes))
    before_parts.append(after[cursor:])
    before = b"".join(before_parts)
    cursor = 0
    replay = []
    for offset, old, new in normalized:
        if before[offset:offset + len(old)] != old:
            raise ValueError("Recovered bytes do not match declared original fragment")
        replay.extend((before[cursor:offset], new))
        cursor = offset + len(old)
    replay.append(before[cursor:])
    if b"".join(replay) != after:
        raise ValueError("Content edit forward replay does not recover current bytes")
    return before


class PhysicalMigration:
    """One exact migration from ``base_commit`` to the current physical tree."""

    def __init__(self, root, document=None):
        self.root = Path(root).resolve()
        if isinstance(document, dict) and "physical_manifest_encoding" in document:
            import manifest_record_codec as E
            document = E.logical_document(document)
        self.document = document
        self.present = document is not None
        self.moves = {}
        self.edits = {}
        self.new_files = {}
        self._old_for_new = {}
        self._path_aliases = {}
        self._alias_owners = {}
        self._baseline = None
        self._historical_origins = None
        if document is None:
            return
        if not isinstance(document, dict) or document.get("schema_version") != 1:
            raise ValueError("Unsupported physical migration manifest schema")
        if not _BLOB.fullmatch(str(document.get("base_commit", ""))):
            raise ValueError("Physical migration requires an exact base_commit")
        for field in ("moves", "edits"):
            if not isinstance(document.get(field), list):
                raise ValueError("Physical migration requires a " + field + " list")
        for row in document["moves"]:
            if not isinstance(row, dict):
                raise ValueError("Invalid migration move record")
            old = repository_path(row.get("old_path"))
            new = repository_path(row.get("new_path"))
            if old in self.moves:
                raise ValueError("Duplicate migration source: " + old)
            if new in self._old_for_new:
                raise ValueError("Multiple migration sources share a destination: " + new)
            self._check_record(row, old)
            if row.get("old_mode") not in _MODES or row.get("new_mode") not in _MODES:
                raise ValueError("Unsupported migration file mode: " + old)
            self.moves[old] = row
            self._old_for_new[new] = old
        for row in document["edits"]:
            if not isinstance(row, dict):
                raise ValueError("Invalid migration edit record")
            name = repository_path(row.get("path"))
            current = self.resolve(name)
            if current in self.edits:
                raise ValueError("Duplicate migration edit destination: " + current)
            self._check_record(row, name)
            move = self.moves.get(self._old_for_new.get(current, ""))
            if move and any(move[key] != row[key] for key in ("old_blob", "new_blob")):
                raise ValueError("Move/edit identity disagreement: " + current)
            if row["old_blob"] == row["new_blob"]:
                raise ValueError("Stale migration edit record: " + current)
            self.edits[current] = row
        additions = document.get("new_files", [])
        if not isinstance(additions, list):
            raise ValueError("Physical migration new_files must be a list")
        for row in additions:
            if not isinstance(row, dict):
                raise ValueError("Invalid declared new file")
            name = repository_path(row.get("path"))
            if name in self.new_files:
                raise ValueError("Duplicate declared new file: " + name)
            if not _BLOB.fullmatch(str(row.get("blob", ""))):
                raise ValueError("Missing exact new-file blob: " + name)
            if row.get("mode") not in _MODES:
                raise ValueError("Unsupported new-file mode: " + name)
            if not isinstance(row.get("reason"), str) or not row["reason"].strip():
                raise ValueError("Missing new-file reason: " + name)
            self.new_files[name] = row
        self._load_relocation_aliases()
        if "historical_origins" in document:
            self._historical_origins = HistoricalOrigins(document)

    def _load_relocation_aliases(self):
        """Bind exact prior locations without creating new baseline owners."""
        current_paths = set(self._old_for_new) | set(self.new_files)
        records = [(row, row["new_path"], old, row["new_mode"])
                   for old, row in self.moves.items()]
        records += [(row, current, None, row["mode"])
                    for current, row in self.new_files.items()]
        fields = {"old_path", "new_path", "source_commit", "target_commit",
                  "mode", "bytes", "git_blob"}
        for row, destination, owner, mode in records:
            if "path_relocations" not in row:
                continue
            history = row["path_relocations"]
            if not isinstance(history, list) or not history:
                raise ValueError("Relocation history must be a nonempty list: " + destination)
            previous, visited = None, set()
            for step in history:
                if not isinstance(step, dict) or set(step) != fields:
                    raise ValueError("Exact relocation history fields required: " + destination)
                old, new = repository_path(step["old_path"]), repository_path(step["new_path"])
                if old == new or old in visited or new in visited:
                    raise ValueError("Cyclic or repeated relocation history: " + destination)
                if previous is not None and old != previous:
                    raise ValueError("Disconnected relocation history: " + destination)
                if (not all(isinstance(step[field], str) and _BLOB.fullmatch(step[field]) for field in
                            ("source_commit", "target_commit", "git_blob"))
                        or step["source_commit"] == step["target_commit"]
                        or step["mode"] != mode or mode not in _MODES
                        or type(step["bytes"]) is not int or step["bytes"] < 0):
                    raise ValueError("Invalid exact relocation history identity: " + destination)
                if old in current_paths:
                    raise ValueError("Historical alias collides with a current file: " + old)
                if old in self.moves and old != owner:
                    raise ValueError("Historical alias collides with a baseline owner: " + old)
                if old in self._path_aliases and (
                        self._path_aliases[old] != destination or self._alias_owners[old] != owner):
                    raise ValueError("Ambiguous historical path alias: " + old)
                self._path_aliases[old] = destination
                self._alias_owners[old] = owner
                visited.add(old)
                previous = new
            if previous != destination:
                raise ValueError("Relocation history does not reach its current file: " + destination)

    def _historical_origin_index(self):
        if self._historical_origins is None:
            self._historical_origins = HistoricalOrigins(self.document)
        return self._historical_origins

    def historical_origin_sets(self):
        """All exact immutable contexts; old baseline ownership stays separate."""
        return self._historical_origin_index().sets()

    def resolve_historical(self, source_path, *, source_commit):
        """Resolve only a declared commit/path pair, never an inferred chain."""
        return self._historical_origin_index().resolve(
            source_path, source_commit=source_commit)

    def historical_origin(self, current_path, *, source_commit=None, source_path=None):
        """Refuse ambiguity instead of choosing one historical owner."""
        return self._historical_origin_index().origin(
            current_path, source_commit=source_commit, source_path=source_path)

    def path_aliases(self):
        """Return a copy of exact historical locations and their current paths."""
        return dict(self._path_aliases)

    @staticmethod
    def _check_record(row, name):
        for key in ("old_blob", "new_blob"):
            if not _BLOB.fullmatch(str(row.get(key, ""))):
                raise ValueError("Missing exact " + key + " for " + name)
        if not isinstance(row.get("reason"), str) or not row["reason"].strip():
            raise ValueError("Missing migration reason: " + name)

    def resolve(self, name):
        name = repository_path(name)
        return self.moves.get(name, {}).get("new_path", self._path_aliases.get(name, name))

    def original_path(self, current):
        """Return the exact pre-migration owner of a current destination."""
        current = repository_path(current)
        return self._old_for_new.get(current, current)

    def baseline_entries(self):
        """Expose immutable Git-tree identities without returning mutable state."""
        return {name: {"git_blob_sha1": blob, "git_mode": mode, "kind": kind}
                for name, (blob, mode, kind) in self._tree().items()}

    def _path(self, name):
        name = repository_path(name)
        path = self.root / name
        if not path.resolve().is_relative_to(self.root):
            raise ValueError("Migration path escapes the repository: " + name)
        current = path
        while current != self.root:
            if current.is_symlink():
                raise ValueError("Migration path is or traverses a symbolic link: " + name)
            current = current.parent
        if not path.is_file():
            raise ValueError("Migration destination is missing or is not a regular file: " + name)
        return path

    def _tree(self):
        if self._baseline is not None:
            return self._baseline
        if not self.present:
            self._baseline = {}
            return self._baseline
        command = ["git", "ls-tree", "-r", "-z", self.document["base_commit"]]
        result = subprocess.run(command, cwd=self.root, capture_output=True)
        if result.returncode:
            raise ValueError("Migration baseline Git tree is unavailable: " + self.document["base_commit"])
        rows = {}
        for entry in result.stdout.split(b"\0"):
            if not entry:
                continue
            header, name = entry.split(b"\t", 1)
            mode, kind, blob = header.decode("ascii").split(" ")
            rows[name.decode("utf-8")] = (blob, mode, kind)
        self._baseline = rows
        return rows

    def _bind_before(self, old, row):
        entry = self._tree().get(old)
        if entry is None or entry[2] != "blob" or entry[0] != row["old_blob"]:
            raise ValueError("Migration source does not match the baseline Git tree: " + old)
        if "old_mode" in row and entry[1] != row["old_mode"]:
            raise ValueError("Migration old mode does not match the baseline Git tree: " + old)
        return entry[1]

    def _original_blob(self, old, row):
        self._bind_before(old, row)
        result = subprocess.run(["git", "cat-file", "blob", row["old_blob"]],
                                cwd=self.root, capture_output=True)
        if result.returncode:
            raise ValueError("Migration original Git blob is unavailable: " + old)
        if git_blob(result.stdout) != row["old_blob"]:
            raise ValueError("Migration recovered blob has the wrong identity: " + old)
        return result.stdout

    def read_before(self, name):
        """Read the exact pre-migration payload named by an old/current path.

        For legacy preservation guards, pass their pre-migration current path
        after applying any older prefix mapping.  A path without a move/edit
        entry still has to exist physically; the map cannot supply missing data.
        """
        name = repository_path(name)
        if (self.present and name in self._path_aliases and name in self._tree()
                and name != self._alias_owners[name]):
            raise ValueError("Historical alias collides with a baseline owner: " + name)
        current = self.resolve(name)
        old = self._old_for_new.get(current, name)
        move = self.moves.get(old)
        edit = self.edits.get(current)
        row = move or edit
        path = self._path(current)
        after = path.read_bytes()
        if row is None:
            if self.present:
                baseline = self._tree().get(old)
                if baseline is None:
                    raise ValueError("No pre-migration payload exists in the baseline Git tree: " + old)
                if baseline[2] != "blob" or git_blob(after) != baseline[0]:
                    raise ValueError("Undeclared edit of a baseline file: " + old)
                mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
                if mode != baseline[1]:
                    raise ValueError("Unpreserved baseline file mode: " + current)
            return after
        old_mode = self._bind_before(old, row)
        mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
        expected_mode = move["new_mode"] if move else old_mode
        if mode != expected_mode:
            raise ValueError("Migration destination has an unrecorded file mode: " + current)
        if git_blob(after) != row["new_blob"]:
            raise ValueError("Migration destination bytes differ from the reviewed new blob: " + current)
        if move and move["new_mode"] != move["old_mode"]:
            raise ValueError("Physical migration may not change executable modes: " + current)
        if row["old_blob"] == row["new_blob"]:
            return after
        if edit is None:
            raise ValueError("Content-changed move has no reviewed edit record: " + current)
        immutable = (row.get("immutable", False) or edit.get("immutable", False)
                     or row.get("reference_policy") == "historical"
                     or edit.get("reference_policy") == "historical"
                     or (old.lower().endswith(_ARCHIVE_ENDINGS)
                         and old not in _GENERATED_COMPRESSED))
        if immutable:
            raise ValueError("Immutable archive or saved binary payload was edited: " + old)
        if "content_edits" in edit:
            before = restore_edits(after, edit["content_edits"])
        else:
            before = self._original_blob(old, row)
        if git_blob(before) != row["old_blob"]:
            raise ValueError("Declared content edits do not recover the original blob: " + old)
        return before

    def validate(self):
        """Return all correspondence failures without certifying proof meaning."""
        errors = []
        if not self.present:
            return errors
        try:
            baseline = self._tree()
        except ValueError as error:
            return [str(error)]
        destinations = set(self._old_for_new)
        for alias, destination in self._path_aliases.items():
            if alias in baseline and alias != self._alias_owners[alias]:
                errors.append("Historical alias collides with a baseline owner: " + alias)
            path = self.root / alias
            if path.exists() or path.is_symlink():
                errors.append("Relocated source remains at its historical path: " + alias)
        for old, row in self.moves.items():
            if old != row["new_path"] and old not in destinations:
                path = self.root / old
                if path.exists() or path.is_symlink():
                    errors.append("Migrated source remains at its old path: " + old)
        owners = {}
        for old, (blob, mode, kind) in baseline.items():
            current = self.resolve(old)
            if current in owners:
                errors.append("Multiple baseline files map to one destination: " + current)
            owners[current] = old
            try:
                if kind != "blob" or mode not in _MODES:
                    raise ValueError("Unsupported baseline entry type or mode: " + old)
                before = self.read_before(old)
                if git_blob(before) != blob:
                    raise ValueError("Undeclared edit of a baseline file: " + old)
                path = self._path(current)
                current_mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
                if current_mode != mode:
                    raise ValueError("Unpreserved baseline file mode: " + current)
            except (ValueError, OSError, UnicodeError) as error:
                errors.append(str(error))
        # Entries not belonging to the base are errors, not a way to disguise
        # an addition, deletion or unrelated historical blob as a migration.
        for old in self.moves.keys() - baseline.keys():
            errors.append("Migration source is absent from the baseline Git tree: " + old)
        for current in self.edits.keys() - destinations:
            if current not in baseline:
                errors.append("Edited source is absent from the baseline Git tree: " + current)
        for current, row in self.new_files.items():
            if current in baseline or current in owners or current in self.edits:
                errors.append("Declared new file collides with a baseline or migrated source: " + current)
            try:
                path = self._path(current)
                if git_blob(path.read_bytes()) != row["blob"]:
                    raise ValueError("Declared new-file bytes differ from its exact blob: " + current)
                mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
                if mode != row["mode"]:
                    raise ValueError("Declared new-file mode differs: " + current)
            except (ValueError, OSError) as error:
                errors.append(str(error))
        if "historical_origins" in self.document:
            try:
                index = self._historical_origin_index()
                index.bind_current(self.root)
                verify_source_tuples(self.root, index.rows())
            except (ValueError, OSError, UnicodeError, subprocess.SubprocessError) as error:
                errors.append(str(error))
        return errors


def migration_document(raw):
    """Decode the explicit transport before the unchanged logical validator."""
    document = json.loads(raw.decode("utf-8"))
    if isinstance(document, dict) and "physical_manifest_encoding" in document:
        import manifest_record_codec as E
        return E.read_document(raw)
    return document


def load_migration(root, manifest_path=None, *, required=False):
    """Load the shared manifest; legacy trees may legitimately have none."""
    root = Path(root)
    path = root / (manifest_path or DEFAULT_MANIFEST)
    if not path.exists():
        if required:
            raise ValueError("Physical migration manifest is missing: " + str(path))
        return PhysicalMigration(root)
    if path.is_symlink():
        raise ValueError("Physical migration manifest must not be a symbolic link")
    return PhysicalMigration(root, migration_document(path.read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.add_argument("--manifest", default=DEFAULT_MANIFEST)
    args = parser.parse_args()
    try:
        migration = load_migration(Path(__file__).resolve().parents[1], args.manifest, required=True)
        errors = migration.validate()
    except (ValueError, OSError) as error:
        errors = [str(error)]
    if errors:
        print("\n".join(errors))
        return 1
    print("PASS: " + str(len(migration.moves)) + " exact file mappings and "
          + str(len(migration.edits)) + " reviewed content edits; no proof verification implied")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
