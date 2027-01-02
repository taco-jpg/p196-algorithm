#!/usr/bin/env python3
"""Exact immutable payloads with separately qualified original Git contexts.

This module does not fetch history, write the migration manifest, execute
payloads, or grant source/native acceptance. Request rows omit SHA256; operative
rows require a digest measured from the stable current ordinary file.
"""
from collections import defaultdict
from contextlib import contextmanager
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess

_GIT_POLICY = {
    "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
    "GIT_OPTIONAL_LOCKS": "0", "GIT_TERMINAL_PROMPT": "0",
    "GIT_ALLOW_PROTOCOL": "", "GIT_PROTOCOL_FROM_USER": "0",
    "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_CONFIG_SYSTEM": os.devnull,
}


def local_git_environment():
    """Remove inherited Git redirection, tracing, and configuration injection."""
    environment = {key: value for key, value in os.environ.items()
                   if not key.startswith("GIT_")}
    environment.update(_GIT_POLICY)
    return environment


def local_git(root, arguments, *, input=None):
    """Require supported strict local-object flags; never retry without them."""
    return subprocess.run(
        ["git", "--no-replace-objects", "--no-lazy-fetch", "--no-optional-locks",
         *arguments], input=input, cwd=Path(root).resolve(),
        env=local_git_environment(), stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, timeout=120, check=True)


@contextmanager
def original_git_context():
    """Guard the existing sequential original-view auditor and restore its env."""
    before = {key: value for key, value in os.environ.items() if key.startswith("GIT_")}
    for key in before:
        del os.environ[key]
    os.environ.update(_GIT_POLICY)
    try:
        yield
    finally:
        for key in tuple(os.environ):
            if key.startswith("GIT_"):
                del os.environ[key]
        os.environ.update(before)


_MODES = {"100644", "100755"}
_ROW = {"path", "blob", "mode", "bytes", "sha256", "reference_policy",
        "immutable_evidence", "origins"}
_ORIGIN = {"source_commit", "source_path", "source_blob", "source_mode",
           "bytes", "sha256", "reference_policy"}


def _path(value):
    if (type(value) is not str or not value or value.startswith("/")
            or "\\" in value or any(ord(c) < 32 or ord(c) == 127 for c in value)
            or len(value.encode("utf-8")) > 4096):
        raise ValueError("Unsafe qualified historical path")
    pieces = value.split("/")
    if (any(not part or part in {".", "..", ".git"}
            or len(part.encode("utf-8")) > 255 for part in pieces)
            or str(PurePosixPath(value)) != value):
        raise ValueError("Unsafe qualified historical path")
    return value


def _hex(value, length, label):
    if type(value) is not str or re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is None:
        raise ValueError("Exact historical " + label + " required")
    return value


def _size(value):
    if type(value) is not int or value < 0:
        raise ValueError("Exact nonnegative historical byte count required")
    return value


def _tuple(row, source=False, digest=True):
    prefix = "source_" if source else ""
    blob = _hex(row.get(prefix + "blob"), 40, "Git blob")
    mode = row.get(prefix + "mode")
    if type(mode) is not str or mode not in _MODES:
        raise ValueError("Ordinary historical Git file mode required")
    value = (blob, mode, _size(row.get("bytes")))
    if digest:
        value += (_hex(row.get("sha256"), 64, "SHA256"),)
    return value


def _row(row, *, request=False):
    fields = _ROW - {"sha256"} if request else _ROW
    origin_fields = _ORIGIN - {"sha256"} if request else _ORIGIN
    if type(row) is not dict or set(row) != fields:
        raise ValueError("Exact historical payload fields required")
    name = _path(row["path"])
    wanted = _tuple(row, digest=not request)
    if row["reference_policy"] != "historical" or row["immutable_evidence"] is not True:
        raise ValueError("Only explicitly immutable historical payloads may have origins")
    if type(row["origins"]) is not list or not row["origins"]:
        raise ValueError("A historical payload requires nonempty exact origins")
    seen = set()
    for origin in row["origins"]:
        if type(origin) is not dict or set(origin) != origin_fields:
            raise ValueError("Exact qualified historical origin fields required")
        key = (_hex(origin["source_commit"], 40, "source commit"),
               _path(origin["source_path"]))
        if key in seen:
            raise ValueError("Duplicate qualified origin in one payload: " + name)
        seen.add(key)
        if (_tuple(origin, source=True, digest=not request) != wanted
                or origin["reference_policy"] != "historical"):
            raise ValueError("Historical origin is not the same immutable payload: " + name)
    return copy.deepcopy(row)


def _legacy_rows(document):
    """Normalize frozen old singular rows without changing their stored fields."""
    additions = document.get("new_files", [])
    if type(additions) is not list:
        raise ValueError("Physical migration new_files must be a list")
    destinations, sources = set(), set()
    for entry in additions:
        if type(entry) is not dict:
            raise ValueError("Malformed declared new file")
        origin = entry.get("post_baseline_origin")
        if origin is None:
            continue
        if type(origin) is not dict:
            raise ValueError("Malformed singular historical origin")
        frozen = (entry.get("reference_policy") == "historical"
                  and entry.get("immutable_evidence") is True
                  and origin.get("reference_policy") == "historical")
        if not frozen:
            continue
        name = _path(entry.get("path"))
        key = (_hex(origin.get("source_commit"), 40, "source commit"),
               _path(origin.get("source_path")))
        if name in destinations or key in sources:
            raise ValueError("Duplicate frozen singular destination or source")
        destinations.add(name)
        sources.add(key)
        normalized = {
            "path": name, "blob": entry.get("blob"), "mode": entry.get("mode"),
            "bytes": entry.get("bytes"), "sha256": entry.get("sha256"),
            "reference_policy": "historical", "immutable_evidence": True,
            "origins": [{
                "source_commit": key[0], "source_path": key[1],
                "source_blob": origin.get("source_blob"),
                "source_mode": origin.get("source_mode"),
                "bytes": entry.get("bytes"), "sha256": entry.get("sha256"),
                "reference_policy": "historical",
            }],
        }
        yield _row(normalized)


class HistoricalOrigins:
    """Immutable many-origin index; unqualified ambiguous lookup is an error."""

    def __init__(self, document=None):
        document = {} if document is None else document
        if isinstance(document, dict) and "physical_manifest_encoding" in document:
            import manifest_record_codec as E
            document = E.logical_document(document)
        if type(document) is not dict:
            raise ValueError("Historical origin document must be an object")
        entries = document.get("historical_origins", [])
        if type(entries) is not list:
            raise ValueError("historical_origins must be a complete operative list")
        self._rows, self._qualified = {}, {}
        for entry in entries:
            row = _row(entry)
            if row["path"] in self._rows:
                raise ValueError("Duplicate historical canonical destination")
            self._rows[row["path"]] = row
        for legacy in _legacy_rows(document):
            name = legacy["path"]
            if name not in self._rows:
                self._rows[name] = legacy
                continue
            row = self._rows[name]
            if _tuple(row) != _tuple(legacy):
                raise ValueError("New historical metadata conflicts with a frozen singular owner: " + name)
            old = legacy["origins"][0]
            matches = [o for o in row["origins"]
                       if (o["source_commit"], o["source_path"])
                       == (old["source_commit"], old["source_path"])]
            if matches and matches != [old]:
                raise ValueError("Frozen singular origin was relabeled: " + name)
            if not matches:
                row["origins"].append(old)
        for name, row in self._rows.items():
            row["origins"].sort(key=lambda o: (o["source_commit"], o["source_path"]))
            for origin in row["origins"]:
                key = (origin["source_commit"], origin["source_path"])
                if key in self._qualified:
                    raise ValueError("A qualified historical source has multiple canonical destinations")
                self._qualified[key] = name
        # Old relocation chains and baseline owners keep their original meaning.
        for entry in document.get("new_files", []):
            if entry.get("path") in self._rows:
                row = self._rows[entry["path"]]
                if (entry.get("blob"), entry.get("mode")) != (row["blob"], row["mode"]):
                    raise ValueError("Historical metadata conflicts with a declared current file")
        moves = document.get("moves", [])
        if type(moves) is not list or any(type(entry) is not dict for entry in moves):
            raise ValueError("Physical migration moves must be an object list")
        for entry in moves:
            if entry.get("new_path") in self._rows:
                row = self._rows[entry["new_path"]]
                if (entry.get("new_blob"), entry.get("new_mode")) != (row["blob"], row["mode"]):
                    raise ValueError("Historical metadata conflicts with a current migration destination")

    def rows(self):
        return [copy.deepcopy(self._rows[name]) for name in sorted(self._rows)]

    def sets(self):
        return {name: tuple(copy.deepcopy(self._rows[name]["origins"]))
                for name in sorted(self._rows)}

    def resolve(self, source_path, *, source_commit):
        """Return one declared destination or None; never infer a path chain."""
        key = (_hex(source_commit, 40, "source commit"), _path(source_path))
        return self._qualified.get(key)

    def origin(self, current_path, *, source_commit=None, source_path=None):
        name = _path(current_path)
        if source_commit is not None:
            _hex(source_commit, 40, "source commit")
        if source_path is not None:
            _path(source_path)
        entries = self._rows.get(name, {}).get("origins", [])
        if len(entries) > 1 and (source_commit is None or source_path is None):
            raise ValueError("Historical origin is ambiguous; qualify both source commit and path")
        selected = [o for o in entries
                    if (source_commit is None or o["source_commit"] == source_commit)
                    and (source_path is None or o["source_path"] == source_path)]
        if len(selected) > 1:
            raise ValueError("Historical origin is ambiguous; qualify both source commit and path")
        return copy.deepcopy(selected[0]) if selected else None

    def bind_current(self, root, current=None):
        """Bind complete operative tuples to a measured current inventory."""
        if current is not None and type(current) is not dict:
            raise ValueError("Current historical inventory must be an object")
        for name, row in self._rows.items():
            actual = _measure(root, name) if current is None else current.get(name)
            _match_current(actual, row, name)
        return self.sets()


def _stamp(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def _measure(root, name):
    root = Path(root).resolve()
    name = _path(name)
    path = root
    for part in PurePosixPath(name).parts:
        path /= part
        if path.is_symlink():
            raise ValueError("Historical input has a symbolic link component: " + name)
    if not path.resolve().is_relative_to(root):
        raise ValueError("Historical input escapes the repository: " + name)
    before = path.stat()
    if not stat.S_ISREG(before.st_mode):
        raise ValueError("Historical input is not an ordinary file: " + name)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    with os.fdopen(os.open(path, flags), "rb") as handle:
        opened = os.fstat(handle.fileno())
        if _stamp(opened) != _stamp(before):
            raise ValueError("Historical input changed before measurement: " + name)
        digest = hashlib.sha256()
        blob = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
        size = 0
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
            blob.update(block)
            size += len(block)
        if _stamp(os.fstat(handle.fileno())) != _stamp(before):
            raise ValueError("Historical input changed during measurement: " + name)
    if _stamp(path.stat()) != _stamp(before) or path.is_symlink():
        raise ValueError("Historical input changed after measurement: " + name)
    return {"git_blob_sha1": blob.hexdigest(), "sha256": digest.hexdigest(),
            "bytes": size, "mode": "100755" if before.st_mode & stat.S_IXUSR else "100644"}


def _match_current(actual, row, name):
    if (type(actual) is not dict
            or actual.get("git_blob_sha1") != row["blob"]
            or actual.get("mode") != row["mode"]
            or type(actual.get("bytes")) is not int
            or actual["bytes"] != row["bytes"]
            or actual.get("sha256") != row["sha256"]):
        raise ValueError("Historical canonical payload differs from its measured tuple: " + name)


def verify_source_tuples(root, rows):
    """Verify selected original tuples in local Git; never acquire history."""
    selected = defaultdict(dict)
    for raw in rows:
        row = _row(raw)
        for origin in row["origins"]:
            name = origin["source_path"]
            wanted = (origin["source_mode"], "blob", origin["source_blob"],
                      origin["bytes"])
            previous = selected[origin["source_commit"]].get(name)
            if previous is not None and previous != wanted:
                raise ValueError("Conflicting qualified original tuple")
            selected[origin["source_commit"]][name] = wanted
    if not selected:
        return
    commits = sorted(selected)
    inspected = local_git(
        root, ["cat-file", "--batch-check=%(objectname) %(objecttype)"],
        input=("".join(commit + "\n" for commit in commits)).encode("ascii"))
    if inspected.stdout != "".join(commit + " commit\n" for commit in commits).encode("ascii"):
        raise ValueError("Every historical source must name an available exact commit")
    for commit in commits:
        names = sorted(selected[commit])
        chunks, chunk, amount = [], [], 0
        for name in names:
            width = len(name.encode("utf-8")) + 1
            if chunk and (len(chunk) == 128 or amount + width > 65536):
                chunks.append(chunk)
                chunk, amount = [], 0
            chunk.append(name)
            amount += width
        if chunk:
            chunks.append(chunk)
        for chunk in chunks:
            inspected = local_git(
                root, ["--literal-pathspecs", "ls-tree", "-r", "-l", "-z",
                       "--full-tree", commit, "--"] + chunk)
            found = {}
            for record in inspected.stdout.split(b"\0"):
                if not record:
                    continue
                try:
                    header, encoded_name = record.split(b"\t", 1)
                    mode, kind, blob, size = header.decode("ascii").split()
                    name = _path(encoded_name.decode("utf-8"))
                except (ValueError, UnicodeError) as error:
                    raise ValueError("Malformed historical Git tree record") from error
                if (mode not in _MODES or kind != "blob"
                        or re.fullmatch("[0-9a-f]{40}", blob) is None
                        or re.fullmatch("[0-9]+", size) is None
                        or name in found):
                    raise ValueError("Nonordinary or duplicate historical Git tree record")
                found[name] = (mode, kind, blob, int(size))
            if found != {name: selected[commit][name] for name in chunk}:
                raise ValueError("Qualified historical source tuple mismatch: " + commit)


def derive_historical_origins(root, requests, *, current=None, migration=None):
    """Measure request rows and return complete, verified operative rows.

    The requests argument is a row list or the
    p196.historical-origin-requests.v1 envelope with
    historical_origin_requests. Request rows deliberately have no SHA256.
    The optional current argument supplies the established inventory shape
    {path: {git_blob_sha1, mode, bytes, sha256}} as an additional constraint;
    it never substitutes for this function's stable ordinary-file measurement.
    The migration argument supplies existing operative rows and frozen singular
    origins. Its stored fields are never changed. No file or Git reference is
    written.
    """
    if type(requests) is dict:
        if requests.get("schema") != "p196.historical-origin-requests.v1":
            raise ValueError("Unsupported historical-origin request schema")
        requests = requests.get("historical_origin_requests")
    if type(requests) is not list:
        raise ValueError("Historical-origin requests must be a complete row list")
    if current is not None and type(current) is not dict:
        raise ValueError("Current historical inventory must be an object")
    prior = HistoricalOrigins(migration)
    merged = {row["path"]: row for row in prior.rows()}
    measured, requested = {}, set()
    for raw in requests:
        row = _row(raw, request=True)
        name = row["path"]
        if name in requested:
            raise ValueError("Duplicate canonical historical request")
        requested.add(name)
        actual = _measure(root, name)
        if (actual["git_blob_sha1"], actual["mode"], actual["bytes"]) != _tuple(row, digest=False):
            raise ValueError("Historical request does not match the actual canonical file: " + name)
        if current is not None:
            expected = {**row, "sha256": actual["sha256"]}
            _match_current(current.get(name), expected, name)
        row["sha256"] = actual["sha256"]
        for origin in row["origins"]:
            origin["sha256"] = actual["sha256"]
        row = _row(row)
        measured[name] = actual
        if name not in merged:
            merged[name] = row
            continue
        old = merged[name]
        if _tuple(old) != _tuple(row):
            raise ValueError("Historical request conflicts with a retained immutable payload: " + name)
        identities = {(origin["source_commit"], origin["source_path"]): origin
                      for origin in old["origins"]}
        for origin in row["origins"]:
            key = (origin["source_commit"], origin["source_path"])
            if key in identities and identities[key] != origin:
                raise ValueError("Historical request changes a retained original identity")
            if key not in identities:
                old["origins"].append(origin)
                identities[key] = origin
    document = dict({} if migration is None else migration)
    document["historical_origins"] = [merged[name] for name in sorted(merged)]
    index = HistoricalOrigins(document)
    rows = index.rows()
    for row in rows:
        name = row["path"]
        if name not in measured:
            measured[name] = _measure(root, name)
        _match_current(measured[name], row, name)
        if current is not None:
            _match_current(current.get(name), row, name)
    verify_source_tuples(root, rows)
    for name, before in measured.items():
        if _measure(root, name) != before:
            raise ValueError("Historical canonical file changed during origin derivation: " + name)
    return rows


def historical_origin_sets(document):
    """All exact frozen origins, including normalized old singular owners."""
    return HistoricalOrigins(document).sets()


def frozen_historical_origin_sets(root, document, current=None):
    """Bind the complete many-origin index to current measured identities."""
    return HistoricalOrigins(document).bind_current(root, current=current)


class HistoricalGit:
    """Read only locally available commits selected by an exact origin index."""

    def __init__(self, root, index):
        if not isinstance(index, HistoricalOrigins):
            raise ValueError("An authenticated historical origin index is required")
        self.root = Path(root).resolve()
        self.commits = {origin["source_commit"] for entries in index.sets().values()
                        for origin in entries}
        self._checked = set()
        self._entries = {}

    def entry(self, commit, name):
        _hex(commit, 40, "source commit")
        if commit not in self.commits:
            raise ValueError("Reference commit is outside the selected historical origins")
        if name != ".":
            _path(name)
        if commit not in self._checked:
            kind = local_git(self.root, ["cat-file", "-t", commit]).stdout
            if kind != b"commit\n":
                raise ValueError("Historical reference source is not an exact commit")
            self._checked.add(commit)
        key = (commit, name)
        if key in self._entries:
            value = self._entries[key]
            return None if value is None else dict(value)
        if name == ".":
            tree = local_git(
                self.root, ["rev-parse", "--verify", commit + "^{tree}"]).stdout.decode("ascii").strip()
            _hex(tree, 40, "root tree")
            value = {"path": ".", "mode": "040000", "kind": "tree",
                     "blob": tree, "bytes": None}
        else:
            raw = local_git(
                self.root, ["--literal-pathspecs", "ls-tree", "-l", "-z",
                            "--full-tree", commit, "--", name]).stdout
            if not raw:
                value = None
            else:
                records = raw.split(b"\0")
                if len(records) != 2 or records[-1] != b"":
                    raise ValueError("Ambiguous historical reference tree lookup")
                header, encoded_name = records[0].split(b"\t", 1)
                mode, kind, blob, size = header.decode("ascii").split()
                if encoded_name.decode("utf-8") != name:
                    raise ValueError("Historical reference lookup returned a different path")
                _hex(blob, 40, "reference object")
                if kind == "tree" and mode == "040000" and size == "-":
                    value = {"path": name, "mode": mode, "kind": kind,
                             "blob": blob, "bytes": None}
                elif (kind == "blob" and mode in _MODES
                      and re.fullmatch("[0-9]+", size) is not None):
                    value = {"path": name, "mode": mode, "kind": kind,
                             "blob": blob, "bytes": int(size)}
                else:
                    raise ValueError("Historical reference target is not an ordinary file or tree")
        if len(self._entries) >= 2048:
            self._entries.clear()
        self._entries[key] = value
        return None if value is None else dict(value)

    def read_blob(self, entry):
        if (type(entry) is not dict or entry.get("kind") != "blob"
                or entry.get("mode") not in _MODES):
            raise ValueError("An ordinary historical target blob is required")
        blob = _hex(entry.get("blob"), 40, "reference blob")
        size = _size(entry.get("bytes"))
        raw = local_git(self.root, ["cat-file", "blob", blob]).stdout
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if len(raw) != size or actual != blob:
            raise ValueError("Historical reference body differs from its exact Git tuple")
        return raw


def measure_current(root, name):
    """Stable ordinary-file identity in the shared current-inventory shape."""
    return _measure(root, name)
