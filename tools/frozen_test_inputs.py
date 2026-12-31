"""Pinned historical data for maintenance tests, outside the current source tree.

Only reviewed file/tree selections enter a private temporary data directory.
No Git, compiler, checker, archived script, network request, or workflow runs.
Historical provider sources remain data and never become live imports.
"""
import atexit
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tempfile
import threading
import time

PLAN_FILE = Path(__file__).with_name("frozen_test_inputs.json")
PLAN_SHA256 = "528dc3d2484e015a7a43394b0e28d722d15ca69f1e73bdf4e370eaed7b38dc43"
MAX_PLAN = 1024 * 1024
MAX_FILE = 64 * 1024 * 1024
MAX_TOTAL = 512 * 1024 * 1024
MAX_FILES = 4096
MAX_NODES = 8192
MAX_DEPTH = 64
MAX_SECONDS = 600
_CACHE = {}
_LOCK = threading.RLock()

# Each reviewed archived-file rename preserves both complete tree identities.
# The live retained tree and historical view have separate complete pins.
TREE_RELOCATIONS = {
    "research/checkpoints/earlier100-u18-f5-607": {
        "current": "research/orbit196/nongrowth-windows/history-100-upper-eighteen-five-edge/source-history/frozen-original",
        "git_tree": "b2c538ef3a6a65ec5be508ba296faeece456a9d5",
        "current_git_tree": "e6af1b4084346b9d7a426c320017b16278f22e24",
        "files": 202,
        "renames": [{
            "old": "cache-export/Agent124CodeRange.lean.txt",
            "new": "cache-export/CodeRange.lean.txt",
            "mode": "100644",
            "identity": {
                "bytes": 2586,
                "git_blob": "60a53d0d3bc20583debfe725a9b0c925a0cd8aae",
                "sha256": "e46fa1b54be4c53448a9b07cf4305456263f1f8b6ef237f181a7192809ba04ea",
            },
        }],
    },
    "research/checkpoints/manager599-earlier000-second-native": {
        "current": "research/orbit196/nongrowth-windows/earlier-history-profiles/source-history/frozen-original/earlier000-second-native",
        "git_tree": "be66a3af0c77727e46769233f6c0eb7fdd08c590",
        "current_git_tree": "7c81039306395e5ddb7e94458fe8f6eb02725b11",
        "files": 29,
        "renames": [
            {
                "old": "ROOT516_READ_ONLY_RECOVERY.json",
                "new": "retained-read-only-recovery.json",
                "mode": "100644",
                "identity": {
                    "bytes": 2887,
                    "sha256": "e791e0b350842daff564263d0680c9dc3fda4aefee4590d591d5fdb7e6e1586e",
                    "git_blob": "5cf76f173bac0a170c0370fc7c84df07bbf2a386"
                }
            }
        ]
    },
}


def require(value, message):
    if not value:
        raise ValueError("Frozen test data: " + message)


def relative(value):
    require(isinstance(value, str) and value and "\\" not in value and ":" not in value
            and not any(ord(c) < 32 or ord(c) == 127 for c in value), "unsafe relative path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and path.as_posix() == value
            and all(p not in ("", ".", "..") and p.casefold() != ".git" for p in value.split("/")),
            "unsafe relative path")
    return value


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def stable(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def checked_path(root, name, *, missing=False):
    path = root
    for component in relative(name).split("/"):
        path = path / component
        try:
            info = path.lstat()
        except FileNotFoundError:
            if missing:
                return None
            raise ValueError("Frozen test data: missing selected path " + name) from None
        require(not stat.S_ISLNK(info.st_mode), "symbolic path " + name)
        if path != root / name:
            require(stat.S_ISDIR(info.st_mode), "non-directory path component " + name)
    return path


def read_file(path, limit=MAX_FILE):
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1,
            "selected input is not a single-link regular file")
    require(0 <= before.st_size <= limit, "selected file exceeds its byte limit")
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    try:
        require(stable(os.fstat(fd)) == stable(before), "selected file replaced before read")
        with os.fdopen(fd, "rb", closefd=False) as handle:
            raw = handle.read(limit + 1)
        require(len(raw) == before.st_size and stable(os.fstat(fd)) == stable(before)
                and stable(path.lstat()) == stable(before), "selected file changed during read")
    finally:
        os.close(fd)
    return raw, "100755" if before.st_mode & stat.S_IXUSR else "100644"


def checked_identity(raw, expected):
    require(isinstance(expected, dict) and set(expected) >= {"bytes", "git_blob"},
            "incomplete selected identity")
    actual = pin(raw)
    require(type(expected["bytes"]) is int and expected["bytes"] == actual["bytes"]
            and re.fullmatch(r"[0-9a-f]{40}", expected["git_blob"] or "") is not None
            and expected["git_blob"] == actual["git_blob"], "selected identity differs")
    if "sha256" in expected:
        require(expected["sha256"] == actual["sha256"], "selected SHA256 differs")
    return actual


def tree_digest(entries):
    ordered = sorted(entries, key=lambda row: (row[1] + ("/" if row[0] == "40000" else "")).encode("utf-8"))
    raw = b"".join(mode.encode("ascii") + b" " + name.encode("utf-8") + b"\0" + bytes.fromhex(sha)
                   for mode, name, sha in ordered)
    return hashlib.sha1(b"tree " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


class Budget:
    def __init__(self, limits=None):
        limits = limits or {}
        self.file_limit = limits.get("file_bytes", MAX_FILE)
        self.total_limit = limits.get("total_bytes", MAX_TOTAL)
        self.file_count_limit = limits.get("files", MAX_FILES)
        self.node_limit = limits.get("nodes", MAX_NODES)
        seconds = limits.get("seconds", MAX_SECONDS)
        for value, upper in ((self.file_limit, MAX_FILE), (self.total_limit, MAX_TOTAL),
                             (self.file_count_limit, MAX_FILES), (self.node_limit, MAX_NODES),
                             (seconds, MAX_SECONDS)):
            require(type(value) is int and 0 < value <= upper, "invalid bounded limit")
        self.deadline = time.monotonic() + seconds
        self.files = self.bytes = self.nodes = 0

    def check(self):
        require(time.monotonic() < self.deadline, "materialization deadline exceeded")

    def node(self):
        self.check()
        self.nodes += 1
        require(self.nodes <= self.node_limit, "selected node count exceeds limit")

    def file(self, count):
        self.check()
        self.files += 1
        self.bytes += count
        require(0 <= count <= self.file_limit and self.files <= self.file_count_limit
                and self.bytes <= self.total_limit, "selected data exceeds file/count/total limits")


def choose(root, original, current):
    old = checked_path(root, original, missing=True)
    new = checked_path(root, current, missing=True)
    if original == current:
        require(old is not None, "selected input is absent")
        return old, original
    require(not (old is not None and new is not None), "ambiguous original/current inputs")
    require(old is not None or new is not None, "both exact input locations are absent")
    return (new, current) if new is not None else (old, original)


def write_data(view, name, raw, identity, records, origin, budget):
    name = relative(name)
    require(name not in records, "duplicate selected output path")
    checked_identity(raw, identity)
    budget.file(len(raw))
    target = view / name
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as handle:
        handle.write(raw)
    records[name] = {"identity": pin(raw), "origin": origin}


def copy_tree(root, view, original, selected, expected, records, budget, depth=0):
    require(depth <= MAX_DEPTH, "selected tree is too deep")
    path = checked_path(root, selected)
    info = path.lstat()
    require(stat.S_ISDIR(info.st_mode), "selected tree is not a directory")
    budget.node()
    entries = []
    with os.scandir(path) as scan:
        children = []
        for child in scan:
            require(len(children) < MAX_NODES, "selected directory has too many entries")
            relative(child.name)
            children.append(child.name)
    for name in children:
        source, logical = selected + "/" + name, original + "/" + name
        child = checked_path(root, source)
        mode = child.lstat().st_mode
        if stat.S_ISDIR(mode):
            digest = copy_tree(root, view, logical, source, None, records, budget, depth + 1)
            entries.append(("40000", name, digest))
        else:
            budget.node()
            raw, git_mode = read_file(child, budget.file_limit)
            identity = pin(raw)
            write_data(view, logical, raw, identity, records,
                       {"kind": "retained-tree-file", "physical_path": source,
                        "original_mode": git_mode}, budget)
            entries.append((git_mode, name, identity["git_blob"]))
    require(stable(path.lstat()) == stable(info), "selected tree changed while copied")
    digest = tree_digest(entries)
    if expected is not None:
        require(re.fullmatch(r"[0-9a-f]{40}", expected or "") is not None and digest == expected,
                "selected whole tree identity differs")
    return digest



def copy_relocated_tree(root, view, original, selected, binding, records, budget):
    """Preserve both exact whole trees while restoring one historical name."""
    require(set(binding) == {"current", "git_tree", "current_git_tree", "files", "renames"}
            and selected == binding["current"] and type(binding["files"]) is int
            and 0 < binding["files"] <= MAX_FILES, "relocated tree binding differs")
    prefix = relative(original) + "/"
    require(not any(name.startswith(prefix) for name in records),
            "relocated tree overlaps existing output")
    prior = set(records)
    copy_tree(root, view, original, selected, binding["current_git_tree"], records, budget)
    written = set(records) - prior
    require(len(written) == binding["files"] and all(name.startswith(prefix) for name in written),
            "relocated tree file domain differs")
    renames = binding["renames"]
    require(isinstance(renames, list) and len(renames) == 1,
            "exact single archived rename required")
    for rename in renames:
        budget.check()
        require(set(rename) == {"old", "new", "mode", "identity"},
                "relocated leaf binding differs")
        old, new = relative(rename["old"]), relative(rename["new"])
        require(old != new and PurePosixPath(old).parent == PurePosixPath(new).parent,
                "relocated leaf must keep its exact parent")
        source_name, target_name = prefix + new, prefix + old
        require(source_name in written and target_name not in records,
                "relocated leaf missing or ambiguous")
        record = records[source_name]
        require(record["origin"]["original_mode"] == rename["mode"]
                and rename["mode"] in {"100644", "100755"},
                "relocated leaf mode differs")
        source = checked_path(view, source_name)
        require(checked_path(view, target_name, missing=True) is None,
                "relocated output already exists")
        raw, _mode = read_file(source, budget.file_limit)
        checked_identity(raw, rename["identity"])
        require(record["identity"] == pin(raw), "relocated leaf record differs")
        source.rename(view / target_name)
        records[target_name] = records.pop(source_name)
        records[target_name]["origin"].update(
            historical_relative_path=old, current_relative_path=new,
            historical_tree=binding["git_tree"], current_tree=binding["current_git_tree"])
        written.remove(source_name)
        written.add(target_name)
    require(set(records) - prior == written, "relocated output domain changed")
    nodes = {}
    for name in sorted(written):
        budget.check()
        pieces = relative(name[len(prefix):]).split("/")
        require(len(pieces) <= MAX_DEPTH, "relocated output is too deep")
        node = nodes
        for part in pieces[:-1]:
            child = node.setdefault(part, {})
            require(isinstance(child, dict), "relocated file/directory collision")
            node = child
        require(pieces[-1] not in node, "duplicate relocated tree entry")
        record = records[name]
        mode = record["origin"]["original_mode"]
        require(mode in {"100644", "100755"}, "relocated tree mode differs")
        node[pieces[-1]] = (mode, record["identity"]["git_blob"])

    def digest(node):
        budget.check()
        return tree_digest([
            ("40000", name, digest(value)) if isinstance(value, dict)
            else (value[0], name, value[1]) for name, value in node.items()])

    require(digest(nodes) == binding["git_tree"],
            "relocated historical whole tree identity differs")


def validate_view(view, records):
    actual_paths = set()
    for directory, dirs, files in os.walk(view, followlinks=False):
        for name in dirs:
            require(not (Path(directory) / name).is_symlink(), "symbolic output directory")
        for name in files:
            actual_paths.add((Path(directory) / name).relative_to(view).as_posix())
    require(actual_paths == set(records), "temporary view inventory changed")
    for name, row in records.items():
        raw, _mode = read_file(checked_path(view, name))
        checked_identity(raw, row["identity"])


def materialize(root, specification, embedded, *, limits=None):
    """Build a data-only view; a failure cleans every partial output."""
    root = Path(root).resolve(strict=True)
    require(root.is_dir(), "repository root is not a directory")
    budget = Budget(limits)
    temp = tempfile.TemporaryDirectory(prefix="p196-frozen-test-data-", dir=root.parent)
    view = Path(temp.name)
    require(not view.is_relative_to(root), "temporary view must be outside the repository")
    records = {}
    try:
        for row in specification.get("trees", []):
            selected, actual_name = choose(root, row["original"], row["current"])
            require(selected.is_dir(), "selected prefix is not a directory")
            binding = TREE_RELOCATIONS.get(row["original"])
            if binding is not None:
                require(set(row) == {"original", "current", "git_tree"}
                        and row["current"] == binding["current"]
                        and row["git_tree"] == binding["git_tree"],
                        "relocated fixture declaration differs")
            if binding is not None and actual_name == binding["current"]:
                copy_relocated_tree(root, view, row["original"], actual_name,
                                    binding, records, budget)
            else:
                copy_tree(root, view, row["original"], actual_name, row["git_tree"], records, budget)
        for row in specification.get("files", []):
            selected, actual_name = choose(root, row["original"], row["current"])
            budget.node()
            raw, mode = read_file(selected, budget.file_limit)
            require(mode == row.get("mode", "100644"), "selected file mode differs")
            identity = checked_identity(raw, row["identity"])
            write_data(view, row["original"], raw, identity, records,
                       {"kind": "retained-file", "physical_path": actual_name,
                        "original_mode": mode}, budget)
        for key in specification.get("embedded", []):
            require(key in embedded, "unknown embedded historical input")
            row = embedded[key]
            raw = row["complete_utf8"].encode("utf-8")
            write_data(view, row["path"], raw, row["identity"], records,
                       {"kind": "pinned-historical-text", "source": row["source"]}, budget)
        budget.check()
        validate_view(view, records)
        return temp, view, records, {"files": budget.files, "bytes": budget.bytes}
    except BaseException:
        temp.cleanup()
        raise


def load_plan(path=PLAN_FILE):
    raw, _mode = read_file(path, MAX_PLAN)
    require(hashlib.sha256(raw).hexdigest() == PLAN_SHA256, "fixture plan identity differs")
    plan = json.loads(raw)
    require(plan.get("schema") == "p196-frozen-maintenance-test-inputs-v1"
            and plan.get("data_only") is True and plan.get("native_execution") is False,
            "fixture plan scope differs")
    require(plan["original_snapshot"] == {
        "commit": "f463373f527ab533361faf1385b9ccbaeb2c9c05",
        "tree": "aa499ca844d2ad37d6aeeeccd7d89b94480d3d2b"},
        "fixture original snapshot differs")
    require(isinstance(plan["scopes"], dict) and len(plan["scopes"]) == 13,
            "fixture scope inventory differs")
    return plan


def fixture_root(scope):
    """Return the exact selected historical bytes; ambient fixture paths are ignored."""
    with _LOCK:
        root = Path(__file__).resolve().parents[1]
        key = (str(root), scope)
        if key in _CACHE:
            _temp, view, records, _counts = _CACHE[key]
            validate_view(view, records)
            return view
        plan = load_plan()
        require(scope in plan["scopes"], "unlisted test scope")
        value = materialize(root, plan["scopes"][scope], plan["embedded"])
        try:
            require(sum(item[3]["bytes"] for item in _CACHE.values()) + value[3]["bytes"] <= MAX_TOTAL,
                    "all cached views exceed total byte limit")
        except BaseException:
            value[0].cleanup()
            raise
        _CACHE[key] = value
        return value[1]


def cleanup():
    with _LOCK:
        values = list(_CACHE.values())
        _CACHE.clear()
        for temp, _view, _records, _counts in values:
            temp.cleanup()


atexit.register(cleanup)
