#!/usr/bin/env python3
"""Bounded low-level guards for exact1ecad; never an intake or proof validation.

All mutable fixtures are tiny labeled text files in this harness's fresh
actual/run-* directory. No Lean source, source plan, native master, module
map, accepted object or real intake evidence is a fixture.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
import resource
import signal
import shutil
import stat
import sys
import time
import traceback
import uuid

sys.dont_write_bytecode = True
HELPER_SHA256 = "1ecad6b7d83448c5185b0948ba10ea759337789564cb248c7948e63ccecb14fb"
HELPER_BYTES = 65546
ADDRESS_SPACE_BYTES = 512 * 1024**2
CPU_SECONDS = 60
WALL_SECONDS = 90
MAX_TEXT_BYTES = 64
MAX_INITIAL_TEXT_BYTES = 4096
MAX_INITIAL_TEXT_FILES = 16
FIXTURE_PREFIX = b"TEST_FIXTURE_ONLY\n"
PASS_STATUS = "LOW_LEVEL_GUARDS_PASSED_NOT_AN_INTAKE_VALIDATION"
ALLOWED_HELPER_CALLS = {
    "<module>", "<dictcomp>", "<listcomp>", "<setcomp>", "<genexpr>", "<lambda>",
    "need", "relative", "file_at", "canonical_root", "digest_string", "natural",
    "descriptor", "checked_file", "sha", "tree_snapshot", "immutable_link_possible",
    "materialize_file", "fsync_directory", "clone_tree", "storage_preflight",
    "saved_roots", "journal_bound", "encoded", "write_json", "verify_output",
}
FORBIDDEN_HELPER_CALLS = {
    "main", "recovered", "original_helper", "original_plan", "validate_inputs",
    "controls", "plan_shape", "reviewed_universe", "d3_manifest_bindings",
    "reference_documents", "required_evidence", "utility", "intake_pin",
}

class HarnessFailure(RuntimeError):
    pass

class ForbiddenHelperCall(HarnessFailure):
    pass

def require(condition, message):
    if not condition:
        raise HarnessFailure(message)

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(65536), b""):
            h.update(block)
    return h.hexdigest()

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()

def fsync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def save_new(path, value):
    path = Path(path)
    require(not os.path.lexists(path), "Never overwrite a prior test record")
    with path.open("xb") as stream:
        stream.write(encoded(value)); stream.flush(); os.fsync(stream.fileno())
    fsync_dir(path.parent)

def file_state(path):
    path = Path(path)
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and not path.is_symlink(), "Fixture must be regular")
    return {
        "device": info.st_dev, "inode": info.st_ino, "bytes": info.st_size,
        "mode": stat.S_IMODE(info.st_mode), "mtime_ns": info.st_mtime_ns,
        "link_count": info.st_nlink, "ctime_ns": info.st_ctime_ns,
        "uid": info.st_uid, "gid": info.st_gid, "sha256": digest(path),
    }

def stable_original(before, after):
    for key in ("device", "inode", "bytes", "mode", "uid", "gid", "mtime_ns", "sha256"):
        require(before[key] == after[key], "Original fixture changed: " + key)

def binding(path):
    current = file_state(path)
    return {key: current[key] for key in ("bytes", "sha256", "mode")}

def inventory(root):
    """Independent fixture inventory; lstat special entries without opening them."""
    root = Path(root)
    result = {}
    def visit(directory):
        for entry in sorted(os.scandir(directory), key=lambda e: e.name):
            path = Path(entry.path)
            info = path.lstat()
            row = {"mode": stat.S_IMODE(info.st_mode), "inode": info.st_ino,
                   "device": info.st_dev, "mtime_ns": info.st_mtime_ns}
            if stat.S_ISLNK(info.st_mode):
                row.update(kind="symlink", target=os.readlink(path))
            elif stat.S_ISDIR(info.st_mode):
                row["kind"] = "directory"; visit(path)
            elif stat.S_ISREG(info.st_mode):
                row.update(kind="file", bytes=info.st_size, sha256=digest(path))
            elif stat.S_ISFIFO(info.st_mode):
                row["kind"] = "fifo"
            else:
                row["kind"] = "other_special"
            result[path.relative_to(root).as_posix()] = row
    visit(root)
    return result

def reject_value(case, label, operation, message=None):
    try:
        operation()
    except ValueError as error:
        if message is not None:
            require(message in str(error), "Wrong rejection point: " + label + ": " + str(error))
        case["rejections"].append({"label": label, "type": type(error).__name__, "message": str(error)})
        return
    raise HarnessFailure("Expected ValueError was not raised: " + label)


class ProtectedOriginalObserver:
    """Observe real Python file events without substituting filesystem results."""
    def __init__(self):
        self.protected = {}
        self.events = []
        self.violations = []

    def protect(self, path):
        path = Path(path)
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and not path.is_symlink(), "Protect only owned regular dummy files")
        key = (info.st_dev, info.st_ino)
        entry = {"path": str(path), "device": info.st_dev, "inode": info.st_ino,
                 "mode": stat.S_IMODE(info.st_mode), "mtime_ns": info.st_mtime_ns}
        if key in self.protected:
            require(self.protected[key] == entry, "Protected dummy identity changed")
        else:
            self.protected[key] = entry

    def identity(self, value, directory_fd=None):
        try:
            if type(value) is int:
                info = os.fstat(value)
            else:
                info = os.stat(value, dir_fd=directory_fd, follow_symlinks=True)
            return info.st_dev, info.st_ino
        except (FileNotFoundError, NotADirectoryError):
            return None

    def observe(self, event, args):
        checks = []
        if event == "open":
            value, mode, flags = args
            writing = bool((flags or 0) & (os.O_WRONLY | os.O_RDWR | os.O_APPEND | os.O_CREAT | os.O_TRUNC))
            writing = writing or (isinstance(mode, str) and any(c in mode for c in "wax+"))
            checks.append((value, None, writing))
        elif event in ("os.chmod", "os.utime"):
            directory_fd = args[-1] if len(args) > 2 and type(args[-1]) is int and args[-1] != -1 else None
            checks.append((args[0], directory_fd, True))
        elif event == "os.truncate":
            checks.append((args[0], None, True))
        elif event in ("os.remove", "os.rmdir"):
            directory_fd = args[1] if len(args) > 1 and args[1] != -1 else None
            checks.append((args[0], directory_fd, True))
        elif event == "os.rename":
            source_fd = args[2] if len(args) > 2 and args[2] != -1 else None
            target_fd = args[3] if len(args) > 3 and args[3] != -1 else None
            checks.extend(((args[0], source_fd, True), (args[1], target_fd, True)))
        elif event == "os.link":
            source_fd = args[2] if len(args) > 2 and args[2] != -1 else None
            checks.append((args[0], source_fd, False))
        else:
            return
        for value, directory_fd, modifying in checks:
            key = self.identity(value, directory_fd)
            if key in self.protected:
                row = {"event": event, "path_or_fd": value if type(value) is int else os.fsdecode(value),
                       "device": key[0], "inode": key[1], "modifying": modifying,
                       "protected_original": self.protected[key]["path"]}
                self.events.append(row)
                require(len(self.events) <= 20000, "Protected-file event budget exceeded")
                if modifying:
                    self.violations.append(row)
                    raise HarnessFailure("Refused write/chmod/removal/replacement of protected dummy original")

class Fixtures:
    def __init__(self, root, observer):
        self.root = root
        self.observer = observer
        self.initial_text_bytes = 0
        self.created_text_files = 0

    def directory(self, name, mode=0o700):
        path = self.root / name
        require(path.is_relative_to(self.root) and ".." not in path.parts, "Fixture outside fresh run")
        require(not os.path.lexists(path), "Fixture path exists")
        path.mkdir(parents=True, mode=0o700)
        path.chmod(mode)
        return path

    def text(self, path, label, mode=0o644):
        path = Path(path)
        require(path.is_relative_to(self.root), "Fixture outside fresh run")
        require(not os.path.lexists(path), "Fixture file exists")
        content = FIXTURE_PREFIX + label.encode("ascii") + b"\n"
        require(len(content) <= MAX_TEXT_BYTES, "Text fixture too large")
        require(self.initial_text_bytes + len(content) <= MAX_INITIAL_TEXT_BYTES, "Fixture budget exceeded")
        require(self.created_text_files < MAX_INITIAL_TEXT_FILES, "Initial text-file budget exceeded")
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(content); stream.flush(); os.fsync(stream.fileno())
        path.chmod(mode)
        self.observer.protect(path)
        self.initial_text_bytes += len(content)
        self.created_text_files += 1
        return path

def argument_guards(helper, fixtures, root, case):
    good_digest = hashlib.sha256(FIXTURE_PREFIX).hexdigest()
    require(str(helper.relative("tiny/fixture.txt")) == "tiny/fixture.txt", "Valid path rejected")
    for value in ("", "/absolute", "../outside", "tiny/../outside", "tiny//file",
                  "tiny/./file", "tiny\\file", "line\nbreak", "zero\x00byte", 7, None):
        reject_value(case, "relative:" + repr(value), lambda value=value: helper.relative(value))
    require(helper.digest_string(good_digest) == good_digest, "Valid digest rejected")
    for value in ("A" * 64, "g" * 64, "0" * 63, "0" * 65, True, None):
        reject_value(case, "digest:" + repr(value), lambda value=value: helper.digest_string(value))
    require(helper.natural(0) == 0 and helper.natural(7, True) == 7, "Valid natural rejected")
    for value in (-1, True, 1.0, "1", None):
        reject_value(case, "natural:" + repr(value), lambda value=value: helper.natural(value))
    reject_value(case, "positive_zero", lambda: helper.natural(0, True))
    good = {"path": "tiny/fixture.txt", "sha256": good_digest, "bytes": len(FIXTURE_PREFIX)}
    require(helper.descriptor(dict(good)) == good, "Valid tiny descriptor rejected")
    malformed = [
        {}, {k: v for k, v in good.items() if k != "bytes"},
        {**good, "extra": "DUMMY"}, {**good, "path": "../outside"},
        {**good, "sha256": "X" * 64}, {**good, "bytes": 0}, {**good, "bytes": True},
    ]
    for index, value in enumerate(malformed):
        reject_value(case, "descriptor:" + str(index), lambda value=value: helper.descriptor(value))

def tree_regularity_guards(helper, fixtures, root, case):
    regular = fixtures.text(root / "regular.txt", "regular root is not a directory")
    reject_value(case, "regular_file_as_tree", lambda: helper.tree_snapshot(regular), "Expected directory")
    actual = fixtures.directory(str(root.relative_to(fixtures.root) / "actual_directory"))
    fixtures.text(actual / "label.txt", "owned symlink destination")
    link = root / "root_link"
    link.symlink_to(actual, target_is_directory=True)
    reject_value(case, "symlink_root", lambda: helper.tree_snapshot(link), "Symlink or noncanonical root")
    for kind in ("file_link", "directory_link", "fifo"):
        tree = fixtures.directory(str(root.relative_to(fixtures.root) / kind))
        if kind == "file_link":
            (tree / "entry").symlink_to(regular)
        elif kind == "directory_link":
            (tree / "entry").symlink_to(actual, target_is_directory=True)
        else:
            os.mkfifo(tree / "entry", mode=0o600)
        reject_value(case, kind, lambda tree=tree: helper.tree_snapshot(tree), "Symlink/special")

def readonly_link_guard(helper, fixtures, root, case):
    source = fixtures.text(root / "readonly_original.txt", "same-device readonly source", 0o444)
    alias = root / "readonly_alias.txt"
    os.link(source, alias, follow_symlinks=False)
    before, alias_before = file_state(source), file_state(alias)
    target = root / "linked_copy.txt"
    with (root / "materialization.jsonl").open("x", encoding="utf-8") as journal:
        method = helper.materialize_file(source, target, binding(source), journal, 0)
    after, copied = file_state(source), file_state(target)
    require(method == "FRESH_IMMUTABLE_HARDLINK", "Readonly same-device file was not linked")
    stable_original(before, after)
    stable_original(alias_before, file_state(alias))
    require((after["device"], after["inode"]) == (copied["device"], copied["inode"]), "Link identity differs")
    require(after["link_count"] == before["link_count"] + 1, "Unexpected link count")
    require(copied["mode"] == 0o444 and copied["sha256"] == before["sha256"], "Link bytes/mode differ")
    require(json.loads((root / "materialization.jsonl").read_text()) ==
            {"source": str(source), "target": str(target), "method": method, **binding(source)},
            "Readonly link journal differs")
    for label, bad, message in (
        ("stale_hash", {**binding(source), "sha256": "0" * 64}, "File hash mismatch"),
        ("stale_mode", {**binding(source), "mode": 0o644}, "Source mode or size changed"),
    ):
        refused = root / (label + "_absent.txt")
        with (root / (label + ".jsonl")).open("x", encoding="utf-8") as journal:
            reject_value(case, label,
                         lambda refused=refused, bad=bad: helper.materialize_file(source, refused, bad, journal, 0),
                         message)
        require(not os.path.lexists(refused), "Stale binding created a file")
        stable_original(before, file_state(source)); stable_original(alias_before, file_state(alias))
    case.update(method=method, original_before=before, original_after=after, target=copied,
                original_alias_before=alias_before, original_alias_after=file_state(alias),
                allowed_inode_metadata_changes=["link_count", "ctime"],
                no_original_chmod_or_write=True)

def writable_copy_guard(helper, fixtures, root, case):
    source = fixtures.text(root / "writable_original.txt", "independent writable source", 0o644)
    alias = root / "writable_alias.txt"
    os.link(source, alias, follow_symlinks=False)
    before, alias_before = file_state(source), file_state(alias)
    target = root / "independent_copy.txt"
    with (root / "materialization.jsonl").open("x", encoding="utf-8") as journal:
        method = helper.materialize_file(source, target, binding(source), journal, 0)
    copied = file_state(target)
    require(method == "FRESH_EXACT_COPY", "Writable file did not use exact independent copy")
    require((before["device"], before["inode"]) != (copied["device"], copied["inode"]), "Writable alias")
    require(copied["link_count"] == 1 and copied["mode"] == before["mode"], "Unsafe copied inode or mode")
    require(copied["sha256"] == before["sha256"], "Initial copy differs")
    stable_original(before, file_state(source)); stable_original(alias_before, file_state(alias))
    require(json.loads((root / "materialization.jsonl").read_text()) ==
            {"source": str(source), "target": str(target), "method": method, **binding(source)},
            "Independent-copy journal differs")
    replacement = FIXTURE_PREFIX + b"ONLY_COPIED_DUMMY_DESTINATION_CHANGED\n"
    require(len(replacement) <= MAX_TEXT_BYTES, "Mutation fixture too large")
    with target.open("wb") as stream:
        stream.write(replacement); stream.flush(); os.fsync(stream.fileno())
    changed = file_state(target)
    stable_original(before, file_state(source)); stable_original(alias_before, file_state(alias))
    require(changed["sha256"] != before["sha256"], "Copied dummy mutation did not distinguish bytes")
    require(changed["inode"] == copied["inode"], "Copy mutation replaced its inode")
    case.update(method=method, original_before=before, original_after=file_state(source),
                original_alias_before=alias_before, original_alias_after=file_state(alias),
                copied_before_mutation=copied, copied_after_mutation=changed,
                mutation_was_only_independent_dummy_destination=True)

def existing_target_guard(helper, fixtures, root, case):
    source = fixtures.text(root / "source.txt", "refused source", 0o444)
    target = fixtures.text(root / "existing.txt", "existing target must survive", 0o644)
    before_source, before_target = file_state(source), file_state(target)
    journal_path = root / "materialization.jsonl"
    with journal_path.open("x", encoding="utf-8") as journal:
        reject_value(case, "existing_target",
                     lambda: helper.materialize_file(source, target, binding(source), journal, 0),
                     "Unsafe or existing materialization target")
    stable_original(before_source, file_state(source)); stable_original(before_target, file_state(target))
    require(journal_path.stat().st_size == 0, "Refused action was journaled as materialized")
    case.update(original_source=before_source, preserved_target=before_target)

def linked_target_guard(helper, fixtures, root, case):
    source = fixtures.text(root / "source.txt", "new source must not replace linked target", 0o444)
    keeper = fixtures.text(root / "dummy_keeper.txt", "linked dummy target must survive", 0o444)
    target = root / "linked_target.txt"
    os.link(keeper, target, follow_symlinks=False)
    before_source, before_keeper, before_target = file_state(source), file_state(keeper), file_state(target)
    journal_path = root / "materialization.jsonl"
    with journal_path.open("x", encoding="utf-8") as journal:
        reject_value(case, "already_linked_target",
                     lambda: helper.materialize_file(source, target, binding(source), journal, 0),
                     "Unsafe or existing materialization target")
    reject_value(case, "linked_dummy_json_replacement",
                 lambda: helper.write_json(target, {"fixture": "DUMMY ONLY"}, replace=True),
                 "Receipt replacement must not affect any linked original")
    for path, before in ((source, before_source), (keeper, before_keeper), (target, before_target)):
        stable_original(before, file_state(path))
    require(journal_path.stat().st_size == 0 and not os.path.lexists(target.with_name(target.name + ".tmp")),
            "Refused linked destination produced output")
    case.update(original_source=before_source, linked_keeper=before_keeper, linked_target=before_target,
                no_actual_intake_receipt_used=True)

def reserve_guard(helper, fixtures, root, case):
    source = fixtures.text(root / "source.txt", "reserve-rejection original", 0o644)
    before = file_state(source)
    target = root / "fresh_parent" / "never_created.txt"
    observed = shutil.disk_usage(root)
    reserve = observed.total + 1024**2
    journal_path = root / "materialization.jsonl"
    with journal_path.open("x", encoding="utf-8") as journal:
        reject_value(case, "actual_filesystem_reserve",
                     lambda: helper.materialize_file(source, target, binding(source), journal, reserve),
                     "Storage reserve consumed")
    require(not os.path.lexists(target), "Reserve rejection created a destination file")
    require(journal_path.stat().st_size == 0, "Reserve rejection recorded materialization")
    stable_original(before, file_state(source))
    case.update(actual_disk_total=observed.total, actual_free_before=observed.free,
                requested_reserve=reserve, destination_file_created=False,
                parent_directory_created=target.parent.exists(),
                parent_directory_is_preserved=True, no_mocked_space=True)

def clone_layout_guard(helper, fixtures, root, case):
    prefix = root.relative_to(fixtures.root)
    source = fixtures.directory(str(prefix / "original_tree"), 0o750)
    nested = fixtures.directory(str(prefix / "original_tree" / "nested"), 0o710)
    fixtures.directory(str(prefix / "original_tree" / "nested" / "empty"), 0o500)
    fixtures.directory(str(prefix / "original_tree" / "separate_empty"), 0o700)
    paths = {
        "README.txt": fixtures.text(source / "README.txt", "readonly root label", 0o444),
        "nested/writable.txt": fixtures.text(nested / "writable.txt", "independent nested label", 0o640),
        "nested/executable_text.txt": fixtures.text(nested / "executable_text.txt", "never-executed text", 0o550),
    }
    alias = source / "readonly_alias.txt"
    os.link(paths["README.txt"], alias, follow_symlinks=False)
    paths["readonly_alias.txt"] = alias
    before = {name: file_state(path) for name, path in paths.items()}
    expected = {
        "files": {name: binding(path) for name, path in sorted(paths.items())},
        "directories": {"": 0o750, "nested": 0o710, "nested/empty": 0o500, "separate_empty": 0o700},
    }
    require(helper.tree_snapshot(source) == expected, "Original fixture layout differs from explicit specification")
    target = root / "cloned_tree"
    with (root / "materialization.jsonl").open("x", encoding="utf-8") as journal:
        methods = helper.clone_tree(source, target, expected, journal, 0)
    require(helper.tree_snapshot(target) == expected, "Clone omits a file/empty directory/mode")
    require(stat.S_IMODE(target.lstat().st_mode) == expected["directories"][""], "Root mode differs")
    actual = inventory(target)
    expected_names = set(paths) | {name for name in expected["directories"] if name}
    require(set(actual) == expected_names, "Independent clone path set differs")
    for name, mode in expected["directories"].items():
        path = target / name
        require(path.is_dir() and not path.is_symlink() and stat.S_IMODE(path.lstat().st_mode) == mode,
                "Directory or empty-directory mode differs")
    for name, original in paths.items():
        copied = target / name
        stable_original(before[name], file_state(original))
        require(copied.read_bytes() == original.read_bytes(), "Independent file-byte comparison differs")
        require(stat.S_IMODE(copied.lstat().st_mode) == expected["files"][name]["mode"], "File mode differs")
        if before[name]["mode"] & 0o222:
            require(copied.stat().st_ino != original.stat().st_ino, "Writable clone aliases original")
        else:
            require((copied.stat().st_dev, copied.stat().st_ino) ==
                    (original.stat().st_dev, original.stat().st_ino), "Readonly clone is not same-device link")
    require(methods == {"FRESH_IMMUTABLE_HARDLINK": 3, "FRESH_EXACT_COPY": 1}, "Unexpected clone methods")
    journal_rows = [json.loads(line) for line in (root / "materialization.jsonl").read_text().splitlines()]
    expected_rows = [
        {"source": str(source / name), "target": str(target / name),
         "method": "FRESH_EXACT_COPY" if info["mode"] & 0o222 else "FRESH_IMMUTABLE_HARDLINK", **info}
        for name, info in expected["files"].items()
    ]
    require(journal_rows == expected_rows, "Clone journal omits or changes a path/method/binding")
    file_conflict = fixtures.text(root / "existing_file_conflict.txt", "clone file conflict survives", 0o644)
    conflict_before = file_state(file_conflict)
    with (root / "refused_clone.jsonl").open("x", encoding="utf-8") as journal:
        for name, destination in (("existing_cloned_directory", target), ("existing_file_conflict", file_conflict)):
            reject_value(case, name,
                         lambda destination=destination: helper.clone_tree(source, destination, expected, journal, 0),
                         "Original evidence destination already exists")
    stable_original(conflict_before, file_state(file_conflict))
    require(helper.tree_snapshot(target) == expected, "Refused clone overwrote its prior destination")
    case.update(explicit_expected_layout=expected, actual_layout=actual, methods=methods,
                original_file_states=before, all_empty_directories_preserved=True)

def storage_preflight_guard(helper, fixtures, root, case):
    prefix = root.relative_to(fixtures.root)
    parent = fixtures.directory(str(prefix / "tiny_parent"))
    fixtures.text(parent / "writable.txt", "nonempty copy-budget input", 0o644)
    argument_seed = fixtures.text(root / "argument_seed.txt", "plain text, not a source plan", 0o600)
    roots = {"parent": parent}
    snapshots = {"parent": helper.tree_snapshot(parent)}
    derived_empty = {"owners": {}, "modules": {}, "membership": {}, "cohorts": [], "scope": {}}
    # Deliberately incomplete low-level arguments. They are not a valid intake/source plan.
    arguments = {"cohorts": [], "storage": {
        "mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY",
        "maximum_copy_bytes": 0, "minimum_free_after_bytes": 0,
    }}
    references = {"dummy_text_argument": argument_seed}
    out = root / "never_materialized"
    before = inventory(root)
    reject_value(case, "copy_budget_before_materialization",
                 lambda: helper.storage_preflight(out, roots, snapshots, derived_empty,
                                                  arguments, references, argument_seed),
                 "Explicit original-byte copy budget exceeded")
    require(not os.path.lexists(out) and inventory(root) == before,
            "Budget preflight materialized or changed fixture paths")
    observed = shutil.disk_usage(root)
    arguments["storage"]["maximum_copy_bytes"] = MAX_INITIAL_TEXT_BYTES
    arguments["storage"]["minimum_free_after_bytes"] = observed.total + 256 * 1024**2
    reject_value(case, "actual_space_before_materialization",
                 lambda: helper.storage_preflight(out, roots, snapshots, derived_empty,
                                                  arguments, references, argument_seed),
                 "Insufficient fresh space")
    require(not os.path.lexists(out) and inventory(root) == before,
            "Space preflight materialized or changed fixture paths")
    case.update(actual_disk_total=observed.total, actual_free_before=observed.free,
                requested_minimum_free=arguments["storage"]["minimum_free_after_bytes"],
                no_mocked_space_or_inodes=True, materialization_directory_created=False,
                argument_containers_are_intentionally_incomplete_not_a_plan=True)

def unfinished_receipt_guard(helper, fixtures, root, case):
    before = inventory(root)
    for status in ("STARTED", "starting"):
        unfinished = {"schema": "e8-native-d3-d4-fanin-receipt-v1", "status": status}
        reject_value(case, "unfinished:" + status,
                     lambda unfinished=unfinished: helper.verify_output(root, None, None, None, unfinished),
                     "No completed fan-in metadata receipt")
    require(inventory(root) == before, "Early receipt guard wrote files")
    case.update(in_memory_dummy_fields_only=True, later_evidence_arguments_are_none=True,
                no_intake_receipt_file_or_real_evidence=True)

CASES = [
    ("argument_guards", argument_guards),
    ("tree_regularity_guards", tree_regularity_guards),
    ("readonly_same_device_link", readonly_link_guard),
    ("writable_independent_copy", writable_copy_guard),
    ("existing_target_refusal", existing_target_guard),
    ("linked_target_refusal", linked_target_guard),
    ("reserve_before_destination_file", reserve_guard),
    ("complete_clone_layout", clone_layout_guard),
    ("storage_preflight_failures", storage_preflight_guard),
    ("unfinished_receipt_early_guard", unfinished_receipt_guard),
]

def enforce_limits():
    require(hasattr(os, "sched_getaffinity") and hasattr(os, "sched_setaffinity"),
            "This harness requires real Linux CPU affinity")
    available = sorted(os.sched_getaffinity(0))
    require(bool(available), "No actual CPU is available")
    os.sched_setaffinity(0, {available[0]})
    observed_affinity = sorted(os.sched_getaffinity(0))
    require(observed_affinity == [available[0]], "Single-CPU affinity was not enforced")
    as_before = resource.getrlimit(resource.RLIMIT_AS)
    cpu_before = resource.getrlimit(resource.RLIMIT_CPU)
    require(as_before[1] == resource.RLIM_INFINITY or as_before[1] >= ADDRESS_SPACE_BYTES,
            "Inherited address-space hard limit is below the requested bound")
    require(cpu_before[1] == resource.RLIM_INFINITY or cpu_before[1] >= CPU_SECONDS,
            "Inherited CPU hard limit is below the requested bound")
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_SPACE_BYTES, ADDRESS_SPACE_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS - 1, CPU_SECONDS))
    require(resource.getrlimit(resource.RLIMIT_AS) == (ADDRESS_SPACE_BYTES, ADDRESS_SPACE_BYTES),
            "Address-space limit differs")
    require(resource.getrlimit(resource.RLIMIT_CPU) == (CPU_SECONDS - 1, CPU_SECONDS),
            "CPU limit differs")
    return {
        "cpu_affinity_before": available, "cpu_affinity": observed_affinity,
        "address_space_soft_and_hard_bytes": list(resource.getrlimit(resource.RLIMIT_AS)),
        "cpu_soft_and_hard_seconds": list(resource.getrlimit(resource.RLIMIT_CPU)),
        "wall_alarm_seconds": WALL_SECONDS,
    }

def canonical_regular(path):
    path = Path(os.path.abspath(path))
    require(path.resolve(strict=True) == path, "Symlink/noncanonical source path")
    require(stat.S_ISREG(path.lstat().st_mode), "Source must be a regular file")
    return path

def load_exact_helper(path):
    spec = importlib.util.spec_from_file_location("e8_fanin_guard_fixture_target", str(path))
    require(spec is not None and spec.loader is not None, "No exact source loader")
    module = importlib.util.module_from_spec(spec)
    # Loads fixed definitions only; its __main__ block is not entered.
    spec.loader.exec_module(module)
    return module

def make_run_directory(own):
    directory = own.parent
    require(directory.name == "native_d4_guard_tests_v1" and directory.parent.name == "tooling",
            "Harness must remain in its explicitly owned tooling directory")
    actual = directory / "actual"
    if os.path.lexists(actual):
        require(actual.resolve(strict=True) == actual and stat.S_ISDIR(actual.lstat().st_mode),
                "Existing actual marker parent is unsafe")
    else:
        actual.mkdir(mode=0o700)
        fsync_dir(directory)
    name = "run-" + str(time.time_ns()) + "-" + str(os.getpid()) + "-" + uuid.uuid4().hex
    run = actual / name
    run.mkdir(mode=0o700, exist_ok=False)
    fsync_dir(actual)
    return run

def main():
    if not __debug__ or sys.flags.optimize:
        raise SystemExit("Refuse optimized Python; no test execution")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--helper", required=True, type=Path)
    parser.add_argument("--expected-source-sha256", required=True)
    parser.add_argument("--execute", action="store_true", required=True,
                        help="Explicitly authorize this one bounded fixture run after source review")
    args = parser.parse_args()
    require(args.execute, "Explicit fixture execution argument required")
    require(re.fullmatch(r"[0-9a-f]{64}", args.expected_source_sha256) is not None,
            "Expected harness SHA256 is required")
    own = canonical_regular(__file__)
    helper_path = canonical_regular(args.helper)
    require(digest(own) == args.expected_source_sha256, "Harness source binding differs")
    require(helper_path.stat().st_size == HELPER_BYTES and digest(helper_path) == HELPER_SHA256,
            "Exact reviewed 1ecad source is required")
    require(sys.getprofile() is None, "Refuse to replace an existing profiler")
    run = make_run_directory(own)
    start = time.monotonic()
    result = {
        "schema": "e8-fanin-low-level-guard-test-run-v1", "status": "STARTED",
        "source": {"path": str(own), "sha256": digest(own), "bytes": own.stat().st_size},
        "helper": {"path": str(helper_path), "sha256": HELPER_SHA256, "bytes": HELPER_BYTES},
        "run_directory": str(run), "actual_fixture_run": True,
        "cases": [], "scope": "TINY_DUMMY_FILES_AND_EARLY_GUARDS_ONLY",
        "whole_intake_validated": False, "union_created": False, "proof_acceptance_claimed": False,
        "limitations": [
            "No main/recovered/original_helper or original native evidence is invoked.",
            "No complete intake, parent/cohort provenance, forest ancestry, stage receipt or proof validation.",
            "No compiler, checker, finite predicate, graph query, subprocess, Git or network action.",
            "Only actual local same-device behavior is exercised; no mocked disk, inode or cross-device facts.",
            "No cross-device copy, inode exhaustion, racing writer or process-crash/SIGKILL test.",
            "Protected-inode observation covers Python audited open/chmod/utime/truncate/remove/rename/link events, not arbitrary external syscalls.",
            "Hardlink creation may change link count and ctime; source bytes/mode/device/inode/mtime must stay exact.",
            "Readonly permission bits do not prove external immutability; real inputs still require their ownership contract.",
            "A failure or interruption preserves all fixture paths and logs; missing final RESULT never means success.",
            "The copy-budget inputs and STARTED dictionaries are intentionally incomplete dummy arguments, not plans or receipts.",
        ],
    }
    save_new(run / "RUN_CREATED.json", result)
    old_alarm = signal.getsignal(signal.SIGALRM)
    old_cpu = signal.getsignal(signal.SIGXCPU)
    profile_installed = False
    calls = {}
    fixtures = None
    observer = None
    exit_code = 1

    def bound_signal(signum, frame):
        raise HarnessFailure("Actual resource signal received: " + str(signum))

    def profile(frame, event, arg):
        if event == "call" and frame.f_code.co_filename == str(helper_path):
            name = frame.f_code.co_name
            calls[name] = calls.get(name, 0) + 1
            if name in FORBIDDEN_HELPER_CALLS or name not in ALLOWED_HELPER_CALLS:
                raise ForbiddenHelperCall("Refused helper call before its body: " + name)
            if sum(calls.values()) > 20000:
                raise HarnessFailure("Bounded low-level helper call budget exceeded")

    try:
        signal.signal(signal.SIGALRM, bound_signal)
        signal.signal(signal.SIGXCPU, bound_signal)
        signal.alarm(WALL_SECONDS)
        result["limits"] = enforce_limits()
        save_new(run / "STARTED.json", result)
        observer = ProtectedOriginalObserver()
        sys.addaudithook(observer.observe)
        sys.setprofile(profile); profile_installed = True
        helper = load_exact_helper(helper_path)
        fixtures_root = run / "fixtures"
        fixtures_root.mkdir(mode=0o700)
        fixtures = Fixtures(fixtures_root, observer)
        with (run / "CASES.jsonl").open("x", encoding="utf-8") as journal:
            for ordinal, (name, function) in enumerate(CASES):
                case_root = fixtures.directory(str(ordinal).zfill(2) + "_" + name)
                case = {"ordinal": ordinal, "name": name, "status": "STARTED", "rejections": []}
                save_new(case_root / "CASE_STARTED.json", case)
                case_start = time.monotonic()
                try:
                    function(helper, fixtures, case_root, case)
                    case["status"] = "PASSED_LOW_LEVEL_GUARD"
                except BaseException as error:
                    case.update(status="FAILED", error_type=type(error).__name__,
                                error=str(error), traceback=traceback.format_exc())
                    raise
                finally:
                    case["wall_seconds"] = time.monotonic() - case_start
                    save_new(case_root / "CASE_RESULT.json", case)
                    journal.write(json.dumps(case, sort_keys=True, allow_nan=False) + "\n")
                    journal.flush(); os.fsync(journal.fileno())
                    result["cases"].append(case)
        require(len(result["cases"]) == len(CASES) and
                all(c["status"] == "PASSED_LOW_LEVEL_GUARD" for c in result["cases"]),
                "Incomplete low-level cases")
        require(not (set(calls) & FORBIDDEN_HELPER_CALLS), "Forbidden helper call was observed")
        require(not observer.violations, "Protected-original mutation was observed")
        require(digest(own) == args.expected_source_sha256 and digest(helper_path) == HELPER_SHA256,
                "Reviewed source changed during fixtures")
        result["status"] = PASS_STATUS
        exit_code = 0
    except BaseException as error:
        result.update(status="FAILED_LOW_LEVEL_FIXTURE_RUN", error_type=type(error).__name__,
                      error=str(error), traceback=traceback.format_exc())
    finally:
        signal.alarm(0)
        if profile_installed:
            sys.setprofile(None)
        signal.signal(signal.SIGALRM, old_alarm)
        signal.signal(signal.SIGXCPU, old_cpu)
        result["helper_call_counts"] = dict(sorted(calls.items()))
        result["protected_originals"] = [] if observer is None else list(observer.protected.values())
        result["protected_inode_events"] = [] if observer is None else observer.events
        result["protected_inode_violations"] = [] if observer is None else observer.violations
        result["python_audit_hook_observation_only"] = True
        result["fixture_initial_text_files"] = 0 if fixtures is None else fixtures.created_text_files
        result["fixture_initial_text_bytes"] = 0 if fixtures is None else fixtures.initial_text_bytes
        result["wall_seconds"] = time.monotonic() - start
        result["all_fixture_paths_preserved"] = True
        save_new(run / "RESULT.json", result)
        print(json.dumps({"status": result["status"], "result": str(run / "RESULT.json"),
                          "completed_cases": len(result["cases"])}, sort_keys=True), flush=True)
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
