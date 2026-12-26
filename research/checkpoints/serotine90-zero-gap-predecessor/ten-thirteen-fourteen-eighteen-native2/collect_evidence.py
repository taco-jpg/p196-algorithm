#!/usr/bin/env python3
"""Preserve one complete original255 ZIP, its retained251, selected authorities and raw compiler streams."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys
import time

sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2"
ROOT = Path.cwd().resolve(strict=True)
TMP = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
HERE = ROOT / PACKET
INPUTS_BLOB = "c0f5a9d2da44edd9870ff7ff6f27856c2d38fc46"
FETCH_BLOB = "a8cf1efee2fabad79dce4d0be3c103df2d1b275d"
CARRIER_READER_BLOB = "a06a853c0efc08b9a97f3786cac9adcb4314afe6"


def load_pinned(name, pin, namespace):
    path = HERE / name
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == pin
    spec = importlib.util.spec_from_file_location(namespace, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


c = load_pinned("native2_inputs.py", INPUTS_BLOB, "native2_collection_primitives")
f = load_pinned("fetch_foundation_parent.py", FETCH_BLOB, "native2_collection_archive_reader")
g = load_pinned("fetch_original255.py", CARRIER_READER_BLOB, "native2_collection_outer255_reader")
t, SPEC, require = c.t, f.SPEC, c.require
CARRIER = g.CARRIER
require(g.a.SPEC_RAW == f.a.SPEC_RAW, "Collector readers disagree on retained251")
RUNTIME = t.APPLICATION_RUNTIME
OUTPUT = TMP / (RUNTIME + "-evidence")
require(not OUTPUT.exists() and not OUTPUT.is_symlink(), "Evidence directory already exists")
OUTPUT.mkdir()
FILES, MISSING, ERRORS = {}, [], []
UNVERIFIED = {}
START = time.monotonic()
ARCHIVE_COMPLETE = False
CURRENT_ACQUISITIONS = None


def remaining():
    require(time.monotonic() - START <= 300, "Evidence collection300-second limit exceeded")


def output_path(name):
    path = OUTPUT
    parts = c._relative(name)
    for part in parts[:-1]:
        path = path / part
        if not path.exists():
            path.mkdir()
        require(path.is_dir() and not path.is_symlink(), "Evidence ancestor is redirected")
    target = path / parts[-1]
    require(not target.exists() and not target.is_symlink(), "Duplicate evidence destination")
    return target


def copy_small(source_root, source_name, destination=None, required=True):
    remaining()
    destination = destination or source_name
    source = Path(source_root).joinpath(*c._relative(source_name))
    if not source.exists():
        require(not source.is_symlink(), "Missing source path is a symlink")
        if required:
            MISSING.append(destination)
        return False
    raw = c.regular_bytes(source_root, source_name, 32 * 1024 * 1024)
    target = output_path(destination)
    target.write_bytes(raw)
    require(c.regular_bytes(OUTPUT, destination, len(raw)) == raw, "Evidence copy differs")
    FILES[destination] = c.record(raw)
    return True


def preserve_acquisition_accounting():
    global CURRENT_ACQUISITIONS
    name = CARRIER["runtime"]["download_receipt"]
    path = TMP / name
    if not path.exists():
        require(not path.is_symlink(), "Missing download receipt is redirected")
        MISSING.append(name)
        return
    raw = c.regular_bytes(TMP, name)
    target = output_path(name)
    target.write_bytes(raw)
    require(c.regular_bytes(OUTPUT, name, len(raw)) == raw, "Download receipt copy differs")
    FILES[name] = c.record(raw)
    receipt = c.parse_json(raw, "Current download accounting")
    require(receipt["schema"] == "p196-native2-original255-download-v1"
            and receipt["source_commit"] == os.environ["GITHUB_SHA"]
            and receipt["parent"] == CARRIER["parent"]
            and receipt["original251_provider_acquisitions"] == 0,
            "Download accounting belongs to another source or parent")
    count = receipt["current_parent_acquisitions"]
    require(type(count) is int and count in (0, 1)
            and receipt["archive_endpoint_request_count"] == count
            and type(receipt["archive_transfer_count"]) is int
            and 0 <= receipt["archive_transfer_count"] <= count
            and receipt["old_provider_acquisitions"] == 0
            and receipt["fresh_provider_metadata_request_count"] == 0,
            "Download accounting exceeds the exact single-intake scope")
    CURRENT_ACQUISITIONS = count


def preserve_compiler_observations():
    # These small raw streams survive even when later archive hashing exhausts its bound.
    for phase in ("before-acquisition", "before-installation", "after-native"):
        for extension in (".stdout", ".stderr", ".json"):
            copy_small(TMP, RUNTIME + "-compiler-" + phase + extension)


def preserve_archive():
    global ARCHIVE_COMPLETE
    archive = TMP / CARRIER["runtime"]["zip_name"]
    partial = archive.with_name(archive.name + ".partial")
    def link_before_hash(source, diagnostic_name):
        before = source.lstat()
        require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
                and before.st_size <= CARRIER["parent"]["artifact"]["bytes"],
                "Invalid owned archive diagnostic")
        target = output_path(diagnostic_name)
        os.link(source, target, follow_symlinks=False)
        linked = target.lstat()
        if not stat.S_ISREG(linked.st_mode) or (linked.st_dev, linked.st_ino) != (before.st_dev, before.st_ino):
            target.unlink()
            raise RuntimeError("Original diagnostic hardlink is redirected")
        # Custody is established before any bounded full-file hash can fail.
        UNVERIFIED[diagnostic_name] = {
            "status": "UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY",
            "bytes": linked.st_size, "original_source_name": source.name,
            "measured_sha256": None, "expected_original_archive": CARRIER["parent"]["artifact"],
            "acceptance_claimed": False,
        }
        return target
    def promote(target, diagnostic_name, identity, complete):
        if complete:
            destination = output_path("original/original255.zip")
            prior = target.stat()
            target.rename(destination)
            require((destination.stat().st_dev, destination.stat().st_ino) ==
                    (prior.st_dev, prior.st_ino), "Promoted original changed inode")
            FILES["original/original255.zip"] = identity
        else:
            FILES[diagnostic_name] = identity
        UNVERIFIED.pop(diagnostic_name)
    if archive.exists():
        name = "diagnostics/original255-retained-unverified.zip"
        target = link_before_hash(archive, name)
        identity = g.carrier_archive_identity(target, remaining)
        promote(target, name, identity, True)
        ARCHIVE_COMPLETE = True
    elif archive.is_symlink():
        raise RuntimeError("Original ZIP path is redirected")
    elif partial.exists():
        name = "diagnostics/original255-incomplete.zip.partial"
        target = link_before_hash(partial, name)
        before = target.stat()
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
        size = 0
        fd = os.open(target, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            require(c._stable(os.fstat(fd)) == c._stable(before), "Partial diagnostic changed before open")
            with os.fdopen(fd, "rb", closefd=False) as stream:
                while True:
                    remaining()
                    block = stream.read(1024 * 1024)
                    if not block:
                        break
                    size += len(block)
                    sha.update(block)
                    git.update(block)
            require(c._stable(os.fstat(fd)) == c._stable(before), "Partial diagnostic changed while reading")
        finally:
            os.close(fd)
        require(c._stable(before) == c._stable(target.stat()) and size == before.st_size,
                "Partial diagnostic changed")
        identity = {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
        complete = size == CARRIER["parent"]["artifact"]["bytes"] and sha.hexdigest() == CARRIER["parent"]["artifact"]["sha256"]
        promote(target, name, identity, complete)
        ARCHIVE_COMPLETE = complete
        if not complete:
            MISSING.append("original/original255.zip")
    else:
        MISSING.append("original/original255.zip")


def preserve_selected():
    view = TMP / SPEC["runtime"]["view_name"]
    wanted = {r["capsule_path"] for r in SPEC["minimum_raw_members"]}
    if not view.exists():
        require(not view.is_symlink(), "Selected view is redirected")
        MISSING.extend("selected-foundation/" + name for name in sorted(wanted))
        return
    require(view.is_dir() and not view.is_symlink(), "Selected view is not a real directory")
    actual = set()
    total = 0
    for path in view.rglob("*"):
        remaining()
        require(not path.is_symlink(), "Symlink in selected original diagnostics")
        if path.is_file():
            name = path.relative_to(view).as_posix()
            require(name in wanted, "Unrecognized selected-view file")
            total += path.stat().st_size
            require(total <= 64 * 1024 * 1024, "Selected diagnostics exceed64MiB")
            actual.add(name)
        else:
            require(path.is_dir(), "Special file in selected original diagnostics")
    for name in sorted(wanted):
        copy_small(view, name, "selected-foundation/" + name)
    require(actual <= wanted, "Selected original view escaped its exact15-member scope")


def preserve_current():
    manifest_raw = c.regular_bytes(HERE, "candidate-inputs.json")
    manifest = c.parse_json(manifest_raw, "Current native2 collection manifest")
    names = {
        PACKET + "/candidate-inputs.json", PACKET + "/restore_inputs.py", PACKET + "/Registry.json",
        PACKET + "/workflow.yml", t.APPLICATION_WORKFLOW,
        "lean/registry.json", "lean/registry.d/" + t.APPLICATION_PROJECT + ".json",
        ".github/workflows/verify.yml", "AGENTS.md",
    }
    names.update(PACKET + "/" + name for name in manifest["helper_blobs"])
    names.update(t.CONTROLS)
    for module in [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]:
        names.add(c.source_path(module))
        names.update(c.build_paths(module))
    names.add(t.LEDGER)
    names.update(row["path"] for row in t.APPLICATION_SOURCE_INPUTS)
    names.update(row["path"] for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS)
    for name in list(names):
        parent = Path(name).parent
        while parent != Path("."):
            instruction = (parent / "AGENTS.md").as_posix()
            if (ROOT / instruction).exists():
                names.add(instruction)
            parent = parent.parent
    for name in sorted(names):
        copy_small(ROOT, name)
    copy_small(TMP, CARRIER["runtime"]["binding_name"])
    suffixes = [
        "-selected-inputs.json", "-preparation.json", "-intake.json",
        "-verification.json", "-verification.log", "-full-imported-audits.json",
        "-after.json", "-acceptance.json", "-check-failure.json",
    ]
    for suffix in suffixes:
        copy_small(TMP, RUNTIME + suffix, required=suffix != "-check-failure.json")
    work = TMP / (RUNTIME + "-full-imported-audits")
    if work.exists():
        require(work.is_dir() and not work.is_symlink(), "Imported work is redirected")
        wanted = {name for i in range(2) for name in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")}
        require(all(path.name in wanted and path.is_file() and not path.is_symlink()
                    for path in work.iterdir()), "Unexpected imported output file")
        for path in sorted(work.iterdir()):
            copy_small(work, path.name, RUNTIME + "-full-imported-audits/" + path.name)


def main():
    # Preserve the small raw counter first; unread accounting remains explicitly unknown.
    for label, action in (("acquisition_accounting", preserve_acquisition_accounting),
                          ("raw_compiler_observations", preserve_compiler_observations),
                          ("whole_original_archive", preserve_archive),
                          ("selected_raw_authorities", preserve_selected),
                          ("current_source_and_receipts", preserve_current)):
        try:
            action()
        except BaseException as error:
            ERRORS.append({"stage": label, "type": type(error).__name__, "message": str(error)})
    binding = {
        "schema": "p196-native2-complete-original255-retained251-and-current-evidence-v1",
        "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "files": dict(sorted(FILES.items())), "copied_files": len(FILES),
        "unverified_diagnostic_files": dict(sorted(UNVERIFIED.items())),
        "unverified_diagnostic_count": len(UNVERIFIED),
        "missing": sorted(set(MISSING)), "custody_errors": ERRORS,
        "original255_complete_zip_retained": ARCHIVE_COMPLETE,
        "all_nested_originals_retained_inside_unchanged_zip": ARCHIVE_COMPLETE,
        "original255_artifact": CARRIER["parent"]["artifact"],
        "retained_original251_artifact": SPEC["parent"]["artifact"],
        "retained_original251_member_in_outer": CARRIER["original251"]["member"],
        "preserved_original_zip": "original/original255.zip" if ARCHIVE_COMPLETE else None,
        "selected_original239_view": "selected-foundation/",
        "selected_evidence_source_prefix": SPEC["original239_prefix"],
        "selected_evidence_archive_chain": ["original/original255.zip", "original/original251.zip"],
        "old_original_provider_acquisitions": 0, "original251_provider_acquisitions": 0,
        "current_parent_acquisitions": CURRENT_ACQUISITIONS,
        "current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None,
        "current_parent_acquisition_upper_bound": 1, "separate_capsule_acquisitions": 0,
        "retained_products": 7, "fresh_products": 14, "final_products_if_native_succeeds": 21,
        "native_acceptance_claimed_by_collector": False,
        "raw_json_reserialized": False,
    }
    raw = (json.dumps(binding, indent=2, sort_keys=True) + "\n").encode("utf-8")
    require(len(raw) <= 4 * 1024 * 1024, "Evidence binding exceeds4MiB")
    (OUTPUT / "artifact-bindings.json").write_bytes(raw)
    actual = {path.relative_to(OUTPUT).as_posix() for path in OUTPUT.rglob("*") if path.is_file()}
    require(all(not path.is_symlink() for path in OUTPUT.rglob("*"))
            and not set(FILES) & set(UNVERIFIED)
            and actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"},
            "Evidence output contains an unbound or missing file")
    print(json.dumps({"copied_files": len(FILES), "missing": binding["missing"],
                      "custody_errors": ERRORS, "original255_complete_zip_retained": ARCHIVE_COMPLETE,
                      "unverified_diagnostic_files": UNVERIFIED,
                      "current_parent_acquisitions": CURRENT_ACQUISITIONS,
                      "current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None,
                      "binding": c.record(raw), "acceptance_claimed": False}, sort_keys=True))
    if ERRORS:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
