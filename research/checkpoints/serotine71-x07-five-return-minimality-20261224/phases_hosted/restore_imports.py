"""Restore the exact sixteen accepted imports without invoking Lean or a checker."""
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha256(Path(path).read_bytes())


def safe_relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == name,
            "Unsafe archive path: " + name)
    return path


def read_member(archive, name, expected_sha=None, expected_bytes=None):
    safe_relative(name)
    matches = [item for item in archive.infolist() if item.filename == name]
    require(len(matches) == 1, "Missing or duplicate selected archive member: " + name)
    info = matches[0]
    require(not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16),
            "Selected archive member is not a regular file: " + name)
    data = archive.read(info)
    if expected_sha is not None:
        require(sha256(data) == expected_sha, "Selected member SHA mismatch: " + name)
    if expected_bytes is not None:
        require(len(data) == expected_bytes, "Selected member size mismatch: " + name)
    return data


def pinned_archive(archive_root, spec):
    path = archive_root / safe_relative(spec["archive_filename"])
    require(path.is_file() and path.stat().st_size == spec["archive_bytes"],
            "Accepted archive size mismatch: " + str(path))
    require(digest(path) == spec["archive_sha256"],
            "Accepted archive SHA mismatch: " + str(path))
    return zipfile.ZipFile(path)


def module_relative(module, suffix):
    require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None,
            "Unexpected module name: " + module)
    return Path(module.replace(".", "/") + suffix)


def preserve(root, relative, data):
    path = root / safe_relative(str(relative))
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists(), "Refusing to overwrite retained import evidence: " + str(path))
    path.write_bytes(data)
    return path


def project_imports(source):
    imports = []
    for tail in re.findall(r"(?m)^\s*import\s+([^\n]+)$", source.decode()):
        imports.extend(name for name in tail.split("--", 1)[0].split() if name.startswith("P196."))
    return imports


def restore_accepted_imports(packet, archive_root, import_root, evidence_root):
    """Return a snapshot of imported object bytes; all provenance goes into evidence_root."""
    manifest_bytes = (packet / "accepted_imports.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    require(manifest["schema"] == "p196-r71-exact-accepted-imports-v1", "Import manifest schema mismatch")
    require(manifest["total_module_count"] == 16, "Expected exactly sixteen accepted imports")
    require(manifest["new_module"] == "P196.X07FiveReturnMinimality.Phases", "Unexpected new target")
    donor = manifest["donor15"]
    old_bytes = (packet / donor["manifest_filename"]).read_bytes()
    require(sha256(old_bytes) == donor["manifest_sha256"], "Original import manifest SHA mismatch")
    git_blob = hashlib.sha1(b"blob " + str(len(old_bytes)).encode() + b"\0" + old_bytes).hexdigest()
    require(git_blob == donor["manifest_git_blob"], "Original import manifest Git blob mismatch")
    old = json.loads(old_bytes)
    require(old["artifact_id"] == donor["artifact_id"] and old["artifact_size"] == donor["archive_bytes"]
            and old["artifact_sha256"] == donor["archive_sha256"], "Donor archive identities disagree")
    require(old["module_count"] == donor["module_count"] == len(old["modules"]) == 15,
            "Expected exactly fifteen donor modules")
    require(old["toolchain"] == manifest["toolchain"] == "leanprover/lean4:v4.19.0",
            "Donor toolchain mismatch")
    require(old["checker_source_commit"] == manifest["checker_source_commit"], "Donor checker mismatch")
    modules = {row["module"] for row in old["modules"]}
    require(len(modules) == 15, "Duplicate donor module")
    require({"P196.X07FiveReturn.Basic", "P196.X07GuardBridge.Guard"} <= modules,
            "Required accepted roots absent")
    for row in old["modules"]:
        require(set(row["imports"]) <= modules, "Donor project-import closure is incomplete")
    scalar = manifest["scalar"]
    require(scalar["module"] == "P196.X07FiveReturnMinimality.Scalar" and scalar["module"] not in modules,
            "Scalar import identity mismatch")
    modules.add(scalar["module"])
    require(set(project_imports((packet / "Phases.lean.txt").read_bytes())) ==
            {"P196.X07FiveReturnMinimality.Scalar", "P196.X07FiveReturn.Basic", "P196.X07GuardBridge.Guard"},
            "New source direct imports changed")
    receipt_bytes = (packet / manifest["preserved_receipts_filename"]).read_bytes()
    require(sha256(receipt_bytes) == manifest["preserved_receipts_sha256"], "Preserved receipts SHA mismatch")
    frozen = json.loads(receipt_bytes)
    import_root.mkdir(parents=True, exist_ok=False)
    evidence_root.mkdir(parents=True, exist_ok=False)
    preserve(evidence_root, "accepted_imports.json", manifest_bytes)
    preserve(evidence_root, donor["manifest_filename"], old_bytes)
    preserve(evidence_root, manifest["preserved_receipts_filename"], receipt_bytes)
    state = {"status": "running", "scope": "Exact accepted import reuse; no old native process",
             "module_count": 16, "modules": [], "native_processes_started": 0}
    snapshot = {}

    def save():
        (evidence_root / "intake.json").write_text(json.dumps(state, indent=2) + "\n")

    def install(module, data, expected_sha):
        require(sha256(data) == expected_sha, "Object changed before installation: " + module)
        relative = module_relative(module, ".olean")
        path = preserve(import_root, relative, data)
        path.chmod(0o444)
        snapshot[relative.as_posix()] = expected_sha

    save()
    try:
        with pinned_archive(archive_root, donor) as archive:
            runtime_bytes = read_member(archive, donor["runtime_receipt_archive_path"], donor["runtime_receipt_sha256"])
            runtime = json.loads(runtime_bytes)
            require(runtime["lean_binary"]["sha256"] == manifest["compiler_sha256"], "Donor compiler mismatch")
            require(runtime["checker_binary"]["sha256"] == manifest["checker_binary_sha256"], "Donor checker binary mismatch")
            require(runtime["checker_source_commit"] == manifest["checker_source_commit"], "Donor checker source mismatch")
            require(runtime["install_provenance"]["release_tag"] == "v4.19.0", "Donor release mismatch")
            preserve(evidence_root, "donor-runtime-receipt.json", runtime_bytes)
            for row in old["modules"]:
                module = row["module"]
                values = {kind: read_member(archive, row[kind + "_archive_path"], row[kind + "_sha256"])
                          for kind in ("source", "object", "trace", "receipt")}
                receipt = json.loads(values["receipt"])
                require(receipt == frozen["donor15_receipts"][module], "Preserved receipt differs: " + module)
                require(receipt["module"] == module and receipt["status"] == "FRESH_OBJECT_OFFICIALLY_REPLAYED",
                        "Donor receipt is not fresh official acceptance: " + module)
                for kind in ("source", "object", "trace"):
                    require(receipt[kind + "_sha256"] == row[kind + "_sha256"], "Receipt identity mismatch: " + module)
                require(receipt["checker_source_commit"] == manifest["checker_source_commit"]
                        and receipt["checker_binary_sha256"] == manifest["checker_binary_sha256"],
                        "Receipt checker mismatch: " + module)
                fresh_key = sha256(manifest["toolchain"].encode() + values["object"] + values["trace"])
                require(fresh_key == row["accepted_kernel_key"] == receipt["fresh_kernel_key"],
                        "Fresh object acceptance key mismatch: " + module)
                require(set(project_imports(values["source"])) == set(row["imports"]),
                        "Accepted source import closure changed: " + module)
                replay = receipt["replay"]
                require(replay["status"] == "PASSED" and type(replay["returncode"]) is int
                        and replay["returncode"] == 0 and replay["timed_out"] is False
                        and replay["interrupted"] is False and replay["stage"] == "official_replay:" + module
                        and replay["command"][-1] == module, "Original replay did not pass: " + module)
                log = read_member(archive, replay["log"], replay["log_sha256"], replay["log_bytes"])
                require(log == ("replaying " + module + "\n").encode(), "Unexpected original replay log: " + module)
                preserve(evidence_root, module_relative(module, ".lean"), values["source"])
                preserve(evidence_root, module_relative(module, ".trace"), values["trace"])
                preserve(evidence_root, Path("receipts") / (module + ".json"), values["receipt"])
                preserve(evidence_root, Path("logs") / (module + ".replay.log"), log)
                install(module, values["object"], row["object_sha256"])
                state["modules"].append({"module": module, "source_sha256": row["source_sha256"],
                                         "object_sha256": row["object_sha256"], "trace_sha256": row["trace_sha256"],
                                         "receipt_sha256": row["receipt_sha256"], "fresh_kernel_key": fresh_key,
                                         "original_replay_log_sha256": replay["log_sha256"]})
                save()
        with pinned_archive(archive_root, scalar) as outer:
            inner_bytes = read_member(outer, scalar["inner_archive_member"], scalar["inner_archive_sha256"], scalar["inner_archive_bytes"])
            with zipfile.ZipFile(io.BytesIO(inner_bytes)) as inner:
                def scalar_member(name, expected_sha=None, expected_bytes=None):
                    data = read_member(outer, name, expected_sha, expected_bytes)
                    require(read_member(inner, name) == data, "Scalar outer/inner evidence mismatch: " + name)
                    return data

                source = scalar_member(scalar["source_archive_path"], scalar["source_sha256"])
                obj = scalar_member(scalar["object_archive_path"], scalar["object_sha256"], scalar["object_bytes"])
                receipt_raw = scalar_member(scalar["receipt_archive_path"], scalar["receipt_sha256"])
                receipt = json.loads(receipt_raw)
                require(receipt == frozen["scalar_receipt"], "Preserved Scalar receipt differs")
                require(receipt["status"] == "passed" and receipt["module"] == scalar["module"]
                        and receipt["source_commit"] == scalar["source_commit"]
                        and receipt["object_sha256"] == scalar["object_sha256"], "Scalar acceptance identity mismatch")
                require(receipt["checker_binary_sha256"] == manifest["checker_binary_sha256"], "Scalar checker mismatch")
                for key in ("compiler_sha256", "libleanshared_sha256", "checker_source_commit"):
                    require(receipt["pins"][key] == manifest[key], "Scalar runtime pin mismatch: " + key)
                expected_axioms = {"X07FiveReturnMinimality." + name: ["propext", "Quot.sound"] for name in
                                   ("small_multiplier_exclusion", "no_larger_guard_for_small_multiplier")}
                require(receipt["endpoint_axioms"] == expected_axioms, "Scalar actual axiom audit changed")
                require(receipt["native_processes_started"] == 3 and [x["stage"] for x in receipt["stages"]] ==
                        ["compile", "official_replay", "imported_audit"], "Scalar accepted stage list mismatch")
                for stage in receipt["stages"]:
                    require(stage["status"] == "passed" and type(stage["returncode"]) is int and stage["returncode"] == 0,
                            "Scalar accepted stage failed: " + stage["stage"])
                    log = scalar_member("r71-proof/evidence/" + stage["log"], stage["log_sha256"])
                    preserve(evidence_root, Path("scalar") / stage["log"], log)
                require(receipt["stages"][1]["command"][-1] == scalar["module"], "Scalar replay target mismatch")
                require(project_imports(source) == [], "Scalar project imports changed")
                audit = scalar_member("r71-proof/lean/ExplicitTypes.lean", scalar["audit_sha256"])
                controller = scalar_member("r71-bootstrap/run_gate.py", scalar["controller_sha256"])
                scalar_pins = scalar_member("r71-bootstrap/gate_pins.json", scalar["pins_sha256"])
                require(json.loads(scalar_pins) == receipt["pins"], "Scalar receipt/pin mismatch")
                preserve(evidence_root, module_relative(scalar["module"], ".lean"), source)
                preserve(evidence_root, "scalar/receipt.json", receipt_raw)
                preserve(evidence_root, "scalar/ExplicitTypes.lean.txt", audit)
                preserve(evidence_root, "scalar/run_gate.py.txt", controller)
                preserve(evidence_root, "scalar/gate_pins.json", scalar_pins)
                install(scalar["module"], obj, scalar["object_sha256"])
                state["modules"].append({"module": scalar["module"], "source_sha256": scalar["source_sha256"],
                                         "object_sha256": scalar["object_sha256"], "receipt_sha256": scalar["receipt_sha256"],
                                         "original_run_id": scalar["run_id"], "original_inner_zip_sha256": scalar["inner_archive_sha256"]})
        require(len(snapshot) == 16, "Accepted import installation count mismatch")
        state["status"] = "passed"
        save()
        return snapshot
    except Exception as exc:
        state["status"] = "failed"
        state["failure"] = str(exc)
        save()
        raise


def verify_unchanged(import_root, snapshot):
    actual_paths = {p.relative_to(import_root).as_posix() for p in import_root.rglob("*.olean")}
    rows = []
    for relative, expected in sorted(snapshot.items()):
        path = import_root / relative
        actual = digest(path) if path.is_file() and not path.is_symlink() else None
        rows.append({"path": relative, "expected_sha256": expected, "actual_sha256": actual,
                     "unchanged": actual == expected})
    return {"status": "passed" if actual_paths == set(snapshot) and all(row["unchanged"] for row in rows) else "failed",
            "expected_module_count": 16, "actual_module_count": len(actual_paths),
            "unexpected_object_paths": sorted(actual_paths - set(snapshot)), "objects": rows}
