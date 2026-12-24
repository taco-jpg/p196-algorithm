"""Restore the exact forty-six accepted Main imports without invoking Lean or a checker."""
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
    preflight_packet(packet)
    manifest_bytes = (packet / "accepted_imports.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    require(manifest["schema"] == "p196-r71-exact-accepted-imports-v1", "Import manifest schema mismatch")
    require(manifest["total_module_count"] == 46, "Expected exactly forty-six accepted imports")
    require(manifest["new_module"] == "P196.X07FiveReturnMinimality.Complete", "Unexpected new target")
    donor = manifest["donor38"]
    old_bytes = (packet / donor["manifest_filename"]).read_bytes()
    require(sha256(old_bytes) == donor["manifest_sha256"], "Original import manifest SHA mismatch")
    git_blob = hashlib.sha1(b"blob " + str(len(old_bytes)).encode() + b"\0" + old_bytes).hexdigest()
    require(git_blob == donor["manifest_git_blob"], "Original import manifest Git blob mismatch")
    old = json.loads(old_bytes)
    require(old["artifact_id"] == donor["artifact_id"] and old["artifact_size"] == donor["archive_bytes"]
            and old["artifact_sha256"] == donor["archive_sha256"], "Donor archive identities disagree")
    require(old["module_count"] == donor["module_count"] == len(old["modules"]) == 38,
            "Expected exactly thirty-eight donor modules")
    require(old["toolchain"] == manifest["toolchain"] == "leanprover/lean4:v4.19.0",
            "Donor toolchain mismatch")
    require(old["checker_source_commit"] == manifest["checker_source_commit"], "Donor checker mismatch")
    modules = {row["module"] for row in old["modules"]}
    require(len(modules) == 38, "Duplicate donor module")
    require({"P196.X07FiveReturn.Basic", "P196.X07GuardBridge.Guard"} <= modules,
            "Required accepted roots absent")
    for row in old["modules"]:
        require(set(row["imports"]) <= modules, "Donor project-import closure is incomplete")
    scalar = manifest["scalar"]
    require(scalar["module"] == "P196.X07FiveReturnMinimality.Scalar" and scalar["module"] not in modules,
            "Scalar import identity mismatch")
    modules.add(scalar["module"])
    require(set(project_imports((packet / "Complete.lean.txt").read_bytes())) ==
            {"P196.X07FiveReturnMinimality.Main"},
            "New Complete source direct imports changed")
    receipt_bytes = (packet / manifest["preserved_receipts_filename"]).read_bytes()
    require(sha256(receipt_bytes) == manifest["preserved_receipts_sha256"], "Preserved receipts SHA mismatch")
    frozen = json.loads(receipt_bytes)
    import_root.mkdir(parents=True, exist_ok=False)
    evidence_root.mkdir(parents=True, exist_ok=False)
    preserve(evidence_root, "accepted_imports.json", manifest_bytes)
    preserve(evidence_root, donor["manifest_filename"], old_bytes)
    preserve(evidence_root, manifest["preserved_receipts_filename"], receipt_bytes)
    state = {"status": "running", "scope": "Exact accepted import reuse; no old native process",
             "module_count": 46, "modules": [], "native_processes_started": 0}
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
                values = {kind: read_member(archive, row[kind + "_archive_path"], row[kind + "_sha256"], row[kind + "_bytes"])
                          for kind in ("source", "object", "trace", "receipt")}
                require(hashlib.sha1(b"blob " + str(len(values["source"])).encode() + b"\0" + values["source"]).hexdigest()
                        == row["source_git_blob"], "Donor source Git blob changed: " + module)
                receipt = json.loads(values["receipt"])
                if module in frozen["donor15_receipts"]:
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
        restore_fullgauge(packet, archive_root, evidence_root, manifest, install, state, save)
        for group in ("scalar", "phases", "main"):
            spec = manifest[group]
            with pinned_archive(archive_root, spec) as outer:
                inner_bytes = read_member(outer, spec["inner_archive_member"], spec["inner_archive_sha256"], spec["inner_archive_bytes"])
                with zipfile.ZipFile(io.BytesIO(inner_bytes)) as inner:
                    if group == "main":
                        require(outer.namelist() == [spec["inner_archive_member"]],
                                "Accepted Main outer archive must contain only its original inner ZIP")
                    def standalone_member(name, expected_sha=None, expected_bytes=None):
                        if group == "main":
                            return read_member(inner, name, expected_sha, expected_bytes)
                        data = read_member(outer, name, expected_sha, expected_bytes)
                        require(read_member(inner, name) == data, group + " outer/inner evidence mismatch: " + name)
                        return data

                    source = standalone_member(spec["source_archive_path"], spec["source_sha256"])
                    obj = standalone_member(spec["object_archive_path"], spec["object_sha256"], spec["object_bytes"])
                    receipt_raw = standalone_member(spec["receipt_archive_path"], spec["receipt_sha256"])
                    receipt = json.loads(receipt_raw)
                    require(receipt == frozen[group + "_receipt"], group + " preserved receipt differs")
                    require(receipt["status"] == "passed" and receipt["module"] == spec["module"]
                            and receipt["source_commit"] == spec["source_commit"]
                            and receipt["object_sha256"] == spec["object_sha256"], group + " acceptance identity mismatch")
                    require(receipt["checker_binary_sha256"] == manifest["checker_binary_sha256"], group + " checker mismatch")
                    for key in ("compiler_sha256", "libleanshared_sha256", "checker_source_commit"):
                        require(receipt["pins"][key] == manifest[key], group + " runtime pin mismatch: " + key)
                    expected_axioms = spec["endpoint_axioms"]
                    require(receipt["endpoint_axioms"] == expected_axioms, group + " actual axiom audit changed")
                    require(receipt["native_processes_started"] == 3 and [x["stage"] for x in receipt["stages"]] ==
                            ["compile", "official_replay", "imported_audit"], group + " accepted stage list mismatch")
                    for stage in receipt["stages"]:
                        require(stage["status"] == "passed" and type(stage["returncode"]) is int and stage["returncode"] == 0,
                                group + " accepted stage failed: " + stage["stage"])
                        log = standalone_member("r71-proof/evidence/" + stage["log"], stage["log_sha256"])
                        if stage["stage"] == "imported_audit":
                            verify_original_axioms(log.decode(), expected_axioms)
                        preserve(evidence_root, Path(group) / stage["log"], log)
                    require(receipt["stages"][1]["command"][-1] == spec["module"], group + " replay target mismatch")
                    require(set(project_imports(source)) == set(spec["imports"]), group + " project imports changed")
                    audit = standalone_member("r71-proof/lean/ExplicitTypes.lean", spec["audit_sha256"])
                    controller = standalone_member("r71-bootstrap/run_gate.py", spec["controller_sha256"])
                    prior_pins = standalone_member("r71-bootstrap/gate_pins.json", spec["pins_sha256"])
                    require(json.loads(prior_pins) == receipt["pins"], group + " receipt/pin mismatch")
                    if group == "phases":
                        verify_phases_prior_imports(receipt, accepted_bindings(packet, manifest))
                    if group == "main":
                        verify_main_prior_imports(receipt, accepted_bindings(packet, manifest))
                    require(receipt["pins"]["files"][group.capitalize() + ".lean.txt"] == spec["source_sha256"],
                            group + " original source pin differs")
                    preserve(evidence_root, module_relative(spec["module"], ".lean"), source)
                    preserve(evidence_root, group + "/receipt.json", receipt_raw)
                    preserve(evidence_root, group + "/ExplicitTypes.lean.txt", audit)
                    preserve(evidence_root, group + "/run_gate.py.txt", controller)
                    preserve(evidence_root, group + "/gate_pins.json", prior_pins)
                    install(spec["module"], obj, spec["object_sha256"])
                    state["modules"].append({"module": spec["module"], "source_sha256": spec["source_sha256"],
                                             "object_sha256": spec["object_sha256"], "receipt_sha256": spec["receipt_sha256"],
                                             "original_run_id": spec["run_id"], "original_inner_zip_sha256": spec["inner_archive_sha256"]})
        require(len(snapshot) == 46, "Accepted import installation count mismatch")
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
            "expected_module_count": 46, "actual_module_count": len(actual_paths),
            "unexpected_object_paths": sorted(actual_paths - set(snapshot)), "objects": rows}


def restore_fullgauge(packet, archive_root, evidence_root, manifest, install, state, save):
    spec = manifest["fullgauge5"]
    binding_bytes = (packet / spec["manifest_filename"]).read_bytes()
    receipt_bytes = (packet / spec["receipts_filename"]).read_bytes()
    binding = json.loads(binding_bytes)
    frozen = json.loads(receipt_bytes)["receipt_text_by_module"]
    preserve(evidence_root, spec["manifest_filename"], binding_bytes)
    preserve(evidence_root, spec["receipts_filename"], receipt_bytes)
    require(binding["artifact_id"] == spec["artifact_id"] and binding["artifact_bytes"] == spec["archive_bytes"]
            and binding["artifact_sha256"] == spec["archive_sha256"], "FullGauge transport identities disagree")
    with pinned_archive(archive_root, spec) as archive:
        report_spec = binding["canonical_report"]
        raw = read_member(archive, report_spec["archive_path"], report_spec["sha256"], report_spec["bytes"])
        report = json.loads(raw)
        require(report["status"] == "passed", "FullGauge canonical report did not pass")
        for phase in ("build", "kernel_replay", "axioms", "rules"):
            require(report["phases"][phase]["status"] == "passed", "FullGauge canonical phase failed: " + phase)
        kernel = report["phases"]["kernel_replay"]
        expected = report_spec["phases"]["kernel_replay"]
        for key in ("accepted_module_keys", "accepted_unchanged_count", "requested_replay_count", "module_count"):
            require(kernel[key] == expected[key], "FullGauge actual acceptance report differs: " + key)
        require(not kernel["errors"] and report["phases"]["build"]["returncode"] == 0
                and report["phases"]["axioms"]["endpoint_entries_checked"] == 36
                and not report["phases"]["axioms"]["errors"], "FullGauge original canonical gate failed")
        preserve(evidence_root, "fullgauge/canonical-verification.json", raw)
        for name in spec["selected_modules"]:
            row = binding["modules"][name]
            require(row["module"] == name and row["status"] == "ACCEPTED_LOCAL_OBJECT_REUSED"
                    and row["transport_artifact_id"] == spec["artifact_id"]
                    and row["transport_artifact_sha256"] == spec["archive_sha256"], "FullGauge binding differs: " + name)
            values = {kind: read_member(archive, row[kind]["archive_path"], row[kind]["sha256"], row[kind]["bytes"])
                      for kind in ("source", "object", "trace")}
            raw_receipt = frozen[name].encode()
            require(len(raw_receipt) == row["receipt"]["bytes"] and sha256(raw_receipt) == row["receipt"]["sha256"],
                    "FullGauge original raw receipt differs: " + name)
            receipt = json.loads(raw_receipt)
            require(receipt["module"] == name and receipt["toolchain"] == manifest["toolchain"]
                    and receipt["source_commit"] == row["receipt"]["original_source_commit"]
                    and receipt["run_id"] == row["receipt"]["original_acceptance_run_id"]
                    and receipt["artifact_id"] == row["receipt"]["original_acceptance_artifact_id"],
                    "FullGauge original acceptance identity differs: " + name)
            require(receipt["status"] in {"LEAN_COMPILED_OFFICIAL_KERNEL_REPLAYED_IMPORTED_AXIOMS_AUDITED",
                                           "COMPILED_OFFICIALLY_REPLAYED_IMPORTED_AXIOMS_AUDITED"},
                    "FullGauge receipt is not actual acceptance: " + name)
            require(receipt["source_sha256"] == row["source"]["sha256"]
                    and receipt["olean_sha256"] == row["object"]["sha256"]
                    and receipt["trace_sha256"] == row["trace"]["sha256"], "FullGauge source/object/trace receipt differs")
            key = sha256(manifest["toolchain"].encode() + values["object"] + values["trace"])
            require(key == row["accepted_kernel_key"] == receipt["accepted_key"] == kernel["accepted_module_keys"][name],
                    "FullGauge actual object acceptance key differs: " + name)
            require(hashlib.sha1(b"blob " + str(len(values["source"])).encode() + b"\0" + values["source"]).hexdigest()
                    == row["source"]["git_blob"], "FullGauge source Git blob differs")
            require(set(project_imports(values["source"])) == set(row["imports"]), "FullGauge source imports differ")
            require(receipt["audited_endpoints"] == row["audited_endpoints"]
                    and all(set(ax) <= {"propext", "Classical.choice", "Quot.sound"}
                            for ax in receipt["audited_endpoints"].values()), "FullGauge audited axioms differ")
            preserve(evidence_root, module_relative(name, ".lean"), values["source"])
            preserve(evidence_root, module_relative(name, ".trace"), values["trace"])
            preserve(evidence_root, "receipts/" + name + ".json", raw_receipt)
            install(name, values["object"], row["object"]["sha256"])
            state["modules"].append({"module": name, "source_sha256": row["source"]["sha256"],
                                     "object_sha256": row["object"]["sha256"], "trace_sha256": row["trace"]["sha256"],
                                     "receipt_sha256": row["receipt"]["sha256"], "accepted_kernel_key": key,
                                     "original_run_id": receipt["run_id"], "acceptance_origin": row["acceptance_origin"],
                                     "transport_report_sha256": report_spec["sha256"]})
            save()


def verify_original_axioms(text, expected):
    found = {}
    for name in expected:
        pattern = re.escape("'" + name + "'") + r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, text))
        require(len(matches) == 1, "Original imported axiom report is missing/duplicated: " + name)
        values = [a.strip() for a in (matches[0].group(1) or "").split(",") if a.strip()]
        require(set(values) <= {"propext", "Classical.choice", "Quot.sound"}, "Forbidden original axiom")
        found[name] = values
    require(found == expected, "Original imported axiom log differs from actual receipt")


def verify_phases_prior_imports(receipt, bound):
    post = receipt["accepted_import_postcheck"]
    links = receipt["accepted_import_link_postcheck"]
    snapshot = receipt["accepted_import_snapshot"]
    require(post["status"] == links["status"] == "passed"
            and post["expected_module_count"] == post["actual_module_count"] == 16
            and links["expected_link_count"] == links["actual_link_count"] == 16
            and links["fresh_regular_object_count"] == 1
            and not links["unexpected_entries"] and not post["unexpected_object_paths"],
            "Accepted Phases import postcheck differs")
    require(len(snapshot) == len(post["objects"]) == len(links["links"]) == 16
            and {row["path"] for row in post["objects"]} == set(snapshot)
            and {row["path"] for row in links["links"]} == set(snapshot), "Accepted Phases prior import set differs")
    for row in post["objects"]:
        name = row["path"][:-6].replace("/", ".")
        require(name in bound and row["unchanged"] is True and row["expected_sha256"] == row["actual_sha256"]
                == snapshot[row["path"]] == bound[name]["object_sha256"], "Accepted Phases object dependency differs")
    for row in links["links"]:
        name = row["path"][:-6].replace("/", ".")
        require(row["unchanged"] is True and row["object_sha256"] == row["actual_object_sha256"]
                == bound[name]["object_sha256"] and row["source_sha256"] == row["actual_source_sha256"]
                == bound[name]["source_sha256"], "Accepted Phases source dependency differs")


def verify_main_prior_imports(receipt, bound):
    post = receipt["accepted_import_postcheck"]
    links = receipt["accepted_import_link_postcheck"]
    snapshot = receipt["accepted_import_snapshot"]
    require(post["status"] == links["status"] == "passed"
            and post["expected_module_count"] == post["actual_module_count"] == 45
            and links["expected_link_count"] == links["actual_link_count"] == 45
            and links["fresh_regular_object_count"] == 1
            and not links["unexpected_entries"] and not post["unexpected_object_paths"],
            "Accepted Main import postcheck differs")
    require(len(snapshot) == len(post["objects"]) == len(links["links"]) == 45
            and {row["path"] for row in post["objects"]} == set(snapshot)
            and {row["path"] for row in links["links"]} == set(snapshot), "Accepted Main prior import set differs")
    expected_names = set(bound) - {"P196.X07FiveReturnMinimality.Main"}
    require({path[:-6].replace("/", ".") for path in snapshot} == expected_names,
            "Accepted Main must bind the exact original45-source closure")
    require(links["fresh_object_path"] == "P196/X07FiveReturnMinimality/Main.olean",
            "Accepted Main postcheck names a different fresh object")
    for row in links["links"]:
        require(row["target"] == row["actual_link_target"] == row["resolved_link_target"],
                "Accepted Main original link target mismatch")
    require(all(row["unchanged"] is True and row["expected_sha256"] == row["actual_sha256"]
                for row in links["proof_sources"]), "Accepted Main original proof source changed")
    for row in post["objects"]:
        name = row["path"][:-6].replace("/", ".")
        require(name in bound and row["unchanged"] is True and row["expected_sha256"] == row["actual_sha256"]
                == snapshot[row["path"]] == bound[name]["object_sha256"], "Accepted Main object dependency differs")
    for row in links["links"]:
        name = row["path"][:-6].replace("/", ".")
        require(row["unchanged"] is True and row["object_sha256"] == row["actual_object_sha256"]
                == bound[name]["object_sha256"] and row["source_sha256"] == row["actual_source_sha256"]
                == bound[name]["source_sha256"], "Accepted Main source dependency differs")


def accepted_bindings(packet, manifest):
    old = json.loads((packet / manifest["donor38"]["manifest_filename"]).read_text())
    gauge = json.loads((packet / manifest["fullgauge5"]["manifest_filename"]).read_text())
    rows = {row["module"]: {"imports": row["imports"], "source_sha256": row["source_sha256"],
                             "object_sha256": row["object_sha256"]} for row in old["modules"]}
    for name in manifest["fullgauge5"]["selected_modules"]:
        row = gauge["modules"][name]
        require(name not in rows, "Duplicate FullGauge import")
        rows[name] = {"imports": row["imports"], "source_sha256": row["source"]["sha256"],
                      "object_sha256": row["object"]["sha256"]}
    for group in ("scalar", "phases", "main"):
        row = manifest[group]
        require(row["module"] not in rows, "Duplicate standalone import")
        rows[row["module"]] = {key: row[key] for key in ("imports", "source_sha256", "object_sha256")}
    return rows


def preflight_packet(packet):
    """Fail closed before any runtime/native command unless every binding is complete."""
    pins = json.loads((packet / "gate_pins.json").read_text())
    names = {"Complete.lean.txt", "ExplicitTypes.lean.txt", "run_gate.py", "restore_imports.py",
             "accepted_imports38.json", "accepted_imports.json", "accepted_import_receipts.json",
             "FullGauge_six_exact_bindings.json", "FullGauge_six_original_receipts.json"}
    require(pins["schema"] == "p196-r71-complete-exact-gate-v1"
            and pins["module"] == "P196.X07FiveReturnMinimality.Complete"
            and pins["endpoint_count"] == 2 and pins["accepted_import_count"] == 46,
            "Unexpected Complete gate identity/count")
    require(set(pins["files"]) == names, "Unexpected pinned input set")
    for name in sorted(names):
        path = packet / name
        require(path.is_file() and not path.is_symlink() and digest(path) == pins["files"][name],
                "Missing or changed exact input: " + name)
    manifest = json.loads((packet / "accepted_imports.json").read_text())
    require(manifest["total_module_count"] == 46
            and manifest["new_module"] == "P196.X07FiveReturnMinimality.Complete"
            and manifest["toolchain"] == "leanprover/lean4:v4.19.0", "Unexpected import manifest identity")
    for key in ("compiler_sha256", "libleanshared_sha256", "checker_source_commit", "checker_binary_sha256"):
        require(pins[key] == manifest[key], "Runtime pins disagree: " + key)
    for group in ("donor38", "fullgauge5", "scalar", "phases", "main"):
        spec = manifest[group]
        require(type(spec["artifact_id"]) is int and spec["artifact_id"] > 0
                and type(spec["archive_bytes"]) is int and spec["archive_bytes"] > 0
                and re.fullmatch(r"[0-9a-f]{64}", spec["archive_sha256"] or "") is not None,
                "Unbound accepted artifact: " + group)
        safe_relative(spec["archive_filename"])
        if group in ("donor38", "fullgauge5"):
            data = (packet / spec["manifest_filename"]).read_bytes()
            require(sha256(data) == spec["manifest_sha256"]
                    and hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == spec["manifest_git_blob"],
                    "Changed original binding inventory: " + group)
        else:
            for key in ("inner_archive_sha256", "source_sha256", "object_sha256", "receipt_sha256",
                        "audit_sha256", "controller_sha256", "pins_sha256"):
                require(re.fullmatch(r"[0-9a-f]{64}", spec[key] or "") is not None,
                        "Unbound standalone acceptance: " + group + " " + key)
            require(type(spec["object_bytes"]) is int and spec["object_bytes"] > 0
                    and type(spec["inner_archive_bytes"]) is int and spec["inner_archive_bytes"] > 0,
                    "Unbound standalone size: " + group)
    gs = manifest["fullgauge5"]
    require(digest(packet / gs["receipts_filename"]) == gs["receipts_sha256"], "Changed original FullGauge receipts")
    require(digest(packet / manifest["preserved_receipts_filename"]) == manifest["preserved_receipts_sha256"],
            "Changed original standalone receipts")
    gauge = json.loads((packet / gs["manifest_filename"]).read_text())
    require(len(gs["selected_modules"]) == len(set(gs["selected_modules"])) == 5
            and "P196.X07FiveReturnFullGauge.Ancestry" not in gs["selected_modules"], "Incorrect FullGauge selection")
    for name in gs["selected_modules"]:
        row = gauge["modules"][name]
        for kind in ("source", "object", "trace", "receipt"):
            require(re.fullmatch(r"[0-9a-f]{64}", row[kind]["sha256"] or "") is not None,
                    "Unbound FullGauge acceptance: " + name + " " + kind)
    old = json.loads((packet / manifest["donor38"]["manifest_filename"]).read_text())
    require(len(old["modules"]) == 38, "Incorrect donor count")
    for row in old["modules"]:
        for kind in ("source", "object", "trace", "receipt"):
            require(re.fullmatch(r"[0-9a-f]{64}", row[kind + "_sha256"] or "") is not None,
                    "Unbound donor acceptance: " + row["module"] + " " + kind)
    rows = accepted_bindings(packet, manifest)
    direct = project_imports((packet / "Complete.lean.txt").read_bytes())
    require(direct == manifest["target_direct_imports"]
            and set(direct) == {"P196.X07FiveReturnMinimality.Main"},
            "Unexpected Complete direct imports")
    seen, active, order = set(), set(), []

    def visit(name):
        require(name in rows and name not in active, "Missing or cyclic project import: " + name)
        if name in seen:
            return
        active.add(name)
        for dep in rows[name]["imports"]:
            visit(dep)
        active.remove(name)
        seen.add(name)
        order.append(name)

    for name in direct:
        visit(name)
    require(len(rows) == 46 and seen == set(rows) and order == manifest["topological_import_order"],
            "Exact Complete transitive import closure differs")
    require(pins["enabled"] is True, "Complete gate is deliberately disabled; root must freeze and enable it")
    return manifest


if __name__ == "__main__":
    import sys
    require(len(sys.argv) == 3 and sys.argv[1] == "--preflight", "Usage: restore_imports.py --preflight PACKET")
    manifest = preflight_packet(Path(sys.argv[2]).resolve())
    print(json.dumps({"status": "passed", "accepted_import_count": manifest["total_module_count"],
                      "native_processes_started": 0}))
