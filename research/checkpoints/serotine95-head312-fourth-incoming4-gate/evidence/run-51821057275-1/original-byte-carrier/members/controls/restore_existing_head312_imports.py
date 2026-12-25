#!/usr/bin/env python3
"""Restore five exact existing imports. No compiler, checker, network, or ref operation."""
from pathlib import Path, PurePosixPath
import io, json, re, stat, tarfile, zipfile

STATUS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name, "invalid relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and str(path) == name
            and all(part not in ("", ".", "..") for part in path.parts), "unsafe relative path")
    return name


def imports(raw):
    return [line.strip()[7:] for line in raw.decode("utf-8").splitlines()
            if line.strip().startswith("import ")]


def restore(here, context, evidence, project, legacy, helpers):
    """Use only actual original bytes and receipts pinned by the immutable packet."""
    sha, check, put = helpers["sha"], helpers["check"], helpers["put"]
    git, module_path = helpers["git"], helpers["module_path"]
    observed_axioms, allowed = helpers["observed_axioms"], helpers["allowed"]
    require(legacy["schema"] == "p196-r95-head312-authentic-additional-imports-v1",
            "unexpected original-input schema")
    order = project["project_order"][:project["old_module_count"]]
    expected = {item["module"]: item for item in project["old_modules"]}
    require(len(expected) == 7 and len(order) == 7, "expected seven old modules")
    require(legacy["old_modules"] == order[2:], "additional old-module order changed")
    restored = {}

    def local(name, pin):
        path = here / relative(name)
        check(path, pin["sha256"], pin["bytes"])
        blob = pin.get("git_blob") or pin.get("git_blob_sha1")
        require(isinstance(blob, str) and re.fullmatch("[0-9a-f]{40}", blob),
                "missing original Git identity: " + name)
        tracked = str(path.relative_to(helpers["root"]))
        require(git("rev-parse", "HEAD:" + tracked).decode().strip() == blob,
                "original Git identity differs: " + name)
        return path.read_bytes()

    def retain(name, raw):
        dest = evidence / "original-head312-inputs" / relative(name)
        put(dest, raw)
        dest.chmod(0o444)

    def install(module, source, obj, provenance):
        pin = expected[module]
        require(module not in restored and module in order[2:], "unexpected duplicate old module")
        require(len(source) == pin["source_bytes"] and sha(source) == pin["source_sha256"],
                "original source mismatch: " + module)
        require(len(obj) == pin["object_bytes"] and sha(obj) == pin["object_sha256"],
                "original object mismatch: " + module)
        require(imports(source) == pin["imports"], "actual import header mismatch: " + module)
        for raw, suffix in ((source, ".lean"), (obj, ".olean")):
            dest = context / module_path(module, suffix)
            require(not dest.exists(), "refusing to overwrite an existing import: " + str(dest))
            put(dest, raw)
            dest.chmod(0o444)
        require(not (context / module_path(module, ".trace")).exists(),
                "standalone context must not gain a trace")
        restored[module] = {**pin, "restoration_provenance": provenance}

    def validate_result(result, pin, source, obj, audit, receipts, logs, dependency_raw):
        require(result == pin["original_result"], "original result differs from frozen original metadata")
        require(result["status"] == STATUS and result["module"] == pin["module"],
                "original module is not accepted")
        require(result["source_sha256"] == sha(source) and result["object_sha256"] == sha(obj),
                "original result source/object mismatch")
        require(result["endpoints"] == pin["endpoints"], "original endpoint inventory differs")
        require([r["stage"] for r in result["records"]] == ["compile", "replay", "audit"],
                "original phase sequence differs")
        require(set(result["axioms"]) == set(pin["endpoints"])
                and all(set(a) <= allowed for a in result["axioms"].values()),
                "original axiom inventory differs")
        for record in result["records"]:
            kind = record["stage"]
            require(json.loads(receipts[kind]) == record, "original phase sidecar differs: " + kind)
            require(record["status"] == "PASS" and record["exit_code"] == 0,
                    "original phase did not pass: " + kind)
            require(record["source_sha256"] == sha(source)
                    and record["object_sha256"] == sha(obj)
                    and record["object_bytes"] == len(obj), "original phase object identity differs")
            require(sha(logs[kind]) == record["log_sha256"], "original phase log differs")
            require(record["dependency_reuse_sha256"] == sha(dependency_raw),
                    "original phase dependency receipt differs")
            if kind == "compile":
                require("input_object_sha256" not in record, "original compile had an input object")
            else:
                require(record["input_object_sha256"] == sha(obj), "original same-object replay/audit differs")
        audit_hash = result.get("audit_sha256", result.get("audit_source_sha256"))
        require(audit_hash == sha(audit)
                and result["records"][-1]["audit_source_sha256"] == sha(audit),
                "original expanded audit identity differs")
        require(observed_axioms(logs["audit"].decode("utf-8"))
                == {k: sorted(v) for k, v in result["axioms"].items()},
                "original imported axiom log differs")
        require(result["dependency_compilations"] == 0 and result["dependency_replays"] == 0,
                "unexpected old-native accounting")
        # Compile and replay may precede a later expanded audit. Their original
        # audit pins and stage_origins are retained, never rewritten to the later run.

    support = legacy["support"]
    support_data = {}
    require(len(support["files"]) == 39, "original support file selection changed")
    for pin in support["files"]:
        require(pin["local_file"] == "original91/" + pin["path"], "support path mapping changed")
        raw = local(pin["local_file"], pin)
        support_data[pin["path"]] = raw
        retain("original91/" + pin["path"], raw)
    manifest = json.loads(support_data["publication-manifest.json"])
    require(sha(support_data["publication-manifest.json"]) == support["manifest_sha256"],
            "original91 publication manifest differs")
    require(manifest["status"] == "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS",
            "original91 publication not accepted")
    for path, raw in support_data.items():
        if path == "publication-manifest.json":
            continue
        pin = manifest["files"][path]
        require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
                "original91 manifested bytes differ: " + path)
    require([m["module"] for m in support["modules"]] == order[3:6],
            "original91 module selection differs")
    for pin in support["modules"]:
        module = pin["module"]
        prefix = pin["result_path"].rsplit("/", 1)[0]
        source = support_data["new-targets/" + str(module_path(module, ".lean"))]
        obj = support_data["new-targets/" + str(module_path(module, ".olean"))]
        result_raw = support_data[pin["result_path"]]
        result = json.loads(result_raw)
        publication = next(x for x in manifest["accepted_modules"] if x["module"] == module)
        require(sha(result_raw) == publication["result_sha256"]
                and publication["source_sha256"] == sha(source)
                and publication["object_sha256"] == sha(obj)
                and publication["endpoints"] == pin["endpoints"],
                "original91 publication/result binding differs")
        audit = support_data[prefix + "/ImportedAudit.lean"]
        receipts = {k: support_data[prefix + "/evidence/" + k + ".json"]
                    for k in ("compile", "replay", "audit")}
        logs = {k: support_data[prefix + "/evidence/" + k + ".log"]
                for k in ("compile", "replay", "audit")}
        dependency_raw = support_data[prefix + "/evidence/dependency-reuse.json"]
        validate_result(result, pin, source, obj, audit, receipts, logs, dependency_raw)
        install(module, source, obj, {"kind": "EXISTING_STANDALONE_ACCEPTED_OBJECT",
            "original_result_sha256": sha(result_raw), "original_source_commit": result["source_commit"],
            "original_workflow_run": result["workflow_run"],
            "stage_origins": result["stage_origins"], "trace": None, "canonical_replay_key": None})

    run = legacy["run_ancestry"]
    archive = local(run["archive_file"], {"bytes": run["archive_bytes"],
        "sha256": run["archive_sha256"], "git_blob": run["archive_git_blob"]})
    manifest_raw = local(run["manifest_file"], {"bytes": run["manifest_bytes"],
        "sha256": run["manifest_sha256"], "git_blob": run["manifest_git_blob"]})
    cache = json.loads(manifest_raw)
    require(cache["archive"]["bytes"] == len(archive)
            and cache["archive"]["sha256"] == sha(archive), "original cache archive binding differs")
    selected_record = next(x for x in cache["modules"] if x["module"] == run["module"])
    require(selected_record == run["record"] and selected_record["status"] == "compiled_import_cache",
            "original RunAncestry cache status or member pins changed")
    pins = {relative(x["path"]): x for x in cache["archive_members"]}
    require(len(pins) == run["member_count"] == 476, "original cache member set differs")
    require(sum(x["bytes"] for x in pins.values()) == run["total_uncompressed_bytes"] == 58754014,
            "original cache expanded-byte bound differs")
    wanted = {x["path"] for x in selected_record["files"].values()}
    wanted.add(run["canonical_report"]["archive_member"])
    retained = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
        members = tar.getmembers()
        require(len(members) == len(pins), "original cache tar entry count differs")
        names = [relative(m.name) for m in members]
        require(len(names) == len(set(names)) and set(names) == set(pins),
                "original cache tar names differ")
        for member in members:
            pin = pins[member.name]
            require(member.isfile() and member.size == pin["bytes"], "unsafe original cache member")
            raw = tar.extractfile(member).read()
            require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
                    "original cache member differs: " + member.name)
            if member.name in wanted:
                retained[member.name] = raw
    report_raw = retained[run["canonical_report"]["archive_member"]]
    require(len(report_raw) == run["canonical_report"]["bytes"]
            and sha(report_raw) == run["canonical_report"]["sha256"], "original cache report pin differs")
    report = json.loads(report_raw)
    require(report["status"] == "passed" and not report["errors"]
            and report["source_commit"] == run["canonical_report"]["source_commit"]
            and report["toolchain"] == "leanprover/lean4:v4.19.0",
            "original cache report was not the pinned successful report")
    parts = {role: retained[pin["path"]] for role, pin in selected_record["files"].items()}
    require(report["source_modules_sha256"][run["module"]] == sha(parts["source"]),
            "original cache source/report differs")
    computed_key = sha(b"leanprover/lean4:v4.19.0" + parts["object"] + parts["trace"])
    require(computed_key == selected_record["computed_object_trace_key"],
            "original cache source/object/trace key differs")
    require(expected[run["module"]]["original_trace_sha256"] == sha(parts["trace"]),
            "original trace pin differs")
    retain("run-ancestry/original-cache-manifest.json", manifest_raw)
    retain("run-ancestry/original-canonical-report.json", report_raw)
    for role, pin in selected_record["files"].items():
        if role not in ("source", "object"):
            retain("run-ancestry/original-companions/" + pin["path"], retained[pin["path"]])
    install(run["module"], parts["source"], parts["object"],
        {"kind": "EXISTING_COMPILED_IMPORT_CACHE", "original_archive_sha256": sha(archive),
         "original_manifest_sha256": sha(manifest_raw), "computed_object_trace_key": computed_key,
         "original_trace_sha256": sha(parts["trace"]), "new_replay_credit": 0,
         "archive_retained_in_frozen_packet": True, "original_members_hashed": len(pins)})

    outer = legacy["outer_three"]
    archive = local(outer["archive_file"], {"bytes": outer["archive_bytes"],
        "sha256": outer["archive_sha256"], "git_blob": outer["archive_git_blob"]})
    manifest_raw = local(outer["manifest_file"], {"bytes": outer["manifest_bytes"],
        "sha256": outer["manifest_sha256"], "git_blob": outer["manifest_git_blob"]})
    manifest = json.loads(manifest_raw)
    require(manifest == outer["manifest"] and manifest["archive_bytes"] == len(archive)
            and manifest["archive_sha256"] == sha(archive), "original OuterThree portable identity differs")
    pins = manifest["files"]
    require(len(pins) == 16 and sum(x["bytes"] for x in pins.values()) < 2 * 1024**2,
            "original OuterThree portable bound differs")
    body = {}
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        entries = zipped.infolist()
        names = [relative(x.filename) for x in entries]
        require(len(names) == len(set(names)) and set(names) == set(pins),
                "original OuterThree ZIP member set differs")
        for entry in entries:
            mode = (entry.external_attr >> 16) & 0xFFFF
            require(not entry.is_dir() and not (entry.flag_bits & 1)
                    and not stat.S_ISLNK(mode), "unsafe original OuterThree ZIP entry")
            pin = pins[entry.filename]
            require(entry.file_size == pin["bytes"], "original OuterThree ZIP expanded size differs")
            raw = zipped.read(entry)
            require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
                    "original OuterThree member differs: " + entry.filename)
            body[entry.filename] = raw
        require(zipped.testzip() is None, "original OuterThree CRC failure")
    result = json.loads(body["result.json"])
    source = body[str(module_path(outer["module"], ".lean"))]
    obj = body[str(module_path(outer["module"], ".olean"))]
    pin = {**outer, "endpoints": outer["original_result"]["endpoints"]}
    validate_result(result, pin, source, obj, body["ImportedAudit.lean"],
        {k: body["evidence/" + k + ".json"] for k in ("compile", "replay", "audit")},
        {k: body["evidence/" + k + ".log"] for k in ("compile", "replay", "audit")},
        body["evidence/dependency-reuse.json"])
    before = json.loads(body["original-before.json"])
    after = json.loads(body["original-after.json"])
    reuse = json.loads(body["evidence/dependency-reuse.json"])
    require(before == outer["original_before"] and after == outer["original_after"],
            "original OuterThree before/after snapshots differ")
    require(before["dependencies"] == after["dependencies"] == reuse["dependencies"],
            "original OuterThree dependency snapshots differ")
    require(set(before["dependencies"]) == set(order[:6]), "original OuterThree six-import closure differs")
    require(reuse["status"] == "EXACT_ACCEPTED_DEPENDENCIES_REUSED"
            and reuse["dependency_compilations"] == 0 and reuse["dependency_replays"] == 0
            and reuse["fabricated_traces"] == 0, "original OuterThree dependency provenance differs")
    for module, bound in before["dependencies"].items():
        current = expected[module]
        for field in ("source_bytes", "source_sha256", "object_bytes", "object_sha256"):
            require(bound[field] == current[field], "original OuterThree import pin differs: " + module)
        require(bound.get("original_trace_sha256") == current["original_trace_sha256"],
                "original OuterThree trace provenance differs")
    original_control = local(legacy["original_control"]["file"], legacy["original_control"])
    require(body["original-control.json"] == original_control, "original OuterThree control changed")
    retain("outer-three/original-portable-manifest.json", manifest_raw)
    for name, raw in body.items():
        retain("outer-three/" + name, raw)
    install(outer["module"], source, obj, {"kind": "EXISTING_STANDALONE_ACCEPTED_OBJECT",
        "original_result_sha256": sha(body["result.json"]), "original_source_commit": result["source_commit"],
        "original_workflow_run": result["workflow_run"], "trace": None, "canonical_replay_key": None})

    require(set(restored) == set(order[2:]), "not all five additional imports restored")
    for module in order:
        pin = expected[module]
        source = context / module_path(module, ".lean")
        obj = context / module_path(module, ".olean")
        check(source, pin["source_sha256"], pin["source_bytes"])
        check(obj, pin["object_sha256"], pin["object_bytes"])
        require(imports(source.read_bytes()) == pin["imports"], "final actual closure import mismatch")
        require(all(not name.startswith("P196.") or name in expected for name in pin["imports"]),
                "incomplete original project import closure")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")),
            "standalone restoration produced a trace or ledger")
    return restored
