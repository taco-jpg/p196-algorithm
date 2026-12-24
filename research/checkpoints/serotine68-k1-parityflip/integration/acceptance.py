"""Read-only acceptance intake for the exact K1 core16 publication payload."""
from __future__ import annotations
import importlib.util
import io
import json
import zipfile

CP = "research/checkpoints/serotine68-k1-parityflip"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def validate(repo, controls, output, plan, git, digest):
    """Validate prior actual proof bytes; never invoke a compiler or replay checker."""
    for name, pin in plan["helpers"].items():
        need(digest((controls / CP / name).read_bytes()) == pin, "Frozen intake helper changed: " + name)
    gate = module(controls / CP / "run_gate.py", "k1_original_gate")
    resume = module(controls / CP / "resume_audit.py", "k1_original_resume")
    need(plan["scope"] in ("core16", "accepted36", "accepted54") and plan["active_modules"][:3] == gate.NEW
         and plan["endpoints"][:16] == gate.ENDPOINTS
         and plan["registry_fragments"][0] == "lean/registry.d/K1ParityFlip.json",
         "The reviewed core16 scope differs")
    output.mkdir(parents=True)
    binding = {}
    archive = resume.assemble_parts(repo, repo / CP / "attempts/ci51658630343/PARTS.json", output, gate, binding)
    members, previous, canonical = resume.read_artifact(archive, output, gate)
    need(canonical["source_commit"] == plan["proof_receipts"]["original_source"], "Wrong original source gate")
    for name, expected in (("tools/verify.py", canonical["verification_script_sha256"]),
                           ("tools/lean_source.py", canonical["verification_support_sha256"]["lean_source.py"])):
        need(digest((repo / name).read_bytes()) == expected, "Current proof policy differs from accepted evidence: " + name)
    for path in ("lean/lean-toolchain", "lean/lakefile.toml", "lean/lakefile.lean", "lean/lake-manifest.json"):
        wanted = git(repo, "ls-tree", "--name-only", resume.ORIGINAL_COMMIT, "--", path).strip()
        need((repo / path).is_file() == bool(wanted), "Current Lake/toolchain input presence differs: " + path)
        if wanted:
            need((repo / path).read_bytes() == git(repo, "show", resume.ORIGINAL_COMMIT + ":" + path),
                 "Current Lake/toolchain bytes differ: " + path)
    need(set(json.loads((repo / "lean/registry.json").read_bytes())["allowed_axioms"]) == gate.ALLOWED,
         "Current allowed-axiom policy differs")
    for name in gate.MODULES:
        source = (repo / ("lean/" + name.replace(".", "/") + ".lean")).read_bytes()
        need(source == members["selected/sources/" + name.replace(".", "/") + ".lean"]
             and digest(source) == canonical["source_modules_sha256"][name], "Accepted source changed: " + name)
    need((repo / "lean/registry.d/K1ParityFlip.json").read_bytes() == members["selected/K1ParityFlip.json"],
         "Accepted endpoint registry changed")
    current_audit = (repo / CP / "accepted/Audit.lean.txt").read_bytes()
    need(digest(current_audit) == resume.AUDIT_SHA, "Accepted explicit-type source changed")
    directory = repo / CP / "attempts/ci51659679439"
    raw = (directory / "run.json").read_bytes()
    log = (directory / "logs/04_imported_types_resume.log").read_bytes()
    pins = plan["proof_receipts"]
    need(digest(raw) == pins["audit_run_sha256"] and digest(log) == pins["audit_log_sha256"],
         "Actual successful imported-audit receipt/log changed")
    audited = json.loads(raw)
    stage = audited["stages"]["04_imported_types_resume"]
    need(audited["status"] == "passed" and audited["source_commit"] == pins["audit_source"]
         and stage["status"] == "passed" and stage["returncode"] == 0
         and not stage["wall_timeout"] and not stage["interrupted"], "Strict imported audit did not pass")
    need(audited["original_canonical_report_sha256"] == pins["canonical_sha256"] == resume.CANONICAL_SHA
         and audited["original_artifact_sha256"] == resume.ARTIFACT_SHA
         and audited["original_commit"] == resume.ORIGINAL_COMMIT,
         "Imported audit does not compose with the actual original canonical pass")
    need(audited["new_module_builds"] == audited["new_official_replays"] == 0
         and audited["objects_before_resumed_audit"] == audited["objects_at_end"] == previous["objects_after_canonical"]
         and audited["source_sha256"] == previous["source_sha256"], "Dependency/source identity differs between actual stages")
    text = log.decode().replace("\n ", " ")
    matches = list(gate.AX.finditer(text))
    axioms = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in matches}
    need(len(matches) == 16 and set(axioms) == set(gate.ENDPOINTS)
         and axioms == audited["imported_type_axioms"] and all(set(x) <= gate.ALLOWED for x in axioms.values()),
         "Actual sixteen imported endpoint contracts differ")
    # A fresh main may contain new importers; they need their own accepted gate.
    parser = module(repo / "tools/lean_source.py", "k1_publication_lean_source")
    for path in (repo / "lean/P196").rglob("*.lean"):
        name = str(path.relative_to(repo / "lean"))[:-5].replace("/", ".")
        if name not in plan["active_modules"]:
            need(not (set(parser.imports(path.read_text())) & set(plan["active_modules"])),
                 "Fresh main adds an importer outside the accepted scope: " + name)
    for name, data in (("audit-run.json", raw), ("audit.log", log)):
        (output / name).write_bytes(data)
    result = {"status": "ACCEPTED_EXACT_SOURCE_REUSE", "scope": "core16",
            "canonical_source": resume.ORIGINAL_COMMIT, "canonical_report_sha256": resume.CANONICAL_SHA,
            "imported_audit_source": audited["source_commit"], "imported_audit_receipt_sha256": digest(raw),
            "module_sources": previous["source_sha256"], "endpoint_count": 16,
            "actual_accepted_object_keys": canonical["phases"]["kernel_replay"]["accepted_module_keys"],
            "new_proof_commands": 0, "full_repository_proof_claimed": False}
    if plan["scope"] in ("accepted36", "accepted54"):
        legacy_plan = plan
        if plan["scope"] == "accepted54":
            legacy_plan = dict(plan, scope="accepted36", active_modules=plan["active_modules"][:5],
                               endpoints=plan["endpoints"][:36], registry_fragments=plan["registry_fragments"][:2])
        result["extension"] = extension(repo, output, legacy_plan, gate, canonical, digest)
        result.update(scope="accepted36", endpoint_count=36)
        result["actual_accepted_object_keys"].update(result["extension"]["new_accepted_keys"])
        if plan["scope"] == "accepted54":
            adapter_path = controls / CP / "integration/carry_acceptance.py"
            need(digest(adapter_path.read_bytes()) == plan["carry"]["adapter_sha256"],
                 "Reviewed carry acceptance adapter changed")
            adapter = module(adapter_path, "k1_carry_publication_acceptance")
            result["carry"] = adapter.validate(repo, controls, output, plan, gate, canonical, result, git, digest)
            result["actual_accepted_object_keys"].update(result["carry"]["new_accepted_keys"])
            result.update(scope="accepted54", endpoint_count=54)
    else:
        need(plan["active_modules"] == gate.NEW and plan["endpoints"] == gate.ENDPOINTS,
             "Unexpected extra scope in core16 plan")
    return result


def extension(repo, output, plan, gate, core, digest):
    ext = plan["extension"]
    new = ["P196.K1Finite.ParityFlipRows", "P196.K1Finite.CentreDisplacement"]
    need(ext["modules"] == new and plan["active_modules"] == gate.NEW + new
         and plan["endpoints"] == gate.ENDPOINTS + ext["endpoints"] and len(set(plan["endpoints"])) == 36,
         "Unexpected accepted extension scope")
    need(plan["registry_fragments"] == ["lean/registry.d/K1ParityFlip.json", "lean/registry.d/K1CentreAlignment.json"],
         "Unexpected publication registry scope")
    parts = json.loads((repo / ext["products_manifest"]).read_bytes())
    need(parts["archive_bytes"] == ext["archive_bytes"] == 1762638
         and parts["archive_sha256"] == ext["archive_sha256"]
         and parts["proof_source_commit"] == ext["source_commit"]
         and parts["new_native_commands"] == 0 and len(parts["parts"]) == 6,
         "Accepted product carrier metadata differs")
    data = []
    for index, item in enumerate(parts["parts"]):
        need(item["path"] == CP + "/accepted/products/accepted_products.zip.part" + f"{index:03d}",
             "Unexpected product part order/path")
        raw = (repo / item["path"]).read_bytes()
        need(len(raw) == item["bytes"] and digest(raw) == item["sha256"], "Recovered product part differs")
        data.append(raw)
    raw = b"".join(data)
    need(len(raw) == ext["archive_bytes"] and digest(raw) == ext["archive_sha256"], "Recovered product ZIP differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        need(len(infos) == 64 and len({x.filename for x in infos}) == 64
             and sum(x.file_size for x in infos) == 5814501, "Unexpected product carrier structure")
        members = {item.filename: archive.read(item) for item in infos}
    need(digest(members["recovery.json"]) == ext["recovery_sha256"]
         and digest(members["original/run.json"]) == ext["run_sha256"]
         and digest(members["original/canonical.json"]) == ext["canonical_sha256"], "Original actual extension receipts differ")
    need((repo / CP / "accepted/products/recovery.json").read_bytes() == members["recovery.json"]
         and (repo / CP / "attempts/ci51660873981/run.json").read_bytes() == members["original/run.json"],
         "Published raw receipts differ from the complete product carrier")
    recovered = json.loads(members["recovery.json"])
    previous = json.loads(members["original/run.json"])
    canonical = json.loads(members["original/canonical.json"])
    need(recovered["status"] == "passed" and recovered["new_lean_builds"] == recovered["new_kernel_replays"] == 0
         and recovered["original_run_sha256"] == ext["run_sha256"]
         and recovered["original_canonical_sha256"] == ext["canonical_sha256"]
         and recovered["original_source_commit"] == ext["source_commit"] and len(recovered["files"]) == 55,
         "Zero-native product recovery does not bind the actual proof run")
    for path, item in recovered["files"].items():
        body = members[item["artifact_path"]]
        need(len(body) == item["bytes"] and digest(body) == item["sha256"], "Recovered actual file differs: " + path)
    need(previous["status"] == "passed" and not previous["errors"]
         and previous["source_commit"] == ext["source_commit"] and previous["new_modules"] == new,
         "Actual two-module proof run did not pass")
    stages = ["01_rules", "02_dependency_freshness", "03_build_new", "04_canonical", "05_rows_types", "06_centre_types"]
    need(set(previous["stages"]) == set(stages), "Actual extension stage set differs")
    for name in stages:
        stage = previous["stages"][name]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and not stage["wall_timeout"] and not stage["interrupted"]
             and digest(members["original/" + stage["log"]]) == stage["log_sha256"],
             "Actual extension stage/log differs: " + name)
    need(canonical["status"] == "passed" and not canonical["errors"] and canonical["mode"] == "changed"
         and canonical["base"] == core["source_commit"] and canonical["source_commit"] == ext["source_commit"]
         and set(canonical["requested_build_modules"]) == set(new)
         and canonical["requested_audit_projects"] == ["K1CentreAlignment"], "Canonical extension target/source scope differs")
    for name in ("compiler_version", "toolchain", "verification_script_sha256", "verification_support_sha256", "allowed_axioms"):
        need(canonical[name] == core[name], "Extension proof policy differs: " + name)
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(canonical["phases"][phase]["status"] == "passed" and not canonical["phases"][phase].get("errors"),
             "Canonical extension phase did not pass: " + phase)
    replay = canonical["phases"]["kernel_replay"]
    need(replay["module_count"] == 2 and replay["incomplete_count"] == 0
         and set(replay["accepted_module_keys"]) == set(new)
         and canonical["phases"]["axioms"]["endpoint_entries_checked"] == 20,
         "Incomplete extension replay or endpoint audit")
    expected_keys = {**core["phases"]["kernel_replay"]["accepted_module_keys"], **replay["accepted_module_keys"]}
    need(recovered["accepted_module_keys"] == expected_keys, "Recovered six accepted keys differ")
    for name in gate.MODULES + new:
        stem = name.replace(".", "/")
        source_path = "lean/" + stem + ".lean"
        need((repo / source_path).read_bytes() == members["files/" + source_path]
             and digest((repo / source_path).read_bytes()) == previous["source_sha256"][name]
             == canonical["source_modules_sha256"][name], "Accepted extension source differs: " + name)
        obj = members["files/lean/lake/build/lib/lean/" + stem + ".olean"]
        trace = members["files/lean/lake/build/lib/lean/" + stem + ".trace"]
        need(digest(gate.TOOLCHAIN.encode() + obj + trace) == expected_keys[name], "Recovered exact object/trace key differs")
        need("files/lean/lake/build/ir/" + stem + ".c" in members
             and "files/lean/lake/build/ir/" + stem + ".c.hash" in members, "Actual C facet missing")
    need(previous["objects_after_build"] == previous["objects_after_canonical"] == previous["objects_at_end"],
         "Strict build/replay/imported audit object identities differ")
    registry = "lean/registry.d/K1CentreAlignment.json"
    need((repo / registry).read_bytes() == members["files/" + registry], "Accepted extension registry changed")
    observed = canonical["endpoint_audits"]["K1CentreAlignment"]["observed_axioms"]
    need(set(observed) == set(ext["endpoints"]) and all(set(x) <= gate.ALLOWED for x in observed.values()),
         "Canonical extension axiom list differs")
    for name, stage, mod in (("AuditRows.lean", "05_rows_types", new[0]),
                             ("AuditCentreDisplacement.lean", "06_centre_types", new[1])):
        item = ext["audits"][name]
        need(digest((repo / item["path"]).read_bytes()) == item["sha256"]
             and (repo / item["path"]).read_bytes() == members["files/" + CP + "/" + name], "Explicit extension contract changed")
        text = members["original/logs/" + stage + ".log"].decode().replace("\n ", " ")
        rows = list(gate.AX.finditer(text))
        got = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in rows}
        need(len(rows) == 10 and got == previous["imported_type_axioms"][mod]
             and all(set(x) <= gate.ALLOWED for x in got.values()), "Actual ten-type imported audit differs")
    (output / "accepted_products.zip").write_bytes(raw)
    (output / "extension-run.json").write_bytes(members["original/run.json"])
    (output / "extension-canonical.json").write_bytes(members["original/canonical.json"])
    (output / "product-recovery.json").write_bytes(members["recovery.json"])
    return {"source_commit": ext["source_commit"], "canonical_sha256": ext["canonical_sha256"],
            "recovery_sha256": ext["recovery_sha256"], "product_archive_sha256": ext["archive_sha256"],
            "new_accepted_keys": replay["accepted_module_keys"], "additional_endpoints": 20,
            "recovery_native_commands": 0}
