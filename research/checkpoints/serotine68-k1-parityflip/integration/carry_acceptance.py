"""Read-only carry18 acceptance extension; no native proofs or cache writes."""
from __future__ import annotations
import io
import json
from pathlib import PurePosixPath
import re
import zipfile

CP = "research/checkpoints/serotine68-k1-parityflip"
DEST = CP + "/accepted/carry54"
CHECKPOINT = "9becd60df979a3f26b9de7aad42f02224b22d2ac"
PROOF_SOURCE = "6726e5fec0fde2f5969bfe60a69610db94a66e37"
BASE = "a820aaed07e4bd31dfc903f1cc07e55c4c4ee275"
NEW = ["P196.K1Finite.PeriodicComplementCarries", "P196.K1Finite.StoredComplementCarries"]
FACETS = (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".c", ".c.hash")
ARCHIVE_SHA = "1573f470bf1186a92bcee1c7e74dc4fc3b4f51b7e6ca55106022e921ebd30161"
PARTS_SHA = "2033fc42541da4268d5fc231b82dbdd4793ef47bc341ed912bc3e02f2d948cf7"
MANIFEST_SHA = "22c9165fc5f9e74838389956f2b290e2365e0d0859a6a3b2068285416a90486b"
REVIEW_SHA = "1cdab3d5c106b4f358e68dd3078d8b5709557f4114887f7602ef707eaf9fa684"
AUDITS = [
    ("AuditPeriodicComplementCarries.lean", "07_periodic_types", "05a_periodic_strict", 8),
    ("AuditStoredComplementCarries.lean", "08_stored_types", "05b_stored_strict", 10),
]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def safe_relative(name):
    path = PurePosixPath(name)
    need(path.parts and not path.is_absolute() and ".." not in path.parts, "Unsafe evidence path")
    return path


def checked_read(root, name, digest, expected=None):
    path = root / safe_relative(name)
    need(path.is_file() and not any(p.is_symlink() for p in [path, *path.parents] if p != root.parent),
         "Missing or symlinked actual evidence: " + name)
    raw = path.read_bytes()
    need(expected is None or digest(raw) == expected, "Actual evidence hash differs: " + name)
    return raw


def members(raw, count, expanded):
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        need(len(entries) == len({x.filename for x in entries}) == count, "Archive member count differs")
        need(sum(x.file_size for x in entries) == expanded and max(x.file_size for x in entries) < 64 * 1024**2,
             "Archive size differs")
        for entry in entries:
            safe_relative(entry.filename)
            need(not entry.is_dir(), "Directory entry in exact evidence archive")
        return {entry.filename: archive.read(entry) for entry in entries}


def git_carrier(repo, descriptor, expected, git, digest):
    """Read exact historical carrier bytes without restoring their products."""
    need(descriptor["source_commit"] == CHECKPOINT, "Wrong dependency carrier checkpoint")
    path = str(safe_relative(descriptor["manifest_path"]))
    need(path.startswith(CP + "/carry/"), "Unexpected dependency manifest")
    raw = git(repo, "show", CHECKPOINT + ":" + path)
    need(digest(raw) == expected["parts_sha256"] == descriptor["parts_sha256"], "Dependency manifest differs")
    manifest = json.loads(raw)
    need(manifest["archive_sha256"] == expected["archive_sha256"] == descriptor["archive_sha256"]
         and manifest["archive_bytes"] == expected["archive_bytes"] == descriptor["archive_bytes"]
         and len(manifest["parts"]) == expected["part_count"], "Dependency archive descriptor differs")
    blobs, seen = [], set()
    for index, row in enumerate(manifest["parts"]):
        part = str(safe_relative(row["path"]))
        if not part.startswith(CP + "/"):
            part = str(PurePosixPath(path).parent / part)
        need(part.startswith(str(PurePosixPath(path).parent) + "/")
             and part.endswith(".part" + f"{index:03d}") and part not in seen, "Dependency part path/order differs")
        seen.add(part)
        body = git(repo, "show", CHECKPOINT + ":" + part)
        need(len(body) == row["bytes"] and digest(body) == row["sha256"], "Immutable dependency part differs")
        blobs.append(body)
    archive = b"".join(blobs)
    need(len(archive) == expected["archive_bytes"] and digest(archive) == expected["archive_sha256"],
         "Immutable dependency archive differs")
    return members(archive, expected["members"], expected["expanded_bytes"])


def axiom_rows(raw, gate):
    rows = list(gate.AX.finditer(raw.decode().replace("\n ", " ")))
    result = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in rows}
    need(len(rows) == len(result), "Repeated axiom record in actual audit")
    return result


def validate(repo, controls, output, plan, gate, core, prior, git, digest):
    carry = plan["carry"]
    need(plan["scope"] == "accepted54" and prior["scope"] == "accepted36" and prior["endpoint_count"] == 36,
         "Carry intake requires the original accepted36 result")
    legacy = gate.NEW + ["P196.K1Finite.ParityFlipRows", "P196.K1Finite.CentreDisplacement"]
    need(plan["active_modules"] == legacy + NEW and carry["modules"] == NEW,
         "Publication must contain exactly seven accepted modules")
    need(plan["endpoints"] == gate.ENDPOINTS + plan["extension"]["endpoints"] + carry["endpoints"]
         and len(plan["endpoints"]) == len(set(plan["endpoints"])) == 54, "Accepted54 endpoint scope differs")
    need(plan["registry_fragments"] == ["lean/registry.d/K1ParityFlip.json",
          "lean/registry.d/K1CentreAlignment.json", "lean/registry.d/K1SteadyComplement.json"],
         "Publication registry scope differs")
    need(plan["source_commit"] == carry["checkpoint_commit"] == CHECKPOINT
         and carry["source_commit"] == PROOF_SOURCE and carry["base"] == BASE == plan["extension"]["source_commit"],
         "Carrier/proof/baseline commit roles differ")
    for field in ["parts_path", "manifest_path", "review_path", "run_path", "canonical_path",
                  "source_hashmap_path", "dependencies_path"]:
        need(str(safe_relative(carry[field])).startswith(DEST + "/"), "Carry evidence destination widened")
    parts = json.loads(checked_read(repo, carry["parts_path"], digest, PARTS_SHA))
    need(parts["source_commit"] == PROOF_SOURCE and parts["origin_run"] == 51668838721
         and parts["origin_artifact_id"] == 17801083998 and parts["accepted_endpoints"] == 18
         and parts["new_modules"] == NEW and parts["prior_dependency_products_included"] == 0
         and parts["packaging_native_commands"] == 0 and len(parts["parts"]) == 4, "Carry parts receipt differs")
    data = []
    parent = PurePosixPath(carry["parts_path"]).parent
    for index, row in enumerate(parts["parts"]):
        need(row["path"] == "accepted18.zip.part" + f"{index:03d}", "Carry part order/path differs")
        raw = checked_read(repo, str(parent / row["path"]), digest, row["sha256"])
        need(len(raw) == row["bytes"], "Carry part length differs")
        data.append(raw)
    archive = b"".join(data)
    need(len(archive) == parts["archive_bytes"] == carry["archive_bytes"] == 1114992
         and digest(archive) == parts["archive_sha256"] == carry["archive_sha256"] == ARCHIVE_SHA,
         "Carry ZIP differs")
    actual = members(archive, 42, 3276830)
    manifest = json.loads(checked_read(repo, carry["manifest_path"], digest, MANIFEST_SHA))
    review = json.loads(checked_read(repo, carry["review_path"], digest, REVIEW_SHA))
    need(set(manifest["files"]) == set(actual) and manifest["source_commit"] == PROOF_SOURCE
         and manifest["new_modules"] == NEW and manifest["new_endpoints"] == 18
         and manifest["prior_dependency_products_included"] == 0, "Carry file binding scope differs")
    for name, row in manifest["files"].items():
        need(len(actual[name]) == row["bytes"] and digest(actual[name]) == row["sha256"],
             "Actual carry archive member differs: " + name)
    need(review["status"] == "passed" and review["actual_dependency_kernel_replays"]
         == review["actual_dependency_recompilations"] == 0, "Independent carry review differs")
    records = {}
    for name, field in [("run.json", "run"), ("canonical.json", "canonical"), ("rules.json", "rules")]:
        raw = actual[name]
        need(digest(raw) == carry[field + "_sha256"], "Actual carry receipt differs: " + name)
        if field != "rules":
            need(checked_read(repo, carry[field + "_path"], digest) == raw, "Published raw carry receipt differs")
        records[field] = json.loads(raw)
    run, canonical, rules = records["run"], records["canonical"], records["rules"]

    need(run["status"] == "passed" and not run["errors"] and run["source_commit"] == PROOF_SOURCE
         and run["base"] == BASE and run["new_modules"] == NEW, "Actual carry run did not pass")
    need(run["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
         and run["checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
         "Actual official carry checker differs")
    need(run["limits"] == {"address_space_bytes": 8589934592, "cpu_count": 1,
                            "lean_threads": 1, "wall_seconds_per_stage": 1200}, "Carry resource bounds differ")
    need(canonical["status"] == "passed" and not canonical["errors"] and canonical["mode"] == "changed"
         and canonical["source_commit"] == PROOF_SOURCE and canonical["base"] == BASE
         and canonical["requested_build_modules"] == NEW
         and canonical["requested_audit_projects"] == ["K1SteadyComplement"], "Canonical carry scope differs")
    need(rules["status"] == "passed" and not rules["errors"] and rules["mode"] == "rules-only"
         and rules["source_commit"] == PROOF_SOURCE, "Actual carry source-rules receipt differs")
    need(canonical["compiler_version"] == core["compiler_version"], "Carry compiler differs from accepted core")
    for name in ["toolchain", "verification_script_sha256", "verification_support_sha256", "allowed_axioms"]:
        need(canonical[name] == rules[name] == core[name], "Carry proof policy differs: " + name)
    need(canonical["source_modules_sha256"] == rules["source_modules_sha256"]
         and canonical["source_tree_sha256"] == rules["source_tree_sha256"]
         and canonical["registry_sha256"] == rules["registry_sha256"], "Source context changed within carry gate")
    for phase in ["rules", "build", "kernel_replay", "axioms"]:
        need(canonical["phases"][phase]["status"] == "passed"
             and not canonical["phases"][phase].get("errors"), "Canonical carry phase did not pass")
    replay = canonical["phases"]["kernel_replay"]
    need(replay["module_count"] == replay["requested_replay_count"] == 2
         and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
         and replay["batch_size"] == 1 and set(replay["accepted_module_keys"]) == set(NEW)
         and replay["accepted_module_keys"] == run["new_official_acceptances"] == review["accepted_module_keys"]
         and canonical["phases"]["axioms"]["endpoint_entries_checked"] == 18
         and canonical["phases"]["build"]["selected_module_count"] == 2, "Carry replay/type scope is incomplete")
    need(run["facets_after_build"] == run["facets_after_canonical"] == run["facets_at_end"],
         "Carry build/replay/type audits changed accepted products")
    stages = ["01_rules", "02_accepted_freshness", "03_prerequisite_reconstruction", "04_all_dependency_freshness",
              "05_build_new", "05a_periodic_strict", "05b_stored_strict", "06_canonical", "07_periodic_types", "08_stored_types"]
    need(set(run["stages"]) == set(stages), "Carry stage set differs")
    for name in stages:
        stage = run["stages"][name]
        body = actual[stage["log"]]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and not stage["wall_timeout"] and not stage["interrupted"]
             and digest(body) == stage["log_sha256"] and len(body) == stage["log_bytes"]
             and stage["cpu_count"] == 1 and stage["address_space_limit_bytes"] == 8589934592
             and stage["wall_limit_seconds"] == 1200, "Actual carry stage/log differs: " + name)
    need(run["stages"]["05_build_new"]["command"] == ["lake", "build", *NEW]
         and run["stages"]["06_canonical"]["command"][1:4] == ["tools/verify.py", "--changed", BASE],
         "Actual carry build/canonical command differs")
    source_manifest_raw = actual["files/" + CP + "/carry/source_manifest.json"]
    need(digest(source_manifest_raw) == carry["source_manifest_sha256"], "Actual source dependency manifest differs")
    source_manifest = json.loads(source_manifest_raw)
    source_hashmap_raw = actual["source_hashmap.json"]
    need(digest(source_hashmap_raw) == carry["source_hashmap_sha256"]
         and checked_read(repo, carry["source_hashmap_path"], digest) == source_hashmap_raw,
         "Published source hash map differs")
    source_map = json.loads(source_hashmap_raw)["modules"]
    rows = {row["module"]: row for row in source_manifest["modules"]}
    old_keys = run["all_dependency_keys"]
    need(len(old_keys) == 49 and len(rows) == len(source_map) == len(run["source_sha256"]) == 51
         and set(rows) == set(source_map) == set(old_keys) | set(NEW)
         and source_manifest["p196_count"] == 51 and source_manifest["roots"] == NEW,
         "Accepted carry dependency closure differs")

    visited = set()
    for name in source_manifest["topological_order"]:
        row = rows[name]
        path = "lean/" + name.replace(".", "/") + ".lean"
        source = checked_read(repo, path, digest)
        need(row["path"] == path and len(source) == row["bytes"] == source_map[name]["bytes"]
             and digest(source) == row["sha256"] == source_map[name]["sha256"]
             == run["source_sha256"][name] == canonical["source_modules_sha256"][name],
             "Fresh main changes the accepted carry import context: " + name)
        need({x for x in row["imports"] if x.startswith("P196.")} <= visited,
             "Carry source closure lost its accepted topological ordering")
        visited.add(name)
        if name in NEW:
            need(source == actual["files/" + path], "Installed carry source differs from accepted literal source")
    need(visited == set(rows), "Carry source dependency order is incomplete")
    need(run["dependency_intake"]["protected_facets"] == run["all_dependency_facets"]
         and run["dependency_intake"]["protected_module_keys"] == old_keys
         and run["dependency_intake"]["reconstruction_order"] == []
         and len(run["dependency_intake"]["reused_prior_build_receipts"]) == 32,
         "Carry run did not preserve all existing accepted dependencies")
    reconstruction_raw = actual["prerequisite_reconstruction.json"]
    need(digest(reconstruction_raw) == carry["reconstruction_sha256"]
         == run["prerequisite_reconstruction_sha256"], "Carry reuse receipt differs")
    reconstruction = json.loads(reconstruction_raw)
    need(reconstruction["status"] == "passed" and not reconstruction["modules"]
         and not reconstruction["accepted_module_keys"] and set(reconstruction["commands"]) == {"runtime_version"}
         and reconstruction["all_dependency_keys"] == old_keys
         and reconstruction["all_dependency_facets"] == run["all_dependency_facets"],
         "Existing carry dependencies were unexpectedly rebuilt or replayed")
    runtime = reconstruction["commands"]["runtime_version"]
    runtime_log = actual["prerequisites/logs/" + runtime["log"]]
    need(runtime["command"] == ["lean", "--version"] and runtime["status"] == "passed"
         and runtime["returncode"] == 0 and not runtime["timed_out"] and not runtime["interrupted"]
         and len(runtime_log) == runtime["log_bytes"] and digest(runtime_log) == runtime["log_sha256"]
         and runtime_log.decode().strip() == canonical["compiler_version"], "Actual carry runtime differs")
    need(run["stages"]["04_all_dependency_freshness"]["command"][:3] == ["lake", "--no-build", "build"]
         and set(run["stages"]["04_all_dependency_freshness"]["command"][3:]) == set(old_keys),
         "Actual carry dependency freshness scope differs")
    for name, key in prior["actual_accepted_object_keys"].items():
        need(old_keys[name] == key, "Carry imports differ from accepted16+20 object keys")
    registry_path = "lean/registry.d/K1SteadyComplement.json"
    registry_raw = checked_read(repo, registry_path, digest)
    need(registry_raw == actual["files/" + registry_path]
         and digest(registry_raw) == run["registry_fragment_sha256"], "Installed carry endpoint registry differs")
    registry = json.loads(registry_raw)["K1SteadyComplement"]
    endpoints = [name for module in NEW for name in run["endpoints"][module]]
    need(registry["modules"] == registry["roots"] == NEW
         and registry["endpoints"] == endpoints == carry["endpoints"] and len(set(endpoints)) == 18,
         "Carry endpoint names differ")
    observed = canonical["endpoint_audits"]["K1SteadyComplement"]["observed_axioms"]
    need(canonical["endpoint_audits"]["K1SteadyComplement"]["requested"] == endpoints
         and set(observed) == set(endpoints) and all(set(x) <= gate.ALLOWED for x in observed.values()),
         "Canonical carry axiom scope differs")
    for module, (name, type_stage, strict_stage, count) in zip(NEW, AUDITS):
        original = actual["files/" + CP + "/carry/" + name]
        need(digest(original) == run["audit_sha256"][name], "Explicit carry theorem contract changed")
        need(re.findall(r"@([A-Za-z0-9_.]+)", original.decode()) == run["endpoints"][module]
             and re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", original.decode(), re.MULTILINE) == run["endpoints"][module],
             "Carry audit no longer states every exact accepted theorem type")
        need(len(re.findall(r"^example\s*:", original.decode(), re.MULTILINE)) == (9 if count == 8 else 10),
             "Carry explicit type/definition audit count differs")
        expected = {name: observed[name] for name in run["endpoints"][module]}
        got = axiom_rows(actual[run["stages"][type_stage]["log"]], gate)
        strict_axioms = axiom_rows(actual[run["stages"][strict_stage]["log"]], gate)
        need(len(got) == count and got == strict_axioms == expected == run["imported_type_axioms"][module],
             "Actual strict carry source/imported audit outputs differ")
        need(run["stages"][type_stage]["command"][:4] == ["lake", "env", "lean", "-DwarningAsError=true"]
             and run["stages"][type_stage]["command"][-1].endswith("/" + CP + "/carry/" + name),
             "Imported carry audit command differs")
        need(run["stages"][strict_stage]["command"] == ["lake", "env", "lean", "-j1", "-s65536",
             "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true", "-R", ".",
             module.replace(".", "/") + ".lean"], "Strict carry source command differs")

    controller = actual["files/" + CP + "/carry/run_carry_gate.py"]
    need(digest(controller) == carry["controller_sha256"], "Actual carry controller differs")
    for module in NEW:
        stem = module.replace(".", "/")
        product = {}
        for suffix in FACETS:
            prefix = "files/lean/.lake/build/ir/" if suffix.startswith(".c") else "files/lean/.lake/build/lib/lean/"
            raw = actual[prefix + stem + suffix]
            row = run["facets_at_end"][module][suffix]
            need(len(raw) == row["bytes"] and digest(raw) == row["sha256"], "Accepted carry facet differs")
            product[suffix] = raw
        need(digest(gate.TOOLCHAIN.encode() + product[".olean"] + product[".trace"])
             == replay["accepted_module_keys"][module], "Accepted carry object/trace key differs")
    need(json.loads(actual["provenance/kernel-replay-ok.json"])
         == {**old_keys, **replay["accepted_module_keys"]}, "Actual accepted ledger differs")
    dependencies_raw = actual["DEPENDENCIES.json"]
    need(digest(dependencies_raw) == carry["dependencies_sha256"]
         and checked_read(repo, carry["dependencies_path"], digest) == dependencies_raw,
         "Published dependency carrier map differs")
    original_expected = {"parts_sha256": "24d7e3759ccf23f8bc3e0cec9b7f5a6a433b922909e8eb9af8ebe68797356837",
        "archive_sha256": "315fef7cd43e90ca984cdab3358ca7e6ddb177d1fe5ed43f28533a646516f044",
        "archive_bytes": 9653252, "part_count": 33, "members": 119, "expanded_bytes": 31869957}
    recovered_expected = {"parts_sha256": "a8452eff2f76e444c4ee5683bed7c44b8c72603eac9d92032f5477357cadad85",
        "archive_sha256": "fccef1b3ec5794329d4b49e4c4530c8cfff6dcc6de5de3633e5fb09e17f36fd9",
        "archive_bytes": 5561815, "part_count": 19, "members": 356, "expanded_bytes": 17472941}
    original_members = git_carrier(repo, carry["dependency_carriers"]["original11"], original_expected, git, digest)
    recovered_members = git_carrier(repo, carry["dependency_carriers"]["recovered32"], recovered_expected, git, digest)
    core_raw = checked_read(output, "accepted_products.zip", digest, plan["extension"]["archive_sha256"])
    core_members = members(core_raw, 64, 5814501)
    dependency_result = validate_dependency_context(run, original_members, recovered_members, core_members,
                                                   prior["actual_accepted_object_keys"], gate, digest)
    (output / "carry18-products.zip").write_bytes(archive)
    for name in ["run.json", "canonical.json", "rules.json"]:
        (output / ("carry18-" + name)).write_bytes(actual[name])
    (output / "carry18-dependency-validation.json").write_text(json.dumps(dependency_result, indent=2, sort_keys=True) + "\n")
    return {"status": "ACCEPTED_EXACT_CARRY_SOURCE_REUSE", "source_commit": PROOF_SOURCE,
            "checkpoint_commit": CHECKPOINT, "canonical_sha256": carry["canonical_sha256"],
            "run_sha256": carry["run_sha256"], "product_archive_sha256": ARCHIVE_SHA,
            "new_accepted_keys": replay["accepted_module_keys"], "additional_endpoints": 18,
            "dependency_context": dependency_result, "fresh_main_closure_sources_checked": 51,
            "new_proof_commands": 0, "p196_resolved": False}


def validate_dependency_context(run, original_members, recovered_members,
                                core_members, core_keys, gate, digest):
    """Bind the carry run's 49 existing dependencies using in-memory bytes.

    The caller binds the carry receipt and carrier archives to immutable hashes
    before constructing these member maps.  core_members and core_keys must be
    the six-module carrier and keys already validated by extension().
    This function performs no filesystem, network, compiler, or checker calls
    and does not mutate its inputs.  The original11 carrier has no Lean source
    files: those source hashes are bound through its actual receipts and the
    original report.  The caller separately checks the fresh-main source tree.
    """
    import json

    def need(ok, message):
        if not ok:
            raise ValueError("Carry dependency context: " + message)

    def record(members, name):
        return json.loads(members[name])

    suffixes = (".olean", ".olean.hash", ".ilean", ".ilean.hash",
                ".trace", ".c", ".c.hash")

    def products(members, module, prefix="", lake=".lake"):
        stem = module.replace(".", "/")
        bodies, pins, paths = {}, {}, {}
        for suffix in suffixes:
            section = "ir" if suffix in (".c", ".c.hash") else "lib/lean"
            path = prefix + "lean/" + lake + "/build/" + section + "/" + stem + suffix
            raw = members[path]
            bodies[suffix] = raw
            pins[suffix] = {"bytes": len(raw), "sha256": digest(raw)}
            paths[suffix] = path
        key = digest(gate.TOOLCHAIN.encode() + bodies[".olean"] + bodies[".trace"])
        need(pins == run["all_dependency_facets"][module], "actual facets differ: " + module)
        need(key == run["all_dependency_keys"][module], "actual object/trace key differs: " + module)
        return key, pins, paths

    def successful_log(members, prefix, stage, status):
        raw = members[prefix + stage["log"]]
        need(stage["status"] == status and stage["returncode"] == 0
             and stage["timed_out"] is False and stage["interrupted"] is False
             and stage["log_bytes"] == len(raw) and stage["log_sha256"] == digest(raw),
             "recorded command or log did not pass: " + stage["log"])

    need(len(original_members) == 119 and len(recovered_members) == 356
         and len(core_members) == 64, "unexpected carrier member counts")
    manifest = record(original_members, "manifest.json")
    report_path = "provenance/original_92af_verification.json"
    report_hash = digest(original_members[report_path])
    report = record(original_members, report_path)
    need(report_hash == gate.OLD_REPORT == manifest["original_report_sha256"],
         "original full report hash differs")
    need(report["status"] == "passed" and not report["errors"]
         and report["source_commit"] == "92af573a93dc23479019fd189ca711318fb086a1"
         and report["mode"] == "full" and report["toolchain"] == gate.TOOLCHAIN
         and report["compiler_version"] == gate.COMPILER_VERSION
         and set(report["allowed_axioms"]) == gate.ALLOWED,
         "original full report contract differs")
    replay = report["phases"]["kernel_replay"]
    need(replay["status"] == "passed" and not replay["errors"]
         and replay["incomplete_count"] == 0, "original replay report is incomplete")
    historical_keys = replay["accepted_module_keys"]
    historical_sources = report["source_modules_sha256"]
    core_canonical = record(core_members, "original/canonical.json")
    for field in ("toolchain", "compiler_version", "verification_script_sha256",
                  "verification_support_sha256", "allowed_axioms"):
        need(report[field] == core_canonical[field], "historical/core policy differs: " + field)

    source_map = record(recovered_members, "source_hashmap.json")
    recovered_state = record(recovered_members, "prerequisite_reconstruction.json")
    recovered_run = record(recovered_members, "run.json")
    original_names = set(manifest["complete_modules"])
    recovered_names = set(source_map["modules"])
    core_names = set(core_keys)
    expected_core = set(gate.MODULES) | {
        "P196.K1Finite.ParityFlipRows", "P196.K1Finite.CentreDisplacement"}
    need(manifest["schema"] == "r68-carry-accepted-dependency-inputs-v1"
         and manifest["new_native_commands"] == 0
         and len(original_names) == len(manifest["complete_modules"]) == 11
         and source_map["module_count"] == len(recovered_names) == 32
         and core_names == expected_core and len(core_names) == 6,
         "wrong original11/recovered32/core6 scope")
    need(not (original_names & recovered_names or original_names & core_names
              or recovered_names & core_names), "dependency carriers overlap")
    names = original_names | recovered_names | core_names
    need(len(names) == 49 and names == set(run["all_dependency_keys"])
         == set(run["all_dependency_facets"])
         == set(run["source_sha256"]) - set(run["new_modules"]),
         "actual prior dependency scope differs")
    need(core_keys == run["core_acceptance"]["accepted_module_keys"],
         "actual carry receipt changes the accepted core keys")
    need(source_map["historical_report_sha256"] == report_hash
         and source_map["run_receipt_sha256"] == digest(recovered_members["run.json"])
         and source_map["source_commit"] == recovered_run["source_commit"]
         and source_map["source_run"] == 51667300680,
         "recovered source map is not bound to its actual run")
    need(recovered_state["status"] == "passed"
         and recovered_run["prerequisite_reconstruction_sha256"]
         == digest(recovered_members["prerequisite_reconstruction.json"])
         and set(recovered_state["modules"]) == recovered_names
         == set(recovered_state["accepted_module_keys"])
         and recovered_state["all_dependency_keys"] == recovered_run["all_dependency_keys"]
         == run["all_dependency_keys"]
         and recovered_state["all_dependency_facets"] == recovered_run["all_dependency_facets"]
         == run["all_dependency_facets"], "actual recovered dependency context differs")
    protected = {name: run["all_dependency_keys"][name] for name in original_names | core_names}
    need(recovered_state["protected_module_keys"] == protected,
         "recovery changed the prior original11/core6 context")

    runtime = record(original_members, "provenance/peer57/evidence/runtime-receipt.json")
    checker = record(original_members, "provenance/peer57/workflow-provenance/checker-provenance.json")
    inputs = record(original_members, "provenance/peer57/evidence/input-manifest.json")
    need(runtime["workflow_run_id"] == "51653028348"
         and runtime["install_provenance"]["actual_lean_version"] == gate.COMPILER_VERSION
         and runtime["checker_source_commit"] == checker["checker_source_commit"]
         == run["checker_source_commit"] == gate.CHECKER_COMMIT
         and runtime["checker_binary"]["sha256"] == checker["checker_binary_sha256"]
         == run["checker_binary_sha256"]
         and runtime["checker_build_log_sha256"] == checker["checker_build_log_sha256"]
         and checker["status"] == "BUILT_FROM_PINNED_OFFICIAL_SOURCE"
         and inputs["source_commit"] == report["source_commit"]
         and inputs["toolchain"] == gate.TOOLCHAIN,
         "actual peer57 runtime/checker provenance differs")

    verified_keys, verified_sources, peer57_names = {}, {}, set()
    incoming = "P196.Foundations.IncomingCarry"
    need(incoming in original_names, "IncomingCarry is absent from original11")
    for name in sorted(original_names):
        info = manifest["modules"][name]
        key, facets, paths = products(original_members, name)
        need(info["status"] == "complete" and info["accepted_key"] == key
             and info["source_sha256"] == run["source_sha256"][name] == historical_sources[name]
             and info["files"] == {paths[suffix]: facets[suffix] for suffix in suffixes},
             "original carrier source/product binding differs: " + name)
        if name == incoming:
            need(info["acceptance_run"] == 51571338698
                 and info["acceptance_artifact"] == 17764252756
                 and key == historical_keys[name], "IncomingCarry original accepted key differs")
        else:
            receipt_path = "provenance/peer57/receipts/" + name + ".json"
            receipt = record(original_members, receipt_path)
            stage = receipt["replay"]
            successful_log(original_members, "provenance/peer57/", stage, "PASSED")
            need(info["acceptance_run"] == 51653028348 and info["acceptance_artifact"] == 17795473441
                 and receipt["module"] == name and receipt["status"] == "FRESH_OBJECT_OFFICIALLY_REPLAYED"
                 and receipt["fresh_kernel_key"] == key
                 and receipt["source_sha256"] == info["source_sha256"]
                 == inputs["modules"][name]["source_sha256"]
                 and receipt["historical_kernel_key"] == historical_keys[name]
                 == inputs["modules"][name]["accepted_kernel_key"]
                 and receipt["historical_key_is_not_acceptance_evidence"] is True
                 and receipt["object_sha256"] == facets[".olean"]["sha256"]
                 and receipt["trace_sha256"] == facets[".trace"]["sha256"]
                 and receipt["checker_source_commit"] == gate.CHECKER_COMMIT
                 and receipt["checker_binary_sha256"] == runtime["checker_binary"]["sha256"]
                 and stage["log"] == "logs/" + name + ".replay.log"
                 and stage["command"] == [runtime["lean_binary"]["path"].rsplit("/", 1)[0] + "/lake",
                                           "env", runtime["checker_binary"]["path"], "--verbose", name],
                 "actual peer57 official receipt differs: " + name)
            peer57_names.add(name)
        verified_keys[name], verified_sources[name] = key, info["source_sha256"]
    need(len(peer57_names) == 10 and {
        "provenance/peer57/receipts/" + name + ".json" for name in peer57_names}
        == {path for path in original_members if path.startswith("provenance/peer57/receipts/")},
        "wrong peer57 receipt set")

    for name in sorted(recovered_names):
        receipt = record(recovered_members, "prerequisites/receipts/" + name + ".json")
        key, facets, _ = products(recovered_members, name, "files/")
        source_path = "files/lean/" + name.replace(".", "/") + ".lean"
        raw = recovered_members[source_path]
        source = source_map["modules"][name]
        acceptance = receipt["acceptance"]
        need(receipt == recovered_state["modules"][name]
             and receipt["schema"] == "r68-carry-prerequisite-v1" and receipt["module"] == name
             and receipt["toolchain"] == gate.TOOLCHAIN and receipt["facets"] == facets
             and receipt["key"] == acceptance["key"] == recovered_state["accepted_module_keys"][name]
             == historical_keys[name] == key
             and acceptance["kind"] == "historical-key-reuse"
             and acceptance["provenance"] == {"kind": "original-official-acceptance",
                                               "report_sha256": report_hash, "run": 51571338698}
             and source["archive_path"] == source_path
             and source["repo_path"] == source_path[len("files/"):]
             and source["bytes"] == len(raw)
             and source["sha256"] == digest(raw) == receipt["source_sha256"]
             == run["source_sha256"][name] == recovered_run["source_sha256"][name]
             == historical_sources[name], "recovered historical source/key/receipt differs: " + name)
        build = receipt["build"]
        need(build == recovered_state["commands"][name + ".build"]
             and build["command"] == ["lake", "build", name], "recovered build receipt differs: " + name)
        successful_log(recovered_members, "prerequisites/logs/", build, "passed")
        verified_keys[name], verified_sources[name] = key, digest(raw)

    core_run = record(core_members, "original/run.json")
    for name in sorted(core_names):
        key, _, _ = products(core_members, name, "files/", "lake")
        raw = core_members["files/lean/" + name.replace(".", "/") + ".lean"]
        need(key == core_keys[name]
             and digest(raw) == core_run["source_sha256"][name] == run["source_sha256"][name],
             "previously validated core source/product differs: " + name)
        verified_keys[name], verified_sources[name] = key, digest(raw)

    need(verified_keys == run["all_dependency_keys"] and len(verified_sources) == 49,
         "incomplete final dependency binding")
    return {"status": "VERIFIED_EXISTING_DEPENDENCY_CONTEXT", "module_count": 49,
            "facet_count": 49 * len(suffixes), "original_carrier_modules": 11,
            "recovered_carrier_modules": 32, "previously_validated_core_modules": 6,
            "peer57_official_replay_receipts": len(peer57_names),
            "recovered_historical_key_reuse_receipts": len(recovered_names),
            "source_byte_hashes_recomputed": 38, "source_hash_bindings": 49,
            "original_report_sha256": report_hash,
            "recovered_run_sha256": digest(recovered_members["run.json"]),
            "recovered_prerequisite_receipt_sha256": digest(recovered_members["prerequisite_reconstruction.json"]),
            "accepted_module_keys": verified_keys, "source_sha256": verified_sources,
            "intake_native_commands": 0}
