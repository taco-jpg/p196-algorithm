"""Strict readers for genuine source-bound finite certificate artifacts.
These routines never invoke Lean or manufacture an acceptance ledger.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

SHA256 = re.compile(r"[0-9a-f]{64}")
PHASES = ("compile", "fresh_official_kernel_replay", "axiom_audit")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def strict_json(path):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def constant(value):
        raise ValueError("Non-finite JSON constant: " + value)
    return json.loads(Path(path).read_text(), object_pairs_hook=pairs,
                      parse_constant=constant)

def checked_file(root, relative):
    root = Path(root).resolve()
    relative = PurePosixPath(str(relative))
    require(not relative.is_absolute() and ".." not in relative.parts
            and "\\" not in str(relative), "Unsafe artifact path")
    path = root.joinpath(*relative.parts)
    require(path.resolve().is_relative_to(root), "Artifact path escaped root")
    current = path
    while current != root:
        require(not current.is_symlink(), "Artifact contains a symlink")
        current = current.parent
    require(path.is_file(), "Missing artifact file: " + str(relative))
    return path

def extract_zip(archive, destination, expected_sha256, *, max_bytes=2_000_000_000,
                max_files=20000):
    require(SHA256.fullmatch(expected_sha256) is not None, "Missing archive digest")
    require(digest(archive) == expected_sha256, "ZIP digest mismatch")
    destination = Path(destination)
    require(not destination.exists(), "Extraction destination already exists")
    with zipfile.ZipFile(archive) as bundle:
        infos = bundle.infolist()
        require(len(infos) <= max_files, "Excessive ZIP entry count")
        require(sum(row.file_size for row in infos) <= max_bytes, "Excessive ZIP size")
        seen = set()
        for row in infos:
            path = PurePosixPath(row.filename)
            require(row.filename and not path.is_absolute()
                    and ".." not in path.parts and "\\" not in row.filename
                    and "\x00" not in row.filename, "Unsafe ZIP member")
            normalized = path.as_posix().rstrip("/")
            require(normalized not in seen, "Duplicate ZIP member")
            seen.add(normalized)
            kind = stat.S_IFMT(row.external_attr >> 16)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "Non-regular ZIP member")
            require(not row.flag_bits & 1, "Encrypted ZIP member")
        destination.mkdir(parents=True)
        for row in infos:
            path = destination.joinpath(*PurePosixPath(row.filename).parts)
            if row.is_dir():
                path.mkdir(parents=True, exist_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                with bundle.open(row) as source, path.open("xb") as target:
                    while block := source.read(1024 * 1024):
                        target.write(block)
    return destination

def package_manifest(root):
    root = Path(root)
    records = []
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "Symlink in extracted artifact")
        if path.is_file():
            records.append({"path": path.relative_to(root).as_posix(),
                            "bytes": path.stat().st_size, "sha256": digest(path)})
    return sorted(records, key=lambda row: row["path"])

def unchanged_package(root, records):
    require(package_manifest(root) == records, "Imported evidence changed after intake")

def validate_extracted_zip(archive, directory):
    """Bind extracted records to the digest-pinned archive, not mutable inventory."""
    expected = []
    with zipfile.ZipFile(archive) as bundle:
        seen = set()
        for info in bundle.infolist():
            name = PurePosixPath(info.filename)
            require(not name.is_absolute() and ".." not in name.parts
                    and "\\" not in info.filename, "Unsafe archived path")
            normalized = name.as_posix().rstrip("/")
            require(normalized not in seen, "Duplicate archived path")
            seen.add(normalized)
            require(stat.S_IFMT(info.external_attr >> 16) in
                    (0, stat.S_IFREG, stat.S_IFDIR), "Non-regular archived member")
            if info.is_dir():
                continue
            with bundle.open(info) as stream:
                checksum = hashlib.file_digest(stream, "sha256").hexdigest()
            expected.append({"path": normalized, "bytes": info.file_size, "sha256": checksum})
    require(sorted(expected, key=lambda row: row["path"]) == package_manifest(directory),
            "Extracted artifact differs from its pinned ZIP")

def validate_artifact_metadata(row, expected):
    for key in ("id", "name", "size_in_bytes"):
        if key in expected:
            require(row.get(key) == expected[key], "Wrong artifact " + key)
    require(row.get("expired") is False, "Artifact expired or lacks expiry state")
    run = row.get("workflow_run", {})
    require(str(run.get("id")) == str(expected["run_id"]), "Wrong artifact run")
    require(run.get("head_sha") == expected["source_commit"], "Wrong artifact source commit")
    value = row.get("digest", "")
    require(value.startswith("sha256:") and SHA256.fullmatch(value[7:]) is not None,
            "Artifact has no SHA256 digest")
    if expected.get("zip_sha256"):
        require(value[7:] == expected["zip_sha256"], "Wrong pinned artifact digest")
    return value[7:]

def protected_from_plan(plan):
    result = dict(plan["protected_sha256"])
    result.update({path: {"git_blob": blob}
                   for path, blob in plan["protected_git_blobs"].items()})
    return result

def validate_checker(checker, plan):
    for key in ("repository", "tag", "commit"):
        require(checker.get(key) == plan["official_checker"][key], "Wrong official checker " + key)
    require(SHA256.fullmatch(checker.get("executable_sha256", "")) is not None,
            "Missing checker executable digest")
    executable = checker.get("executable", "")
    require(executable.endswith("/.lake/lean4checker/.lake/build/bin/lean4checker"),
            "Wrong checker executable path")
    require(checker.get("invocation") == ["lake", "env", executable],
            "Nonstandard official checker invocation")
    require(checker.get("fresh_process_per_selected_module") is True,
            "Checker was not fresh per selected module")
    require(checker.get("ledger_used_or_written") is False, "Checker ledger was used")

def validate_process(package, phase_dir, inline, limits, command=None):
    folder = Path(package) / phase_dir
    actual = strict_json(checked_file(folder, "process.json"))
    require(actual == inline, "Phase receipt differs from process record: " + phase_dir)
    require(actual.get("status") == "passed" and actual.get("returncode") == 0
            and actual.get("wall_timeout") is False
            and actual.get("fresh_process") is True
            and actual.get("bad_proof_output") is False,
            "Phase did not complete successfully: " + phase_dir)
    require(actual.get("limits") == limits, "Wrong process resource limits")
    require(actual.get("started_at_utc") and actual.get("completed_at_utc"),
            "Incomplete process timestamps")
    require(isinstance(actual.get("pid"), int) and actual["pid"] > 0, "No process identity")
    if command is not None:
        require(actual.get("command") == command, "Unexpected phase command: " + phase_dir)
    for filename, key in (("stdout.log", "stdout_sha256"),
                          ("stderr.log", "stderr_sha256"),
                          ("resources.log", "resources_sha256")):
        path = checked_file(folder, filename)
        require(SHA256.fullmatch(actual.get(key, "")) is not None
                and digest(path) == actual[key], "Phase log digest mismatch: " + phase_dir)
    output = (checked_file(folder, "stdout.log").read_text(errors="replace")
              + checked_file(folder, "stderr.log").read_text(errors="replace"))
    require(re.search(r"sorryAx|declaration uses ['\u2018]sorry['\u2019]", output) is None,
            "Forbidden proof output")
    return output

def validate_preparation(package, finite, plan):
    package = Path(package)
    receipt = strict_json(checked_file(package, "receipt.json"))
    require(receipt.get("status") == "ready", "Shard preparation was not ready")
    for key in ("run_id", "run_attempt"):
        require(str(receipt.get(key)) == str(finite[key]), "Wrong preparation " + key)
    require(receipt.get("source_commit") == finite["source_commit"],
            "Preparation source commit mismatch")
    require(receipt.get("plan_sha256") == finite["plan_sha256"], "Preparation plan mismatch")
    require(receipt.get("driver_sha256") == finite["driver_sha256"], "Preparation driver mismatch")
    require(receipt.get("protected_inputs") == protected_from_plan(plan),
            "Preparation protected inputs mismatch")
    validate_checker(receipt.get("checker", {}), plan)
    limits = {key: plan["limits"][key] for key in
              ("address_space_bytes", "cpu_seconds", "wall_seconds")}
    for name in ("compiler", "commit", "checker/revision", "checker/source_status",
                 "checker/build_library", "checker/build_executable", "checker/standard_smoke"):
        record = strict_json(checked_file(package / name, "process.json"))
        expected_commands = {
            "compiler": ["lake", "env", "lean", "--version"],
            "commit": ["git", "rev-parse", "HEAD"],
            "checker/revision": ["git", "rev-parse", "HEAD"],
            "checker/source_status": ["git", "status", "--porcelain", "--untracked-files=no"],
            "checker/build_library": ["lake", "build", "Lean4Checker"],
            "checker/build_executable": ["lake", "build", "lean4checker"],
            "checker/standard_smoke": receipt["checker"]["invocation"] + ["Init.Prelude"]}
        output = validate_process(package, name, record, limits, expected_commands[name])
        if name == "compiler":
            require(re.search(r"\bversion 4\.19\.0(?:\b|,)", output) is not None,
                    "Wrong upstream compiler version")
            require(receipt.get("compiler_version") == output.strip(),
                    "Compiler version receipt mismatch")
        elif name == "commit":
            require(output.strip() == finite["source_commit"], "Upstream HEAD mismatch")
        elif name == "checker/revision":
            require(output.strip() == plan["official_checker"]["commit"],
                    "Checker Git revision mismatch")
        elif name == "checker/source_status":
            require(not output.strip(), "Checker source tree was modified")
        elif name == "checker/standard_smoke":
            require(record["command"] == receipt["checker"]["invocation"] + ["Init.Prelude"],
                    "Wrong checker smoke command")
    require(SHA256.fullmatch(receipt.get("compiler_executable_sha256", "")) is not None,
            "No upstream compiler digest")
    rules_path = checked_file(package, "rules.json")
    require(digest(rules_path) == receipt.get("rules_report_sha256"), "Rules report hash mismatch")
    rules = strict_json(rules_path)
    require(rules.get("status") == "passed" and rules.get("mode") == "rules-only"
            and rules.get("phases", {}).get("rules", {}).get("status") == "passed",
            "Upstream source rules failed")
    recovery = receipt.get("dependency_recovery", {})
    require(recovery.get("status") == "complete" and not recovery.get("failed")
            and recovery.get("ledger_written") is False
            and recovery.get("new_kernel_acceptances_claimed") is False,
            "Upstream recovery is incomplete or claims fabricated acceptance")
    return receipt

def validate_snapshot_shape(snapshot, module):
    require(isinstance(snapshot, list) and snapshot, "Empty dependency snapshot")
    names = [row.get("module") for row in snapshot]
    require(len(set(names)) == len(names) and names[-1] == module,
            "Duplicate or misplaced dependency snapshot module")
    for row in snapshot:
        fields = {"module", "source_sha256", "imports"}
        if row["module"] != module:
            fields |= {"olean_sha256", "trace_sha256"}
        require(set(row) == fields, "Unexpected dependency snapshot fields")
        require(SHA256.fullmatch(row["source_sha256"]) is not None, "Invalid snapshot source digest")
        require(isinstance(row["imports"], list)
                and len(set(row["imports"])) == len(row["imports"]), "Invalid dependency import list")
        if row["module"] != module:
            require(SHA256.fullmatch(row["olean_sha256"]) is not None,
                    "Missing dependency object digest")
            require(row["trace_sha256"] is None
                    or SHA256.fullmatch(row["trace_sha256"]) is not None,
                    "Invalid dependency trace digest")

def validate_module_receipt(package, preparation_package, preparation, entry,
                            finite, plan, foundation, shard):
    package = Path(package)
    receipt = strict_json(checked_file(package, "receipt.json"))
    require(receipt.get("schema") == 1 and receipt.get("status") == "passed",
            "Module receipt did not pass")
    require(receipt.get("module") == entry["module"], "Wrong receipt module")
    require(receipt.get("source_sha256") == entry["source_sha256"], "Wrong receipt source")
    require(receipt.get("exact_endpoints") == entry["endpoints"], "Wrong exact endpoints")
    require(receipt.get("source_commit") == finite["source_commit"], "Wrong receipt source commit")
    require(receipt.get("shard") == shard and preparation.get("shard") == shard,
            "Receipt belongs to a different shard")
    require(receipt.get("plan_sha256") == finite["plan_sha256"], "Wrong receipt plan")
    require(receipt.get("preparation_receipt_sha256")
            == digest(checked_file(preparation_package, "receipt.json")),
            "Wrong preparation receipt hash")
    require(receipt.get("protected_inputs") == protected_from_plan(plan),
            "Module protected inputs mismatch")
    require(receipt.get("checker") == preparation["checker"], "Checker changed after preparation")
    validate_checker(receipt["checker"], plan)
    require(receipt.get("fresh_replay_required") is True
            and receipt.get("ledger_written") is False
            and receipt.get("aggregate_budget_acceptance_claimed") is False,
            "Incorrect historical acceptance scope")
    require(receipt.get("source_origin") == {key: entry[key] for key in
            ("origin_commit", "origin_path", "git_blob")}, "Source origin mismatch")
    source = checked_file(package, "source/" + entry["path"])
    require(digest(source) == entry["source_sha256"], "Packaged source hash mismatch")
    relative = foundation.module_rel(entry["module"], ".olean")
    obj = checked_file(package, (Path("object") / relative).as_posix())
    require(digest(obj) == receipt.get("olean_sha256")
            == receipt.get("available_olean_sha256"), "Object digest mismatch")
    phases = receipt.get("phases", {})
    require(set(phases) == set(PHASES), "Missing or unexpected verification phase")
    limits = {key: plan["limits"][key] for key in
              ("address_space_bytes", "cpu_seconds", "wall_seconds")}
    cwd = phases["compile"].get("cwd", "")
    require(cwd.endswith("/lean"), "Unexpected upstream Lean working directory")
    obj_dest = str(Path(cwd) / ".lake/build/lib/lean" / relative)
    compile_command = ["lake", "env", "lean", "-j1", "-D", "Elab.async=false",
                       "-o", obj_dest, str(foundation.module_rel(entry["module"]))]
    validate_process(package, "compile", phases["compile"], limits, compile_command)
    require(phases["fresh_official_kernel_replay"].get("cwd") == cwd,
            "Replay working directory changed")
    validate_process(package, "replay", phases["fresh_official_kernel_replay"], limits,
                     receipt["checker"]["invocation"] + [entry["module"]])
    audit_file = checked_file(package, "Audit.lean")
    expected_audit = ("import " + entry["module"] + "\n"
                      + "".join("#print axioms " + e + "\n" for e in entry["endpoints"]))
    require(audit_file.read_text() == expected_audit, "Audit source differs from exact endpoints")
    audit = phases["axiom_audit"]
    require(audit.get("cwd") == cwd, "Audit working directory changed")
    command = audit.get("command", [])
    require(len(command) == 7 and command[:6]
            == ["lake", "env", "lean", "-j1", "-D", "Elab.async=false"]
            and Path(command[-1]).name == "Audit.lean", "Unexpected audit command")
    audit_text = validate_process(package, "audit", audit, limits, command)
    observed = foundation.parse_axioms(audit_text, entry["endpoints"], plan["allowed_axioms"])
    require(observed == receipt.get("observed_axioms"), "Axiom receipt/log mismatch")
    before_path = checked_file(package, "dependency_snapshot_before.json")
    before = strict_json(before_path)
    after = strict_json(checked_file(package, "dependency_snapshot_after.json"))
    require(digest(before_path) == receipt.get("dependency_snapshot_sha256"),
            "Dependency snapshot digest mismatch")
    validate_snapshot_shape(before, entry["module"])
    require(before == after, "Before/after dependency snapshots differ")
    require(before[-1]["source_sha256"] == entry["source_sha256"],
            "Selected source differs from dependency snapshot")
    return {"module": entry["module"], "source_sha256": entry["source_sha256"],
            "olean_sha256": receipt["olean_sha256"], "trace_sha256": None,
            "object_path": str(obj), "package": str(package),
            "receipt_sha256": digest(package / "receipt.json"),
            "package_manifest": package_manifest(package),
            "snapshot": before, "observed_axioms": observed,
            "source_commit": finite["source_commit"], "shard": shard,
            "reuse_status": "genuine_historical_source_bound_receipt",
            "fresh_replay_in_aggregate_job": False}

def require_same_snapshot(expected, restored):
    require(expected == restored, "Historical snapshot differs from restored source/object closure")

def unique_imports(records, expected_modules):
    grouped = {}
    for record in records:
        module = record["module"]
        if module in grouped:
            for field in ("source_sha256", "olean_sha256", "trace_sha256", "snapshot"):
                require(grouped[module][field] == record[field],
                        "Conflicting shard evidence for " + module)
        else:
            grouped[module] = record
    require(set(grouped) == set(expected_modules), "Incomplete or extra imported module set")
    return grouped


