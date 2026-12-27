#!/usr/bin/env python3
"""Materialize admitted Git objects and invoke one isolated evidence packager.

Root binds the complete original full evidence before any execution. This
controller does not acquire provider artifacts, rerun Lean, or publish a candidate.
"""
from pathlib import Path
import argparse, ast, datetime, hashlib, json, os, re, stat, sys, time, types

TRANSPORT_SHA256 = "7352309a74c2f9353a3ff9f1b506463a3c15acb6df7709c68d17bb63774eb524"
HELPER = {
    "bytes": 172480,
    "sha256": "6b22d520f80179884098e0fda46c0bf662391b2e11f74069bb0f5d91a4746d8a",
    "git_blob": "317707ddbf4dee3dc262784d8b399ae26d4bf331"
}
BASE_COMMIT = "b1e3256cd05f573762fefa5334cecea0c20a0251"
BASE_TREE = "b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6"
FULL_PRODUCER_MANIFEST = {
    "git_blob": "6f91def231e7c8e2e5ab35a0345bbcdbabd4d12e",
    "bytes": 19587,
    "sha256": "3ed9ca7d2f027d9fcb28ae5293006f99b5f770a9e05f408b4ae64cee74e16926"
}
FULL_PRODUCER_CONTRACT = {
    "git_blob": "9a469019bf96809e8540aece2872baaa57dc1110",
    "bytes": 25230,
    "sha256": "91124f50e8f421d844ad4bfce183dd314f3ae91bb535976f7196c484b0b39c03"
}
COMPILER_POLICY = {
    "schema_version": 1,
    "policy_id": "lean419-compiler-explicit-j1-v1",
    "compiler_argv_prefix": ["-j1"],
    "checker_argv_prefix": [],
    "competing_thread_options": "rejected-before-native",
    "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087",
    "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"
}
FULL_ORIGINAL_ROLES = set(["job-started.json","compiler-policy-tests-phase.json","compiler-policy-tests-phase.log","compiler-policy-tests.json","cache-preflight.json","cache-preflight.log","cache-source-check.json","literal-audits-before.json","runtime-setup.json","runtime-setup.log","runtime/runtime-preparation.json","source-before-phase.json","source-before-phase.log","source-before.json","canonical-verification.json","canonical-verification.log","one-low-full-type-audit.json","one-low-full-type-audit.log","final-report-binding.json","final-report-binding.log","final-full-gate.json","cache-save-phase.json","cache-save-phase.log","cache-save-guard.json","job-outcomes.json","literal-audit-originals/prior-source-after.json","literal-audit-originals/one-low-contract.json","literal-audit-originals/incoming-phase.json","literal-audit-originals/incoming.log","literal-audit-originals/twelve-phase.json","literal-audit-originals/twelve.log","literal-audit-originals/fourteen-phase.json","literal-audit-originals/fourteen.log","literal-audit-originals/independent-acceptance.json","literal-audit-originals/root-acceptance.json","provider-run","provider-job","original-zip","member-manifest","cache-metadata-request.json","cache-metadata-response.body","cache-metadata-preflight.json","cache-metadata-phase.json","cache-metadata-phase.log","progress-restored-cache-marker.json","progress-restored-census.json","progress-restored-p196-runtime-binding.json","donor/member-inventory.json","donor/cache-save-guard.json","donor/cache-source-check.json","donor/source-before.json","donor/runtime-preparation.json","donor/final-verification.json","donor/canonical-verification.json","donor/cache-save-phase.json","donor/job-outcomes.json","donor/final-binding.json"])
FULL_OPTIONAL_ORIGINAL_ROLE = "progress-restored-kernel-replay-ok.json"
THREE_PRODUCER_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_OUTPUT_CONTRACT = json.loads(r'''{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"}''')
THREE_TARGET_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_SELECTION = json.loads(r'''{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"}''')
THREE_CANDIDATE = json.loads(r'''{"commit":"8df2161cb63749e8891d6b88507b427410fda83d","tree":"e36401a77da24d1c9c29af4f13d60964a42970d7"}''')
THREE_ARTIFACT_ROLES = json.loads(r'''["job-started.json","delta-admission.json","cache-source-check.json","delta-source-before.json","delta-source-after.json","delta-verification.json","runtime/runtime-preparation.json","step-outcomes.json","control-admission.json","control-admission.log","synthetic-delta-policy-tests.json","synthetic-delta-policy-tests.log","source-cache-preflight.json","source-cache-preflight.log","elan-install.json","elan-install.log","runtime-setup.json","runtime-setup.log","source-before.json","source-before.log","canonical-verification.json","canonical-verification.log","nine-corridor-full-type-audit.json","nine-corridor-full-type-audit.log","eight-departure-full-type-audit.json","eight-departure-full-type-audit.log","odd-departure-full-type-audit.json","odd-departure-full-type-audit.log","source-after.json","source-after.log"]''')
THREE_CONTROLLER_ROLES = json.loads(r'''["binding.json","plan.json","selection.json","source-correspondence.json","source-review.json","input-review.json","authority.json","lease-proof.json","component-review-00.json","candidate-review.json","candidate-adoption.json"]''')
MAX_MATERIALIZATION_ROLES = 161
MAX_PART = 4 * 1024 * 1024
MAX_INPUTS = 512 * 1024 * 1024
START = time.monotonic()
DESTINATION = None
T = None


def require(value, message):
    if not value:
        raise ValueError(message)


def deadline():
    require(time.monotonic() - START < 480, "Materialization deadline reached")


def literal_write(path, raw, mode=0o600):
    require(path.parent.resolve() == path.parent, "Redirected output parent")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    os.fchmod(fd, mode)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    require(T.read(path, max(len(raw), 1)) == raw, "Literal output readback differs")
    return {"path": str(path), **T.pin(raw)}


def document(name, value):
    return literal_write(DESTINATION / name, T.encoded(value))


def source_module():
    global T
    source = Path(__file__).absolute().parent
    helper = source / "preserve_outputs.py"
    require(source.resolve() == source and not helper.is_symlink(), "Redirected source")
    before = helper.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
            and before.st_size <= 1024 * 1024, "Invalid custody helper")
    with os.fdopen(os.open(helper, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        raw = stream.read(1024 * 1024 + 1)
        after = os.fstat(stream.fileno())
    fields = lambda st: (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_gid,
                         st.st_nlink, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    require(fields(before) == fields(after) == fields(helper.lstat())
            and hashlib.sha256(raw).hexdigest() == TRANSPORT_SHA256,
            "Complete custody helper identity differs")
    ast.parse(raw, filename=str(helper))
    T = types.ModuleType("p196_native_hosted_custody")
    T.__file__ = str(helper)
    exec(compile(raw, str(helper), "exec"), T.__dict__)
    return T.real(source, directory=True)


def authority(binding):
    expires = datetime.datetime.fromisoformat(binding["expires_at"].replace("Z", "+00:00"))
    require(expires.tzinfo is not None and expires > datetime.datetime.now(datetime.timezone.utc),
            "Actual current Root authority is absent or expired")


def descriptor(value):
    require(isinstance(value, dict) and type(value.get("bytes")) is int
            and 0 <= value["bytes"] <= 256 * 1024 * 1024
            and isinstance(value.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value.get("git_blob"), str)
            and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
            "Complete immutable byte identity required")
    return T.triple(value)


def parts_for(entry, controller):
    descriptor(entry["identity"])
    parts = entry["parts"]
    require(isinstance(parts, list) and 1 <= len(parts) <= 128,
            "Bounded ordered immutable parts required")
    require(sum(descriptor(part)["bytes"] for part in parts) == entry["identity"]["bytes"],
            "Ordered part sizes differ from complete input")
    for part in parts:
        deadline()
        require(part["bytes"] <= MAX_PART, "One immutable part exceeds 4 MiB")
        raw = T.read(controller / "objects" / part["git_blob"], MAX_PART)
        require(T.pin(raw) == T.triple(part), "Actual controller object part differs")
        yield raw


def preview(entry, controller):
    require(entry["identity"]["bytes"] <= 1024 * 1024, "Native request exceeds 1 MiB")
    raw = b"".join(parts_for(entry, controller))
    require(T.pin(raw) == T.triple(entry["identity"]), "Complete native request differs")
    return raw


def materialize(entry, controller, path):
    expected = descriptor(entry["identity"])
    sha = hashlib.sha256()
    gh = hashlib.sha1(b"blob " + str(expected["bytes"]).encode() + b"\0")
    count = 0
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        for raw in parts_for(entry, controller):
            stream.write(raw); sha.update(raw); gh.update(raw); count += len(raw)
        stream.flush(); os.fsync(stream.fileno())
    observed = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": gh.hexdigest()}
    require(observed == expected, "Complete materialized input differs")
    before = path.lstat()
    sha, gh, count = hashlib.sha256(), hashlib.sha1(b"blob " + str(count).encode() + b"\0"), 0
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        require(T.stamp(os.fstat(stream.fileno())) == T.stamp(before), "Input readback opened changed")
        while True:
            deadline()
            block = stream.read(1024 * 1024)
            if not block:
                break
            sha.update(block); gh.update(block); count += len(block)
        require(T.stamp(os.fstat(stream.fileno())) == T.stamp(before), "Input readback changed")
    require(T.stamp(path.lstat()) == T.stamp(before)
            and {"bytes": count, "sha256": sha.hexdigest(), "git_blob": gh.hexdigest()} == expected,
            "Complete independent materialization readback differs")
    return {"role": entry["role"], "path": str(path), **expected,
            "filesystem_mode": 0o600, "ordered_parts": entry["parts"]}

def extension_roles(extension):
    require(isinstance(extension, dict)
            and extension.get("producer_manifest") == THREE_PRODUCER_MANIFEST
            and T.triple(extension["producer_contract"]) == THREE_OUTPUT_CONTRACT
            and T.triple(extension["target_manifest"]) == THREE_TARGET_MANIFEST
            and T.triple(extension["selection"]) == THREE_SELECTION
            and {"commit": extension["source_commit"], "tree": extension["source_tree"]}
                == THREE_CANDIDATE,
            "Exact separately reviewed extension source/target contract required")
    ci = extension["ci"]
    require(type(extension["run_id"]) is int and extension["run_id"] > 0
            and extension["attempt"] == 1 and ci["run_id"] == extension["run_id"]
            and ci["attempt"] == 1 and ci["mode"] == "changed"
            and ci["conclusion"] == ci["job_conclusion"] == "success"
            and type(ci["job_id"]) is int and ci["job_id"] > 0
            and all(isinstance(ci[key], str) and re.fullmatch(r"[0-9a-f]{40}", ci[key])
                    for key in ("controller_commit", "controller_tree")),
            "Completed successful original extension provider binding is absent")
    originals = extension["original_evidence"]
    required = set(THREE_ARTIFACT_ROLES) | {
        "provider-run", "provider-job", "original-zip", "member-manifest"}
    required |= {"controller/" + name for name in THREE_CONTROLLER_ROLES}
    require(isinstance(originals, dict) and required <= set(originals),
            "Complete fixed original extension roles are required")
    logs = set(originals) - required
    require(0 < len(logs) <= 64 and logs == {
        "runtime/runtime-command-" + format(i, "03d") + ".log"
        for i in range(1, len(logs) + 1)},
        "Only the complete bounded original runtime command-log sequence is allowed")
    require(sum(descriptor(value)["bytes"] for value in originals.values())
            <= 256 * 1024 * 1024, "Original extension custody exceeds its finite bound")
    return originals


def extension_acceptance(extension):
    return {
        "run_id": extension["run_id"], "source_commit": THREE_CANDIDATE["commit"],
        "source_tree": THREE_CANDIDATE["tree"], "base": BASE_COMMIT,
        "producer_manifest": THREE_PRODUCER_MANIFEST,
        "producer_contract": THREE_OUTPUT_CONTRACT, "target_manifest": THREE_TARGET_MANIFEST,
        "selection": THREE_SELECTION, "source_binding": T.triple(extension["source_binding"]),
        "report": T.triple(extension["report"]), "ci": extension["ci"],
        "original_evidence": {name: T.triple(value)
                              for name, value in extension["original_evidence"].items()},
        "independent_acceptance": T.triple(extension["independent_acceptance"]),
        "native_evidence_accepted": True, "fresh_official_replays": 3,
        "accepted_unchanged_replays": 0, "audited_projects": 3,
        "audited_endpoints": 9, "literal_full_type_audits": 3,
        "compiler_policy": COMPILER_POLICY, "full_baseline_acceptance_transferred": False}


def role_descriptors(native, binding):
    require(native.get("schema") == "p196.native-evidence-packaging.request.v1"
            and set(native) == {"schema", "binding", "source_review", "input_review"},
            "Exact native packaging request required")
    b = native["binding"]
    require(b["helper_source"] == HELPER
            and b["action"] == "PACKAGE_ADMITTED_FRESH_B1E_FULL_AND_BOUND_ORDERED_EXTENSION"
            and b["scope"] == "FRESH_ISOLATED_CANDIDATE_ONLY",
            "Reviewed helper and finite action differ")
    require(b["candidate_commit"] == binding["candidate"]["commit"]
            and b["candidate_tree"] == binding["candidate"]["tree"]
            and b["repository"] == binding["paths"]["repository"]
            and b["output"] == binding["paths"]["output"]
            and b["private_runtime_root"] == binding["paths"]["private_runtime_root"]
            and b["authority"]["executor"] == binding["owner"]
            and b["authority"]["fence"] == binding["fence"]
            and b["authority"]["expires_at"] == binding["expires_at"],
            "Hosted/native candidate, paths or current authority differ")
    full = b["full"]
    require(full["source_commit"] == BASE_COMMIT and full["source_tree"] == BASE_TREE
            and full["producer_manifest"] == FULL_PRODUCER_MANIFEST
            and full["producer_contract"] == FULL_PRODUCER_CONTRACT,
            "Exact original complete-source full contract required")
    ci = full["ci"]
    require(type(full["run_id"]) is int and full["run_id"] > 0 and full["attempt"] == 1
            and ci["run_id"] == full["run_id"] and ci["attempt"] == full["attempt"]
            and ci["mode"] == "full"
            and ci["conclusion"] == ci["job_conclusion"] == "success"
            and type(ci["job_id"]) is int and ci["job_id"] > 0
            and all(isinstance(ci[key], str) and re.fullmatch(r"[0-9a-f]{40}", ci[key])
                    for key in ("controller_commit", "controller_tree")),
            "Completed successful original full provider binding is absent")
    require(set(full["original_evidence"]) in (
                FULL_ORIGINAL_ROLES, FULL_ORIGINAL_ROLES | {FULL_OPTIONAL_ORIGINAL_ROLE}),
            "Complete finite original full custody roles are required")
    extension = b.get("extension")
    extra_originals = None if extension is None else extension_roles(extension)
    result = {
        "native-request": binding["native_request"],
        "helper-source-review": native["source_review"],
        "helper-input-review": native["input_review"],
        "authority": b["authority"]["evidence"],
        "full-report": full["report"], "full-source-binding": full["source_binding"],
        "full-acceptance": full["independent_acceptance"],
    }
    aliases = {"native-request": "native-request.json",
               "helper-source-review": "helper-source-review.json",
               "helper-input-review": "helper-input-review.json", "authority": "authority.json",
               "full-report": "full-report.json", "full-source-binding": "full-source-binding.json",
               "full-acceptance": "full-acceptance.json"}
    for number, role in enumerate(sorted(full["original_evidence"])):
        name = "full-original-" + format(number, "02d")
        result[name] = full["original_evidence"][role]
        aliases[name] = name + ".bin"
    require(len(result) == 64 + int(FULL_OPTIONAL_ORIGINAL_ROLE in full["original_evidence"]),
            "Exact complete full materialization roles are required")
    if extension is not None:
        for field in ("selection", "source_binding", "producer_contract",
                      "target_manifest", "independent_acceptance", "report"):
            name = "extension-" + field
            result[name] = extension[field]
            aliases[name] = name + ".json"
        for number, role in enumerate(sorted(extra_originals)):
            name = "extension-original-" + format(number, "03d")
            result[name] = extra_originals[role]
            aliases[name] = name + ".bin"
    require(len(result) <= MAX_MATERIALIZATION_ROLES,
            "Finite exact complete original materialization bound exceeded")
    for role, value in result.items():
        descriptor(value)
        require(value["path"] == str(Path(binding["paths"]["input_root"]) / aliases[role]),
                "Only the exact admitted materialization aliases are allowed")
    return result


def admitted_inputs(native):
    b = native["binding"]
    source = T.parse(T.bound(native["source_review"]))
    require(source.get("status") == "PASS"
            and source.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_SOURCE"
            and source.get("reviewer_task") == "/root"
            and source.get("binding") == {"helper_source": HELPER, "consumers": b["consumers"]},
            "Actual independent helper SOURCE review differs")
    review = T.parse(T.bound(native["input_review"]))
    binding_sha = hashlib.sha256(json.dumps(b, sort_keys=True, separators=(",", ":"),
                                           allow_nan=False).encode()).hexdigest()
    full = b["full"]
    census = T.parse(T.bound(full["original_evidence"]["progress-restored-census.json"]))
    require(isinstance(census.get("files"), dict)
            and (FULL_OPTIONAL_ORIGINAL_ROLE in full["original_evidence"]) ==
                ("kernel-replay-ok.json" in census["files"]),
            "Conditional ledger role differs from the authenticated original census")
    accepted = {"run_id": full["run_id"], "source_commit": BASE_COMMIT,
                "source_tree": BASE_TREE, "report": T.triple(full["report"]),
                "source_binding": T.triple(full["source_binding"]), "ci": full["ci"],
                "original_evidence": {key: T.triple(value)
                                      for key, value in full["original_evidence"].items()},
                "independent_acceptance": T.triple(full["independent_acceptance"]),
                "native_evidence_accepted": True, "fresh_official_replays": 7250,
                "accepted_unchanged_replays": 0, "compiler_policy": COMPILER_POLICY}
    require(review.get("status") == "PASS"
            and review.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_INPUT"
            and review.get("reviewer_task") == "/root"
            and review.get("binding_sha256") == binding_sha
            and review.get("source_review") == T.triple(native["source_review"])
            and review.get("admitted_full") == accepted,
            "Actual independent complete-source full INPUT approval is absent or mismatched")
    extension = b.get("extension")
    if extension is None:
        require(review.get("admitted_extensions") == [],
                "Unexpected later original evidence acceptance")
    else:
        originals = extension_roles(extension)
        runtime = T.parse(T.bound(originals["runtime/runtime-preparation.json"]))
        commands = runtime.get("commands")
        require(isinstance(commands, list) and 0 < len(commands) <= 64,
                "Original extension runtime command population differs")
        expected_logs = {"runtime/runtime-command-" + format(i, "03d") + ".log"
                         for i in range(1, len(commands) + 1)}
        actual_logs = {name for name in originals if name.startswith("runtime/runtime-command-")}
        require(actual_logs == expected_logs
                and all(command.get("log") == "runtime-command-" + format(i, "03d") + ".log"
                        and command.get("status") == "passed"
                        and type(command.get("returncode")) is int and command["returncode"] == 0
                        and command.get("log_bytes") == originals[
                            "runtime/runtime-command-" + format(i, "03d") + ".log"]["bytes"]
                        and command.get("log_sha256") == originals[
                            "runtime/runtime-command-" + format(i, "03d") + ".log"]["sha256"]
                        for i, command in enumerate(commands, 1)),
                "Complete runtime command/log source correspondence differs")
        require(review.get("admitted_extensions") == [extension_acceptance(extension)],
                "Genuine separate exact extension INPUT approval is absent or mismatched")


def github_outputs(binding):
    target = Path(os.environ["GITHUB_OUTPUT"])
    require(target.is_absolute() and T.real(target) == target, "Invalid output command file")
    before = target.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid(),
            "Unowned output command file")
    values = {"candidate": binding["candidate"]["commit"],
              "candidate_path": binding["candidate_checkout_path"],
              "runtime_path": binding["paths"]["private_runtime_root"],
              "operation_id": binding["operation_id"]}
    for value in values.values():
        require(isinstance(value, str) and "\n" not in value and "\r" not in value,
                "Unsafe workflow output")
    with os.fdopen(os.open(target, os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW), "wb") as stream:
        opened = os.fstat(stream.fileno())
        require((opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino),
                "Output command file was replaced")
        stream.write("".join(key + "=" + value + "\n" for key, value in values.items()).encode())
        stream.flush(); os.fsync(stream.fileno())

def prepare(seed, seed_raw, binding, source, controller):
    global DESTINATION
    authority(binding)
    for key in ("commit", "tree"):
        require(isinstance(binding["candidate"][key], str)
                and re.fullmatch(r"[0-9a-f]{40}", binding["candidate"][key]),
                "Actual candidate identity is unbound")
    require(type(binding["candidate"]["tracked_files"]) is int
            and 0 < binding["candidate"]["tracked_files"] <= 50000,
            "Actual complete candidate source count is unbound")
    entries = binding["materialization"]
    require(isinstance(entries, list) and 64 <= len(entries) <= MAX_MATERIALIZATION_ROLES
            and len({entry["role"] for entry in entries}) == len(entries),
            "Exact bounded complete original immutable input roles are required")
    indexed = {entry["role"]: entry for entry in entries}
    require("native-request" in indexed, "Native request input absent")
    native_raw = preview(indexed["native-request"], controller)
    require(T.pin(native_raw) == T.triple(binding["native_request"]), "Native request pin differs")
    native = T.parse(native_raw)
    expected = role_descriptors(native, binding)
    require(set(indexed) == set(expected), "Materialization roles differ")
    total = 0
    for role, entry in indexed.items():
        require(set(entry) == {"role", "destination", "identity", "parts"}
                and entry["destination"] == expected[role]["path"]
                and T.triple(entry["identity"]) == T.triple(expected[role]),
                "Root-admitted input descriptor differs")
        total += entry["identity"]["bytes"]
    require(total <= MAX_INPUTS, "Finite total input size exceeded")
    workspace = T.real(os.environ["GITHUB_WORKSPACE"], directory=True)
    free = os.statvfs(workspace)
    require(free.f_bavail * free.f_frsize >= total * 3 + 256 * 1024 * 1024,
            "Insufficient space for complete materialization and custody")
    private = Path(binding["paths"]["private_runtime_root"])
    parent = private.parent
    if not parent.exists():
        parent.mkdir(mode=0o700)
    T.real(parent, directory=True)
    require(stat.S_IMODE(parent.stat().st_mode) == 0o700
            and not private.exists() and not private.is_symlink(),
            "A fresh private operation directory is required")
    private.mkdir(mode=0o700)
    for name in ("control", "inputs", "bootstrap"):
        (private / name).mkdir(mode=0o700)
    DESTINATION = private / "bootstrap"
    literal_write(DESTINATION / "seed-original.json", seed_raw)
    github_outputs(binding)
    try:
        manifest_raw = T.read(source / "source-manifest.json")
        manifest = T.parse(manifest_raw)
        for name, expected_source in manifest["files"].items():
            deadline()
            target = private / "control" / T.relative(name)
            target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            body = T.read(source / name)
            require(T.pin(body) == T.triple(expected_source), "Source member changed before copy")
            literal_write(target, body, expected_source["filesystem_mode"])
            if name.endswith(".py"):
                ast.parse(body, filename=name)
        literal_write(private / "control/source-manifest.json", manifest_raw, 0o644)
        records = [materialize(entry, controller, Path(entry["destination"])) for entry in entries]
        admitted_inputs(native)
        authority(binding)
        document("preparation-receipt.json", {
            "schema": "p196.native-evidence-hosted.materialization.v1",
            "status": "MATERIALIZED_EXACT_INPUTS_AND_AST_ONLY",
            "seed": T.pin(seed_raw), "source_manifest": T.triple(binding["source_manifest"]),
            "native_request": T.triple(binding["native_request"]), "inputs": records,
            "candidate": binding["candidate"], "candidate_checkout_not_yet_performed": True,
            "python": str(Path(sys.executable).resolve()), "native_invocations": 0,
            "full_or_composed_acceptance_inferred": False})
        return 0
    except BaseException as error:
        document("preparation-failure.json", {
            "status": "MATERIALIZATION_FAILED_PRESERVE_ALL_PARTIAL_INPUTS",
            "error_type": type(error).__name__, "error": str(error),
            "native_invocations": 0, "no_automatic_retry_or_cleanup": True})
        raise


def main():
    os.umask(0o077)
    require(sys.flags.isolated and sys.dont_write_bytecode and not sys.flags.optimize,
            "Use unoptimized isolated Python with -B")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "run", "retain"))
    parser.add_argument("--request", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    source = source_module()
    controller = T.real(source.parent.parent, directory=True)
    require(T.real(args.request) == source / "seed.json", "Only the reviewed controller seed is allowed")
    seed_raw = T.read(args.request)
    require(hashlib.sha256(seed_raw).hexdigest() == args.request_sha256, "Hosted seed changed")
    seed = T.parse(seed_raw)
    binding = T.validate_sources(seed, source, "bootstrap_native.py")
    require(T.read(source / "workflow.yml.in") ==
            T.read(controller / ".github/workflows/native-evidence-package301.yml"),
            "Activated workflow differs from the reviewed complete workflow")
    if args.mode == "prepare":
        return prepare(seed, seed_raw, binding, source, controller)
    private = T.real(binding["paths"]["private_runtime_root"], directory=True)
    require(stat.S_IMODE(private.stat().st_mode) == 0o700, "Private operation mode differs")
    require(T.read(private / "bootstrap/seed-original.json") == seed_raw, "Actual prepared seed differs")
    if args.mode == "run":
        authority(binding)
        preparation = T.parse(T.read(private / "bootstrap/preparation-receipt.json"))
        require(preparation["status"] == "MATERIALIZED_EXACT_INPUTS_AND_AST_ONLY"
                and preparation["seed"] == T.pin(seed_raw), "Genuine preparation receipt required")
        private_source = T.real(binding["paths"]["source_root"], directory=True)
        T.validate_sources(seed, private_source, "run_native_evidence.py")
        native_raw = T.bound(binding["native_request"])
        native = T.parse(native_raw)
        expected = role_descriptors(native, binding)
        for value in expected.values():
            path = Path(value["path"])
            require(path.is_file() and not path.is_symlink(), "Materialized input absent")
        admitted_inputs(native)
        literal_write(private / "bootstrap/invocation-claim.json", T.encoded({
            "schema": "p196.native-evidence-hosted.single-invocation.v1",
            "seed": T.pin(seed_raw), "native_request": T.triple(binding["native_request"]),
            "automatic_retry": False, "authority_owner": binding["owner"],
            "authority_fence": binding["fence"]}))
        program = private_source / "run_native_evidence.py"
    else:
        program = source / "preserve_outputs.py"
    argv = [sys.executable, "-I", "-B", str(program), "--request",
            str(T.real(args.request)), "--request-sha256", args.request_sha256]
    os.execve(sys.executable, argv, os.environ.copy())


if __name__ == "__main__":
    raise SystemExit(main())
