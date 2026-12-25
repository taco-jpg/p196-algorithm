#!/usr/bin/env python3
"""Resume exact original compiled4 and genuine partial ledger; no proof execution."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry"
RUNTIME = "serotine90-nine-fifteen-central-one-ancestry"
AUTHORITY_GIT = "1ea819387b2f0ce9a8c72dd1e5c1d94251488e35"
SCHEMA = "serotine90-original-central-one-resume-v1"
PREPARED = "EXACT_ORIGINAL_CENTRAL_ONE_FOUR_PREPARED"
ADMITTED = "EXACT_ORIGINAL_CENTRAL_ONE_FOUR_AND_PARTIAL_LEDGER_ADMITTED"
DONOR_SUFFIX = "-resume-original"
PREPARE_SUFFIX = "-resume-prepare.json"
ADMIT_SUFFIX = "-resume-intake.json"
ORIGINAL = {
    "source_commit": "7ef5f7adc24a01c662c888706502c2c16d0aa065",
    "source_tree": "cbe7b7565314418cc779f753825d3c059de63902",
    "base_commit": "b7c16bdaa5d61f1746c55fa49ecc54d82e63b5c8",
    "run_id": 51862043464, "job_id": 160339051856, "run_attempt": 1,
    "artifact_id": 17878208472,
    "artifact_name": "serotine90-nine-fifteen-central-one-ancestry-evidence-51862043464-1",
    "zip_bytes": 669976428,
    "zip_sha256": "a391b42c4d524afbca0d4845a84cf1104cf04c772406cd612d2e5cead1b29e42",
}
BINDING_COUNT = 7885
CHANGING_INTAKE_FIELDS = {
    "carrier_commit", "candidate_base_commit", "candidate_manifest",
    "installed_dependency_fingerprints", "protected_checkout_files",
    "protected_absent_agents_files",
}
ZERO_COUNTERS = (
    "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results",
)

ORIGINAL_PINS = {
    "artifact-bindings.json": {
        "bytes": 2502828,
        "computed_git_blob": "f04a1ff0caa8cf4179754bbd22f79280d24be53e",
        "sha256": "39aaa2ff9d6166fb1d5daf98e369504670d70274165ab2fed5d27ec12a027ae5"
    },
    "lean/.lake/kernel-replay-ok.json": {
        "bytes": 6231,
        "computed_git_blob": "caece6b2b4242de4238f536fbe5655ac161429c4",
        "sha256": "e44049c8f641a9c0cca9df45e4330caf697dc32167f2a705ca620d862b803ba7"
    },
    "serotine90-nine-fifteen-central-one-ancestry-intake.json": {
        "bytes": 3980523,
        "computed_git_blob": "4093fb597bcc15b5aa1e77086f0bb890f54dd59b",
        "sha256": "e8b42e8d806e9dc375a0fe780ea1beb5dbdf36e5a290e8c7cf44fb08ab1ccc4f"
    },
    "serotine90-nine-fifteen-central-one-ancestry-verification.json": {
        "bytes": 819484,
        "computed_git_blob": "cb758ce763751f5634674ee17fb830d3087a1cf8",
        "sha256": "85d73769601a16c53cb9dd0f9d3ffe3f260c529d35f15d23250588b9af25dd78"
    }
}


def require(test, message):
    if not test:
        raise RuntimeError(message)


def normalized_member(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name
            and not Path(name).is_absolute() and Path(name).as_posix() == name
            and all(p not in ("", ".", "..") for p in name.split("/")),
            "Noncanonical relative member")
    return name


def safe_file(base, name):
    normalized_member(name)
    path = Path(base)
    require(not path.is_symlink() and path.is_dir(), "Unsafe base directory")
    for part in name.split("/"):
        path = path / part
        require(not path.is_symlink(), "Symlink rejected: " + name)
    return path


def raw_file(base, name):
    path = safe_file(base, name)
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode),
            "Missing regular member: " + name)
    return path.read_bytes()


def file_record(base, name):
    path = safe_file(base, name)
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode),
            "Missing regular member: " + name)
    before = path.stat()
    digest, size = hashlib.sha256(), 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            size += len(block)
            digest.update(block)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
             before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns,
             after.st_ctime_ns) and size == after.st_size,
            "Member changed while reading: " + name)
    return {"bytes": size, "sha256": digest.hexdigest()}


def fingerprint(base, name):
    path = safe_file(base, name)
    before = path.stat()
    identity = file_record(base, name)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
             before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns,
             after.st_ctime_ns), "Fingerprint raced: " + name)
    return {**identity, "inode": after.st_ino, "device": after.st_dev,
            "size": after.st_size, "mtime_ns": after.st_mtime_ns,
            "ctime_ns": after.st_ctime_ns}


def raw_record(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def json_object(data, label):
    def unique_pairs(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key: " + label)
            result[key] = value
        return result
    value = json.loads(data, object_pairs_hook=unique_pairs)
    require(isinstance(value, dict), "JSON object required: " + label)
    return value


def check_identity(actual, expected, label):
    require(isinstance(expected, dict) and type(expected.get("bytes")) is int
            and expected["bytes"] >= 0 and isinstance(expected.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]) is not None
            and actual == {"bytes": expected["bytes"], "sha256": expected["sha256"]},
            "Original byte identity differs: " + label)


def directory_members(directory):
    names, directories_seen = set(), set()
    for current, directories, files in os.walk(directory, followlinks=False):
        for name in directories + files:
            path = Path(current) / name
            require(not path.is_symlink(), "Symlink in original donor")
            mode = path.lstat().st_mode
            require(stat.S_ISDIR(mode) or stat.S_ISREG(mode),
                    "Nonregular original donor member")
            if stat.S_ISDIR(mode):
                directories_seen.add(path.relative_to(directory).as_posix())
        for name in files:
            names.add(normalized_member(
                (Path(current) / name).relative_to(directory).as_posix()))
    expected = {p.as_posix() for name in names for p in Path(name).parents
                if p.as_posix() != "."}
    require(directories_seen == expected, "Unbound or empty extra original directory")
    return names


def load_authority(root):
    path = safe_file(root, PACKET + "/restore_inputs.py")
    require(git_blob(raw_file(root, PACKET + "/restore_inputs.py")) == AUTHORITY_GIT,
            "Unchanged authority source differs")
    spec = importlib.util.spec_from_file_location("central_one_resume_authority", path)
    require(spec is not None and spec.loader is not None, "Cannot load fixed authority")
    t = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(t)
    t.require_application_target_pins()
    require(t.APPLICATION_PACKET == PACKET and t.APPLICATION_RUNTIME == RUNTIME
            and len(t.APPLICATION_MODULES) == 4 and len(t.APPLICATION_AUDITS) == 4
            and len(t.APPLICATION_ACCEPTED_MODULES) == 30
            and len(t.APPLICATION_IMPORTED_MODULES) == 22, "Fixed scope differs")
    return t


def fixed_paths(root, tmp, donor=None):
    root, tmp = Path(root), Path(tmp)
    require(not root.is_symlink() and not tmp.is_symlink()
            and root.is_dir() and tmp.is_dir(), "Unsafe root or temporary directory")
    root, tmp = root.resolve(strict=True), tmp.resolve(strict=True)
    expected = tmp / (RUNTIME + DONOR_SUFFIX)
    if donor is not None:
        require(Path(donor).absolute() == expected and not Path(donor).is_symlink(),
                "Wrong exact original donor directory")
    require(expected.is_dir() and not expected.is_symlink(),
            "Extracted exact original donor is absent")
    require(Path(__file__).resolve(strict=True).parent == root / PACKET,
            "Wrong fixed helper packet")
    return root, tmp, expected


def current_context(t, root):
    manifest_raw = raw_file(root, PACKET + "/candidate-inputs.json")
    manifest = json_object(manifest_raw, "current manifest")
    base = manifest.get("base_commit")
    require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
            and manifest == t.expected_manifest(AUTHORITY_GIT, base),
            "Current exact manifest or authority scope differs")
    carrier = os.environ.get("GITHUB_SHA")
    require(isinstance(carrier, str) and re.fullmatch(r"[0-9a-f]{40}", carrier),
            "Current candidate identity unavailable")
    for target in manifest["targets"]:
        module = target["module"]
        source = raw_file(root, target["source_path"])
        require(git_blob(source) == t.APPLICATION_BLOBS[module]
                and raw_file(root, target["source_checkpoint_path"]) == source,
                "Current fresh source/checkpoint differs: " + module)
        t.require_application_audit_contract(manifest, module, source)
    for module in t.APPLICATION_ACCEPTED_MODULES:
        require(git_blob(raw_file(root, t.source_path(module)))
                == t.APPLICATION_ACCEPTED_SOURCE_BLOBS[module],
                "Current accepted source differs: " + module)
    for name, digest in t.CONTROL_PINS.items():
        require(file_record(root, name)["sha256"] == digest,
                "Canonical control differs: " + name)
    return manifest, {
        "carrier_commit": carrier, "candidate_base_commit": base,
        "candidate_manifest": raw_record(manifest_raw),
        "helper_git_blob": git_blob(raw_file(root, PACKET + "/resume_original.py")),
        "authority_git_blob": AUTHORITY_GIT,
        "current_source_git_blobs": dict(t.APPLICATION_BLOBS),
    }


def current_intake(t, root, tmp, context):
    raw = raw_file(tmp, RUNTIME + "-intake.json")
    intake = json_object(raw, "completed unchanged original-input intake")
    require(intake["status"] == t.APPLICATION_SUCCESS
            and intake["carrier_commit"] == context["carrier_commit"]
            and intake["candidate_base_commit"] == context["candidate_base_commit"]
            and intake["candidate_manifest"] == context["candidate_manifest"]
            and intake["target_modules"] == t.APPLICATION_MODULES
            and intake["requested_new_audits"] == t.APPLICATION_AUDITS
            and intake["accepted_module_keys"] == t.APPLICATION_ACCEPTED_KEYS
            and intake["imported_module_keys"] == t.APPLICATION_IMPORTED_KEYS
            and intake["target_ledger_entry_absent"] is True,
            "Unchanged accepted-input restoration did not complete")
    old = {n for m in t.APPLICATION_ACCEPTED_MODULES for n in t.build_paths(m)}
    fresh = {n for m in t.APPLICATION_MODULES for n in t.build_paths(m)}
    require(len(old) == 210 and len(fresh) == 28 and old.isdisjoint(fresh)
            and set(intake["installed_original_files"]) == old | {t.LEDGER}
            and set(intake["installed_dependency_fingerprints"]) == old
            and set(intake["target_products_absent"]) == fresh
            and len(intake["target_products_absent"]) == 28,
            "Original210/fresh28 restoration coverage differs")
    for counter in ZERO_COUNTERS:
        require(intake[counter] == 0, "Unauthorized restoration action")
    require(PACKET + "/resume_original.py" in intake["protected_checkout_files"],
            "Ordinary intake did not protect this helper")
    return raw, intake, old, fresh


def protect_accepted_and_sources(root, intake, old_names):
    for name in sorted(old_names):
        require(fingerprint(root, name) == intake["installed_dependency_fingerprints"][name],
                "Accepted product bytes/stat changed: " + name)
        check_identity(file_record(root, name), intake["installed_original_files"][name], name)
    for name, expected in intake["protected_checkout_files"].items():
        check_identity(file_record(root, name), expected, "Protected checkout: " + name)
    for name in intake["protected_absent_agents_files"]:
        require(not safe_file(root, name).exists(), "Protected absent path appeared: " + name)


def original_key(t, donor, module):
    digest = hashlib.sha256(t.TOOLCHAIN.encode())
    for name in (t.object_stem(module) + ".olean", t.object_stem(module) + ".trace"):
        with safe_file(donor, name).open("rb") as stream:
            for block in iter(lambda: stream.read(1 << 20), b""):
                digest.update(block)
    return digest.hexdigest()


def authenticate_original(t, root, donor, intake, state):
    raw_binding = raw_file(donor, "artifact-bindings.json")
    check_identity(raw_record(raw_binding), ORIGINAL_PINS["artifact-bindings.json"], "Original binding")
    require(git_blob(raw_binding) == ORIGINAL_PINS["artifact-bindings.json"]["computed_git_blob"],
            "Original binding Git differs")
    binding = json_object(raw_binding, "original timeout binding")
    require(binding["source_commit"] == ORIGINAL["source_commit"]
            and str(binding["run_id"]) == str(ORIGINAL["run_id"])
            and str(binding["run_attempt"]) == str(ORIGINAL["run_attempt"])
            and isinstance(binding["files"], dict) and len(binding["files"]) == BINDING_COUNT
            and binding["missing"] == [RUNTIME + "-acceptance.json"]
            and binding.get("custody_errors", []) == [], "Original timeout scope differs")
    state["used_original_files"]["artifact-bindings.json"] = raw_record(raw_binding)
    for name, identity in binding["files"].items():
        normalized_member(name)
        require(name != "artifact-bindings.json" and name not in binding["missing"],
                "Self-referencing or unavailable original member")
        actual = file_record(donor, name)
        check_identity(actual, identity, name)
        state["used_original_files"][name] = actual
    require(directory_members(donor) == set(binding["files"]) | {"artifact-bindings.json"},
            "Extra or absent original member")
    require(not safe_file(donor, RUNTIME + "-acceptance.json").exists(),
            "Timeout original unexpectedly has acceptance")

    def original_raw(name):
        require(name in binding["files"], "Unbound original read: " + name)
        data = raw_file(donor, name)
        check_identity(raw_record(data), binding["files"][name], name)
        return data

    for name, pin in ORIGINAL_PINS.items():
        data = raw_binding if name == "artifact-bindings.json" else original_raw(name)
        check_identity(raw_record(data), pin, name)
        require(git_blob(data) == pin["computed_git_blob"], "Original raw Git differs: " + name)
    old_manifest_raw = original_raw(PACKET + "/candidate-inputs.json")
    old_manifest = json_object(old_manifest_raw, "original manifest")
    require(old_manifest == t.expected_manifest(AUTHORITY_GIT, ORIGINAL["base_commit"]),
            "Original exact manifest scope differs")

    wrapper_names = [PACKET + "/" + n for n in (
        "restore_inputs.py", "candidate-inputs.json", "preflight.py",
        "check_result.py", "collect_evidence.py", "workflow.yml", "registry.json")]
    wrapper_pins = {name: git_blob(original_raw(name)) for name in wrapper_names}
    registry_name = "lean/registry.d/" + t.APPLICATION_PROJECT + ".json"
    require(wrapper_pins[PACKET + "/restore_inputs.py"] == AUTHORITY_GIT
            and original_raw(PACKET + "/workflow.yml") == original_raw(t.APPLICATION_WORKFLOW)
            and original_raw(PACKET + "/registry.json") == original_raw(registry_name)
            and original_raw(registry_name) == raw_file(root, registry_name),
            "Original authority or registry differs")
    for name in t.CONTROLS:
        require(original_raw(name) == raw_file(root, name),
                "Original/current canonical controls differ: " + name)
    for name, digest in t.CONTROL_PINS.items():
        require(binding["files"][name]["sha256"] == digest, "Original control pin differs")
    require(original_raw("lean/lean-toolchain").decode().strip() == t.TOOLCHAIN,
            "Original toolchain differs")
    for target in old_manifest["targets"]:
        module = target["module"]
        source = original_raw(target["source_path"])
        require(git_blob(source) == t.APPLICATION_BLOBS[module]
                and original_raw(target["source_checkpoint_path"]) == source
                and raw_file(root, target["source_path"]) == source
                and raw_file(root, target["source_checkpoint_path"]) == source,
                "Original/current fresh source differs: " + module)
        t.require_application_audit_contract(old_manifest, module, source)
    for module in t.APPLICATION_ACCEPTED_MODULES:
        name = t.source_path(module)
        require(git_blob(original_raw(name)) == t.APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
                and original_raw(name) == raw_file(root, name),
                "Accepted source changed: " + module)
    old_intake = json_object(original_raw(RUNTIME + "-intake.json"), "original restoration")
    require(old_intake["carrier_commit"] == ORIGINAL["source_commit"]
            and old_intake["candidate_base_commit"] == ORIGINAL["base_commit"]
            and old_intake["candidate_manifest"] == raw_record(old_manifest_raw),
            "Original restoration candidate differs")
    require({k: v for k, v in old_intake.items() if k not in CHANGING_INTAKE_FIELDS}
            == {k: v for k, v in intake.items() if k not in CHANGING_INTAKE_FIELDS},
            "Complete original authority or history changed")
    for tag in t.PRODUCER_TAGS:
        records = old_intake["used_original_files"][tag]
        prefix = "original/" + tag + "/"
        for name, identity in records.items():
            check_identity(file_record(donor, prefix + name), identity, prefix + name)
        require({n[len(prefix):] for n in binding["files"] if n.startswith(prefix)}
                == set(records), "Original donor chain incomplete: " + tag)

    baseline_raw = original_raw("original/uniform/" + t.LEDGER)
    baseline_pin = t.PRODUCERS["uniform"]["metadata"]["ledger_pin"]
    check_identity(raw_record(baseline_raw), baseline_pin, "Genuine original5937 ledger")
    require(len(baseline_raw) == 5937, "Wrong original baseline ledger length")
    check_identity(raw_record(baseline_raw), intake["installed_original_files"][t.LEDGER],
                   "Unchanged restoration ledger")
    baseline = json_object(baseline_raw, "genuine original baseline ledger")
    partial_raw = original_raw(t.LEDGER)
    partial = json_object(partial_raw, "genuine original partial ledger")
    require(all(partial.get(m) == key for m, key in baseline.items())
            and all(m not in baseline for m in t.APPLICATION_MODULES),
            "Original baseline key changed or fresh key preexisted")
    delta = {m: key for m, key in partial.items() if m not in baseline}
    require(0 < len(delta) < 4 and set(delta).issubset(t.APPLICATION_MODULES)
            and set(partial) == set(baseline) | set(delta),
            "Original partial ledger delta is not a nonempty proper subset of the four modules")
    product_names = [n for m in t.APPLICATION_MODULES for n in t.build_paths(m)]
    product_records = {n: file_record(donor, n) for n in product_names}
    require(len(product_records) == 28, "Incomplete four original product sets")
    for name, identity in product_records.items():
        check_identity(identity, binding["files"][name], name)
    module_keys = {m: original_key(t, donor, m) for m in t.APPLICATION_MODULES}
    require(all(module_keys.get(m) == key for m, key in delta.items()),
            "The genuine prior replay key does not match its original object/trace")
    pending = {m: key for m, key in module_keys.items() if m not in delta}
    require(0 < len(pending) < 4 and len(delta) + len(pending) == 4
            and set(delta).isdisjoint(pending)
            and set(delta) | set(pending) == set(t.APPLICATION_MODULES),
            "Original genuine replay partition differs")
    for name in (n for m in t.APPLICATION_ACCEPTED_MODULES for n in t.build_paths(m)):
        check_identity(file_record(donor, name), old_intake["installed_original_files"][name],
                       "Original restored product changed: " + name)

    report_raw = original_raw(RUNTIME + "-verification.json")
    report = json_object(report_raw, "original interrupted canonical report")
    phases = report["phases"]
    require(report["schema"] == 1 and report["status"] in ("incomplete", "failed")
            and report["source_commit"] == ORIGINAL["source_commit"]
            and report["mode"] == "changed" and report["base"] == ORIGINAL["base_commit"]
            and report["toolchain"] == t.TOOLCHAIN
            and report["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
            and report["verification_support_sha256"]["lean_source.py"]
                == t.CONTROL_PINS["tools/lean_source.py"]
            and phases["rules"]["status"] == "passed"
            and phases["rules"].get("errors", []) == []
            and phases["build"] == {"status": "passed", "returncode": 0,
                                    "selected_module_count": 4}
            and set(phases).issubset({"rules", "build", "kernel_replay"})
            and report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
            and report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
            and not report.get("endpoint_audits"), "Original compilation receipt differs")
    for module in t.APPLICATION_MODULES:
        require(report["source_modules_sha256"][module] ==
                binding["files"][t.source_path(module)]["sha256"],
                "Original report source differs: " + module)
    replay_phase = phases.get("kernel_replay")
    if replay_phase is not None:
        require(replay_phase["module_count"] == 4
                and replay_phase["accepted_module_keys"] == delta
                and replay_phase["incomplete_count"] == len(pending)
                and replay_phase["status"] != "passed",
                "Present original partial replay phase differs")

    state.update({
        "original_producer": dict(ORIGINAL),
        "original_receipt_pins": dict(ORIGINAL_PINS),
        "original_binding": raw_record(raw_binding),
        "original_controller_git_blobs": wrapper_pins,
        "original_source_git_blobs": dict(t.APPLICATION_BLOBS),
        "original_product_records": product_records,
        "original_module_keys": module_keys,
        "prior_accepted_module_keys": delta,
        "pending_module_keys": pending,
        "original_baseline_ledger": raw_record(baseline_raw),
        "original_partial_ledger": raw_record(partial_raw),
        "original_build_phase": dict(phases["build"]),
        "original_kernel_replay_phase": replay_phase,
        "original_replay_provenance": {
            "evidence": "AUTHENTICATED_GENUINE_LEDGER_DELTA_AND_SAME_OLEAN_TRACE",
            "completed_count": len(delta), "remaining_count": len(pending),
            "complete_original_acceptance": False,
            "full_endpoint_audits_completed": 0,
        },
        "authenticated_original_member_count": len(binding["files"]) + 1,
    })
    return baseline_raw, partial_raw, partial


def write_receipt(path, state):
    path = Path(path)
    require(not path.is_symlink(), "Receipt is a symlink")
    temporary = path.with_name(path.name + ".writing")
    require(not temporary.exists() and not temporary.is_symlink(),
            "Receipt temporary path exists")
    with temporary.open("x", encoding="utf-8") as stream:
        json.dump(state, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def install_original_product(root, donor, name, expected):
    destination = safe_file(root, name)
    require(not destination.exists(), "Pending destination already exists: " + name)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with safe_file(donor, name).open("rb") as source, destination.open("xb") as target:
        for block in iter(lambda: source.read(1 << 20), b""):
            target.write(block)
        target.flush()
        os.fsync(target.fileno())
    check_identity(file_record(root, name), expected, "Admitted original product: " + name)


def install_original_partial_ledger(t, root, baseline_raw, partial_raw):
    destination = safe_file(root, t.LEDGER)
    require(raw_file(root, t.LEDGER) == baseline_raw,
            "Baseline ledger changed before partial-ledger admission")
    temporary = destination.with_name(destination.name + ".resume-writing")
    require(not temporary.exists() and not temporary.is_symlink(), "Ledger staging path exists")
    with temporary.open("xb") as stream:
        stream.write(partial_raw)
        stream.flush()
        os.fsync(stream.fileno())
    require(temporary.read_bytes() == partial_raw, "Original partial ledger staging differs")
    require(raw_file(root, t.LEDGER) == baseline_raw, "Baseline ledger changed during staging")
    os.replace(temporary, destination)
    require(raw_file(root, t.LEDGER) == partial_raw, "Original partial ledger readback differs")


def checked_context(root, tmp, donor, state):
    t = load_authority(root)
    manifest, context = current_context(t, root)
    intake_raw, intake, old_names, fresh_names = current_intake(t, root, tmp, context)
    state.update(context)
    state["accepted_input_receipt"] = raw_record(intake_raw)
    state["accepted_input_fingerprints"] = dict(intake["installed_dependency_fingerprints"])
    state["protected_checkout_files"] = dict(intake["protected_checkout_files"])
    state["protected_absent_agents_files"] = list(intake["protected_absent_agents_files"])
    protect_accepted_and_sources(root, intake, old_names)
    baseline_raw, partial_raw, partial = authenticate_original(t, root, donor, intake, state)
    return t, context, intake, old_names, fresh_names, baseline_raw, partial_raw, partial


def prepare(root, tmp, donor, output, state):
    t, context, intake, old, fresh, baseline_raw, partial_raw, partial = checked_context(
        root, tmp, donor, state)
    require(raw_file(root, t.LEDGER) == baseline_raw,
            "Unchanged restoration must install the genuine5937 ledger first")
    for name in fresh:
        require(not safe_file(root, name).exists(), "Fresh path exists before preparation")
    protect_accepted_and_sources(root, intake, old)
    require(current_context(t, root)[1] == context, "Context changed during preparation")
    state["destinations_absent_before_copy"] = sorted(fresh)
    state["status"] = PREPARED


def compare_authenticated_state(receipt, state):
    names = (
        "carrier_commit", "candidate_base_commit", "candidate_manifest",
        "helper_git_blob", "authority_git_blob", "current_source_git_blobs",
        "accepted_input_receipt", "accepted_input_fingerprints",
        "protected_checkout_files", "protected_absent_agents_files",
        "original_producer", "original_receipt_pins", "original_binding",
        "original_controller_git_blobs", "original_source_git_blobs",
        "original_product_records", "original_module_keys",
        "prior_accepted_module_keys", "pending_module_keys",
        "original_baseline_ledger", "original_partial_ledger",
        "original_build_phase", "original_kernel_replay_phase",
        "original_replay_provenance", "authenticated_original_member_count",
        "used_original_files",
    )
    for name in names:
        require(receipt[name] == state[name], "Authenticated resumption changed: " + name)


def admit(root, tmp, donor, output, state):
    prepared_raw = raw_file(tmp, RUNTIME + PREPARE_SUFFIX)
    prepared = json_object(prepared_raw, "completed original preparation")
    require(prepared["schema"] == SCHEMA and prepared["mode"] == "prepare"
            and prepared["status"] == PREPARED
            and prepared["original_donor_directory"] == str(donor)
            and prepared["source_writes"] == prepared["ledger_writes"]
                == prepared["pending_product_writes"] == 0,
            "Original preparation did not complete without installation")
    t, context, intake, old, fresh, baseline_raw, partial_raw, partial = checked_context(
        root, tmp, donor, state)
    compare_authenticated_state(prepared, state)
    require(prepared["destinations_absent_before_copy"] == sorted(fresh)
            and raw_file(root, t.LEDGER) == baseline_raw,
            "Prepared destination or genuine baseline changed")
    for name in fresh:
        require(not safe_file(root, name).exists(), "Fresh destination already exists")
    state["prepare_receipt"] = raw_record(prepared_raw)
    state["destinations_absent_before_copy"] = sorted(fresh)
    state["status"] = "ALL_ORIGINAL_INPUTS_VALIDATED_BEFORE_ADMISSION"
    write_receipt(output, state)
    for name in sorted(fresh):
        install_original_product(root, donor, name, state["original_product_records"][name])
        state["installed_pending_fingerprints"][name] = fingerprint(root, name)
        state["pending_product_writes"] += 1
    require(len(state["installed_pending_fingerprints"]) == 28
            and set(state["installed_pending_fingerprints"]) == fresh,
            "Admitted original product coverage differs")
    protect_accepted_and_sources(root, intake, old)
    install_original_partial_ledger(t, root, baseline_raw, partial_raw)
    state["ledger_writes"] = 1
    protect_accepted_and_sources(root, intake, old)
    require(current_context(t, root)[1] == context, "Context changed during admission")
    state["installed_partial_ledger"] = file_record(root, t.LEDGER)
    state["status"] = ADMITTED


def validate_resume(root, tmp, after=False):
    require(type(after) is bool, "Postvalidation mode must be Boolean")
    root, tmp, donor = fixed_paths(root, tmp)
    receipt_raw = raw_file(tmp, RUNTIME + ADMIT_SUFFIX)
    receipt = json_object(receipt_raw, "original admission receipt")
    require(receipt["schema"] == SCHEMA and receipt["mode"] == "admit"
            and receipt["status"] == ADMITTED
            and receipt["original_donor_directory"] == str(donor)
            and receipt["source_writes"] == 0 and receipt["ledger_writes"] == 1
            and receipt["pending_product_writes"] == 28
            and receipt["compiler_invocations"] == receipt["kernel_replay_invocations"]
                == receipt["new_acceptance_keys_synthesized"] == 0
            and receipt["complete_original_acceptance"] is False,
            "Exact original admission did not complete")
    state = {"used_original_files": {}}
    t, context, intake, old, fresh, baseline_raw, partial_raw, partial = checked_context(
        root, tmp, donor, state)
    compare_authenticated_state(receipt, state)
    require(set(receipt["installed_pending_fingerprints"]) == fresh
            and len(receipt["installed_pending_fingerprints"]) == 28
            and receipt["destinations_absent_before_copy"] == sorted(fresh),
            "Original admitted fingerprint coverage differs")
    for name in sorted(fresh):
        require(fingerprint(root, name) == receipt["installed_pending_fingerprints"][name],
                "Admitted original product bytes/stat changed: " + name)
        check_identity(file_record(root, name), state["original_product_records"][name], name)
    prepared_raw = raw_file(tmp, RUNTIME + PREPARE_SUFFIX)
    check_identity(raw_record(prepared_raw), receipt["prepare_receipt"], "Preparation receipt")
    ledger_raw = raw_file(root, t.LEDGER)
    if after:
        ledger = json_object(ledger_raw, "final canonical ledger")
        expected = {**partial, **state["pending_module_keys"]}
        require(ledger == expected, "Final ledger differs from originalpartial plus genuine pending keys")
        report = json_object(raw_file(tmp, RUNTIME + "-verification.json"),
                             "current canonical completion report")
        replay = report["phases"]["kernel_replay"]
        require(report["source_commit"] == context["carrier_commit"]
                and report["base"] == context["candidate_base_commit"]
                and report["status"] == "passed"
                and report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
                and report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
                and replay["status"] == "passed" and replay["module_count"] == 4
                and replay["requested_replay_count"] == len(state["pending_module_keys"])
                and replay["accepted_unchanged_count"] == len(state["prior_accepted_module_keys"])
                and replay["incomplete_count"] == 0 and replay["errors"] == []
                and replay["accepted_module_keys"] == state["original_module_keys"],
                "Canonical continuation does not record the exact genuine pending replay set")
    else:
        require(ledger_raw == partial_raw, "Admitted genuine partial ledger changed before replay")
    protect_accepted_and_sources(root, intake, old)
    require(current_context(t, root)[1] == context, "Context changed during postvalidation")
    return receipt


def main():
    require(len(sys.argv) == 3 and sys.argv[1] in ("prepare", "admit"),
            "Usage: resume_original.py prepare ORIGINAL_DIR; or admit ORIGINAL_DIR")
    mode = sys.argv[1]
    root, tmp, donor = fixed_paths(Path.cwd(), Path(os.environ["RUNNER_TEMP"]), sys.argv[2])
    output = tmp / (RUNTIME + (PREPARE_SUFFIX if mode == "prepare" else ADMIT_SUFFIX))
    require(not output.exists() and not output.is_symlink(), "Resumption receipt already exists")
    state = {
        "schema": SCHEMA, "mode": mode, "status": "VALIDATING",
        "original_donor_directory": str(donor), "original_producer": dict(ORIGINAL),
        "complete_original_acceptance": False,
        "source_writes": 0, "ledger_writes": 0, "pending_product_writes": 0,
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
        "new_acceptance_keys_synthesized": 0,
        "installed_pending_fingerprints": {}, "used_original_files": {},
    }
    write_receipt(output, state)
    try:
        if mode == "prepare":
            prepare(root, tmp, donor, output, state)
        else:
            admit(root, tmp, donor, output, state)
        write_receipt(output, state)
        if mode == "admit":
            validate_resume(root, tmp, after=False)
        print(json.dumps({
            "schema": SCHEMA, "mode": mode, "status": state["status"],
            "receipt": str(output), "receipt_pin": file_record(tmp, output.name),
            "original_producer": ORIGINAL,
            "prior_accepted_module_keys": state["prior_accepted_module_keys"],
            "pending_module_keys": state["pending_module_keys"],
            "original_module_keys": state["original_module_keys"],
            "original_product_count": len(state["original_product_records"]),
            "installed_product_count": len(state["installed_pending_fingerprints"]),
            "original_partial_ledger": state["original_partial_ledger"],
            "complete_original_acceptance": False,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(output, state)
        except BaseException as receipt_error:
            print("Could not preserve resumption failure receipt: " + str(receipt_error),
                  file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
