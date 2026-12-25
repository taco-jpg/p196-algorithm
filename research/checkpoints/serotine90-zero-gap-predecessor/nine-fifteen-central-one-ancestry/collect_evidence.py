#!/usr/bin/env python3
"""Preserve exact original compiled4/partial-ledger history, pending-complement replays/full4 audits, and both complete accepted authorities."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-central-one-ancestry-evidence"
out.mkdir(parents=True, exist_ok=True)
copied, missing = {}, []

def copy(source, name):
    if not source.is_file() or source.is_symlink():
        missing.append(name)
        return
    destination = out / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    data = destination.read_bytes()
    copied[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

paths = [manifest["registry_path"], manifest["workflow_path"], t.LEDGER,
         *t.CONTROLS, *manifest["ownership_files"], *t.APPLICATION_SUPPORT_FILES,
         *[row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()]]
for module in [*[row["module"] for row in manifest["targets"]],
               *manifest["accepted_dependencies"]]:
    paths += [t.source_path(module), *t.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json",
               "resume-prepare.json", "resume-intake.json"):
    name = "serotine90-nine-fifteen-central-one-ancestry-" + suffix
    copy(tmp / name, name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
for tag in t.PRODUCER_TAGS:
    donor = tmp / (t.APPLICATION_RUNTIME + "-" + tag + "-donor")
    original = t.PRODUCERS[tag]
    used = consumed.get(tag, {})
    assert isinstance(used, dict)
    original_names = {
        "artifact-bindings.json", t.LEDGER,
        original["report"], original["acceptance"], original["intake"], original["log"],
        *t.CONTROLS, *original["fixed_files"], *original["additional_fixed_files"], *original["raw_receipt_pins"],
    }
    for module in t.APPLICATION_ACCEPTED_MODULES:
        if t.APPLICATION_MODULE_DONORS[module] == tag:
            original_names.update([t.source_path(module), *t.build_paths(module)])
    original_names.update(used)
    prefix = "original/" + tag + "/"
    for name in sorted(original_names):
        copy(t.safe_path(donor, name), prefix + name)
    for name, identity in used.items():
        if copied.get(prefix + name) != identity:
            custody_errors.append({"donor": tag, "path": name, "expected": identity,
                                   "copied": copied.get(prefix + name)})

# Preserve every authenticated member of the original interrupted run.
# This is custody only; its missing acceptance is never treated as a success.
resume_original = tmp / (t.APPLICATION_RUNTIME + "-resume-original")
resume_binding_path = resume_original / "artifact-bindings.json"
resume_custody = {"original_run_id": "51862043464", "source_commit": "7ef5f7adc24a01c662c888706502c2c16d0aa065",
                  "original_member_count": 0, "retained_member_count": 0, "errors": []}
if resume_binding_path.is_file() and not resume_binding_path.is_symlink():
    raw = resume_binding_path.read_bytes()
    t.check_pin(raw, (2502828, "39aaa2ff9d6166fb1d5daf98e369504670d70274165ab2fed5d27ec12a027ae5"),
                "Original interrupted binding")
    assert t.git_blob(raw) == "f04a1ff0caa8cf4179754bbd22f79280d24be53e"
    original_bound = json.loads(raw)
    assert original_bound["source_commit"] == resume_custody["source_commit"]
    assert str(original_bound["run_id"]) == "51862043464"
    assert str(original_bound["run_attempt"]) == "1"
    assert len(original_bound["files"]) == 7885
    assert original_bound["missing"] == [t.APPLICATION_RUNTIME + "-acceptance.json"]
    assert original_bound["custody_errors"] == []
    resume_custody["original_member_count"] = len(original_bound["files"]) + 1
    for name in sorted(original_bound["files"]):
        destination_name = "original/resume/" + name
        copy(t.safe_path(resume_original, name), destination_name)
        if copied.get(destination_name) != original_bound["files"][name]:
            resume_custody["errors"].append(name)
    copy(resume_binding_path, "original/resume/artifact-bindings.json")
    assert copied.get("original/resume/artifact-bindings.json") == t.record(raw)
    resume_custody["retained_member_count"] = sum(name.startswith("original/resume/") for name in copied)
    assert resume_custody["retained_member_count"] == resume_custody["original_member_count"]
else:
    resume_custody["errors"].append("Original interrupted artifact binding unavailable")
custody_errors.extend({"original_resume": name} for name in resume_custody["errors"])


binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "custody_errors": custody_errors,
    "original_resume_custody": resume_custody,
    "scope": "Original518620 compiled all four source-identical modules and saved each successful official SAME-object first replay in its genuine6231-byte partial ledger before timeout. This continuation authenticates the exact ledger delta against the genuine5937-byte baseline and original object/trace keys, preserves every prior accepted key and exact28 products, performs only the pending complement of first replays and all four complete23/17/26/13 imported audits, and forbids rebuilding any of the238 restored products. Progress messages are not ledger membership evidence. The separate5937-byte uniform and3888-byte history ledgers remain unchanged original evidence. Both complete accepted2/2/2 authority chains and every7885 bound member plus binding of the interrupted original run are retained. Canonical source rules and allowed axioms are unchanged. The ordinary proof closures and public interfaces remain exact. Every mathematical statement is conditional on its displayed physical/actual premises; original196 is unresolved.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-central-one-ancestry-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-central-one-ancestry-acceptance.json",
             "serotine90-nine-fifteen-central-one-ancestry-intake.json",
             "serotine90-nine-fifteen-central-one-ancestry-resume-prepare.json",
             "serotine90-nine-fifteen-central-one-ancestry-resume-intake.json"):
    path = out / name
    if path.is_file():
        data = path.read_bytes()
        pins[name] = {
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        }
print(json.dumps({
    "status": "ORIGINAL_RECEIPT_IDENTITIES",
    "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
    "pins": pins,
}, sort_keys=True))
# Emit the complete diagnostic tail already retained by the canonical report.
# This changes evidence visibility only; report bytes and verification stay exact.
diagnostic_name = "serotine90-nine-fifteen-central-one-ancestry-verification.json"
diagnostic_path = out / diagnostic_name
if diagnostic_path.is_file():
    diagnostic_report = json.loads(diagnostic_path.read_text())
    diagnostic_build = diagnostic_report.get("phases", {}).get("build", {})
    if isinstance(diagnostic_build, dict) and isinstance(diagnostic_build.get("diagnostic_tail"), str):
        print(json.dumps({
            "status": "ORIGINAL_BUILD_DIAGNOSTIC_TAIL",
            "source_commit": os.environ["GITHUB_SHA"],
            "run_id": os.environ["GITHUB_RUN_ID"],
            "report_identity": pins[diagnostic_name],
            "build_phase": diagnostic_build,
        }, sort_keys=True))

if custody_errors:
    raise RuntimeError("Consumed original authority was not retained exactly; see preserved inventory")
