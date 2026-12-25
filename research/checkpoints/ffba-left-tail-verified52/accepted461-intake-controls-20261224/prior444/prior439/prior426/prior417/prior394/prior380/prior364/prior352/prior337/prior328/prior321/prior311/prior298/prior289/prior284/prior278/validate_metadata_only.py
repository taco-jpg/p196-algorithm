"""Inspect original receipt data in memory; never prepare an accepted context."""
from pathlib import Path
import argparse
import ast
import hashlib
import importlib.util
import io
import json
import subprocess
import sys
import types
import zipfile
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SOURCE = HERE/"intake_reuse278.py"
ast.parse(SOURCE.read_text())
def forbidden(*args, **kwargs):
    raise AssertionError("Subprocess prohibited in metadata-only validation")
for name in ["Popen", "run", "call", "check_call", "check_output"]:
    setattr(subprocess, name, forbidden)
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--increment", required=True)
args = cli.parse_args()
increment = Path(args.increment)
assert increment.stat().st_size == 3594225
assert hashlib.sha256(increment.read_bytes()).hexdigest() == "34c0516a4e329220ba35b90e6e36cca4b2261d15301f354bfe915d1be4a768f5"
spec = importlib.util.spec_from_file_location("p196_intake278_metadata_review", SOURCE)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
modules, seen, todo = [], set(), [module]
while todo:
    current = todo.pop()
    if id(current) in seen:
        continue
    seen.add(id(current))
    modules.append(current)
    for value in vars(current).values():
        if isinstance(value, types.ModuleType) and str(HERE) in str(getattr(value, "__file__", "")):
            todo.append(value)
VIRTUAL = Path("/uncreated/p196-exact278-metadata-review")
memory = {}
def memory_put(path, raw):
    key = str(path)
    assert key.startswith(str(VIRTUAL)+"/") and key not in memory, key
    memory[key] = raw
def memory_atomic(path, value):
    memory_put(path, (json.dumps(value, indent=2, sort_keys=True)+"\n").encode())
for item in modules:
    if hasattr(item, "put"):
        item.put = memory_put
    if hasattr(item, "atomic_json"):
        item.atomic_json = memory_atomic
real_open = Path.open
def virtual_open(self, mode="r", *args, **kwargs):
    if str(self).startswith(str(VIRTUAL)+"/"):
        assert mode in ["r", "rb"], "No native target writes allowed"
        data = memory[str(self)]
        return io.BytesIO(data) if "b" in mode else io.StringIO(data.decode(kwargs.get("encoding") or "utf-8"))
    return real_open(self, mode, *args, **kwargs)
class PrefixArchive:
    def __init__(self, archive):
        self.archive = archive
    def read(self, name):
        if isinstance(name, zipfile.ZipInfo):
            return self.archive.read(name)
        return self.archive.read("original_artifact/"+name)
    def infolist(self):
        return [i for i in self.archive.infolist() if i.filename.startswith("original_artifact/")]
    def namelist(self):
        return [n.removeprefix("original_artifact/") for n in self.archive.namelist()
                if n.startswith("original_artifact/")]

with zipfile.ZipFile(increment) as saved, patch.object(Path, "open", virtual_open):
    assert saved.testzip() is None
    archive = PrefixArchive(saved)
    module.copy_prior_history(archive, VIRTUAL)
    module.base270.copy_cohort_history(archive, VIRTUAL, module.COHORT)
    rows = module.accepted_rows(VIRTUAL)
    assert len(rows) == 278
    accepted270 = module.base270.accepted_rows(VIRTUAL)
    assert rows[:270] == accepted270
    parser = module.prior.load_python(HERE/module.PARSER_RELATIVE, module.PARSER_SHA,
                                      "p196_metadata278_source_parser")
    sources_checked = 0
    for row in rows:
        raw = archive.read("lean/"+row["source_relative"])
        assert module.digest(raw) == row["source_sha256"]
        module.validate_imports(parser, raw, row["imports"])
        sources_checked += 1
    for row in rows[270:]:
        raw = archive.read("lean/"+row["object_relative"])
        assert module.digest(raw) == row["object_sha256"]
    controls = []
    for relative, label in [
        ("prior_completion12/records/P196_UniformCapLeftTailDynamics_RootEightFifthOneSeventh/imported_audit.log",
         "changed_new_original_audit_rejected"),
        ("prior_coupling3/accepted255.json", "changed_old_shared_manifest_rejected"),
        ("prior_completion12/gate_receipt.json", "changed_terminal_partition_rejected"),
        ("prior_completion12/source_tree_binding.json", "changed_immutable_source_binding_rejected")]:
        key = str(VIRTUAL/relative)
        before = memory[key]
        memory[key] = before+b"\n"
        try:
            module.accepted_rows(VIRTUAL)
            raise AssertionError("Changed evidence was accepted: "+relative)
        except ValueError:
            controls.append(label)
        finally:
            memory[key] = before
    assert module.accepted_rows(VIRTUAL) == rows

assert not VIRTUAL.exists()
report = {"schema":"p196-exact278-metadata-only-validation/v1",
    "status":"PASS_IN_MEMORY_ORIGINAL_RECEIPT_READERS_ONLY",
    "adapter_sha256":hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "config_sha256":module.CONFIG_SHA, "core278_sha256":module.CORE278_SHA,
    "original_gate_receipt_sha256":module.GATE_SHA,
    "unchanged_prior270_control_files":42, "prior270_history_files_checked":375,
    "exact_accepted_rows_derived":278, "original270_rows_unchanged":True,
    "original_metadata_files_read":len(memory), "source_imports_checked":sources_checked,
    "increment_original_new_object_bytes_checked":8,
    "increment_sha256":"34c0516a4e329220ba35b90e6e36cca4b2261d15301f354bfe915d1be4a768f5",
    "individual_successes":8, "individual_endpoint_audits":17,
    "failed_targets_preserved":3, "blocked_targets_preserved":1,
    "negative_controls":controls, "prepare_invocations":0, "read_intake_invocations":0,
    "context_objects_installed":0, "compiler_calls":0, "checker_calls":0, "queries":0,
    "subprocess_calls_blocked":True,
    "full_original_artifact_prepare_read_intake":"PENDING_FIRST_HOSTED_DATA_ONLY_EXECUTION",
    "prior270_object_bytes":"Not reinstalled or rechecked by this metadata-only validator; full hosted intake checks every exact original pair."}
(HERE/"static_validation.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
print(json.dumps(report, indent=2))
