"""Validate frozen receipt readers in memory; never prepare an importable context."""
from pathlib import Path
import ast
import hashlib
import importlib.util
import io
import json
import subprocess
import types
import zipfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SOURCE = HERE/"intake_reuse270.py"
ast.parse(SOURCE.read_text())
def forbidden(*args, **kwargs):
    raise AssertionError("Subprocess prohibited in metadata-only review")
for name in ["Popen", "run", "call", "check_call", "check_output"]:
    setattr(subprocess, name, forbidden)
spec = importlib.util.spec_from_file_location("p196_intake270_metadata_review", SOURCE)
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

VIRTUAL = Path("/uncreated/p196-exact270-metadata-review")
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

with patch.object(Path, "open", virtual_open):
    with zipfile.ZipFile("/tmp/p196_object_increment_transport_20261224/completion16.zip") as archive:
        module.validate_zip(archive)
        module.copy_prior255(archive, VIRTUAL)
        module.copy_cohort_history(archive, VIRTUAL, module.COHORTS[0])
    with zipfile.ZipFile("/tmp/p196_object_increment_transport_20261224/coupling3.zip") as archive:
        module.validate_zip(archive)
        module.copy_cohort_history(archive, VIRTUAL, module.COHORTS[1])
        shared = [k for k in memory if k.startswith(str(VIRTUAL)+"/prior_")
                  and not k.startswith(str(VIRTUAL)+"/prior_completion16/")
                  and not k.startswith(str(VIRTUAL)+"/prior_coupling3/")]
        for key in shared:
            relative = Path(key).relative_to(VIRTUAL).as_posix()
            assert module.exact_zip_bytes(archive, relative, module.digest(memory[key])) == memory[key]
    rows = module.accepted_rows(VIRTUAL)
    assert len(rows) == 270
    controls = []
    # Corrupt one retained original audit: its pinned reader must reject it.
    test_key = str(VIRTUAL/"prior_coupling3/records/P196_UniformCapLeftTailDynamics_RootEightFifthFourSixthDomain/imported_audit.log")
    old = memory[test_key]
    memory[test_key] = old+b"\n"
    try:
        module.accepted_rows(VIRTUAL)
        raise AssertionError("Changed original audit was accepted")
    except ValueError:
        controls.append("changed_original_audit_rejected")
    finally:
        memory[test_key] = old
    # Corrupt the second original accepted255 manifest: no union may proceed.
    test_key = str(VIRTUAL/"prior_coupling3/accepted255.json")
    old = memory[test_key]
    memory[test_key] = old+b"\n"
    try:
        module.accepted_rows(VIRTUAL)
        raise AssertionError("Changed shared255 manifest was accepted")
    except ValueError:
        controls.append("changed_shared255_manifest_rejected")
    finally:
        memory[test_key] = old
    assert module.accepted_rows(VIRTUAL) == rows

assert not VIRTUAL.exists()
report = {"schema":"p196-exact270-metadata-only-validation/v1",
    "status":"PASS_IN_MEMORY_ORIGINAL_RECEIPT_READERS_ONLY",
    "adapter_sha256":hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "config_sha256":module.CONFIG_SHA, "core270_sha256":module.CORE270_SHA,
    "exact_accepted_rows_derived":270, "shared_original_history_files_checked":len(shared),
    "original_metadata_files_read":len(memory), "negative_controls":controls,
    "prepare_invocations":0, "read_intake_invocations":0, "context_objects_installed":0,
    "compiler_calls":0, "checker_calls":0, "queries":0, "subprocess_calls_blocked":True,
    "source_object_bytes_validation":"Original preservation separately rehashed all pairs in each artifact"}
out = HERE/"static_validation.json"
out.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
print(json.dumps(report, indent=2))
