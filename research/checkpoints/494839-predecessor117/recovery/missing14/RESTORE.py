#!/usr/bin/env python3
"""Restore the exact 14 missing accepted imports for two requested root modules."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import stat
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
if hashlib.sha256((HERE/"BINDING.json").read_bytes()).hexdigest() != "6734d4f66684cd4ab9b02682de2ba46c9c64e16e810b301ed1207be31eb774f6":
    raise RuntimeError("fixed missing14-original binding hash")
if hashlib.sha256((HERE/"controller.py").read_bytes()).hexdigest() != "af4b330090a53d3f6ac1747e9fdeed92a4a1ba96996c955b8c0893fa7557eeee":
    raise RuntimeError("fixed reviewed helper hash before import")
spec = importlib.util.spec_from_file_location("original_controller", HERE/"controller.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

def main():
    binding = C.strict_json((HERE/"BINDING.json").read_bytes())
    C.require(binding["schema"] == "p196-native34-missing14-original-import-restoration-v1", "binding schema")
    C.verify_bytes((HERE/"controller.py").read_bytes(), binding["helper"], "reviewed helper")
    cache_raw = (HERE/"cache-files.json").read_bytes()
    C.verify_bytes(cache_raw, binding["cache_files"], "original cache metadata")
    cache = C.strict_json(cache_raw)
    C.require(len(cache["files"]) == 1338, "exact original cache count")
    C.require(sum(x["bytes"] for x in cache["files"].values()) == 199029566, "exact cache bytes")
    expected_modules = ["P196.W20ScalarT240.OuterJoint53To61","P196.W20ScalarT240.OuterJoint53To61Finite","P196.W20ScalarT240.OuterSecond57","P196.W20ScalarT240.OuterThird49","P196.W20ScalarT240.OuterThird49Finite","P196.W20ScalarT240.OuterThird53Ports","P196.W20ScalarT240.OuterThird53PortsFinite","P196.W20ScalarT240.Terminal53BranchOne","P196.W20ScalarT240.Terminal53BranchOneFinite","P196.W20ScalarT240.Terminal53CarryDomain","P196.W20ScalarT240.Terminal53CarrySixteen","P196.W20ScalarT240.Terminal53PredecessorFinite","P196.W20ScalarT240.Terminal53PredecessorFive","P196.W20ScalarT240.Terminal53PredecessorFiveFinite"]
    C.require([x["module"] for x in binding["selected"]] == expected_modules, "14 fixed original imports")
    for row in binding["selected"]:
        meta = cache["files"][row["inner_path"]]
        C.require(meta["bytes"] == row["object"]["bytes"] and meta["sha256"] == row["object"]["sha256"],
                  "selected original identity")
    requested = list(reversed(binding["requested_roots"]))
    reached = C.graph_order(binding["imports"], requested)
    C.require(reached == set(binding["import_closure_modules"]) and len(reached) == 62, "exact import closure")
    original_library = Path("/workspace/scratch/494839441414/cp99_root/lib/lean")
    existing = reached - set(expected_modules)
    C.require(len(existing) == 48 and all((original_library/C.module_file(m,".olean")).is_file() for m in existing),
              "48 existing prerequisite objects still present")
    output = HERE/"output"
    C.require(not output.exists(), "existing restoration refused")
    output.mkdir()
    result = {"schema": "p196-native34-missing14-original-restoration-result-v1", "status": "STARTED",
              "binding": C.pin_bytes((HERE/"BINDING.json").read_bytes()),
              "source": C.pin_bytes(Path(__file__).read_bytes()),
              "original_actions_artifact_downloads": 0, "source_compiles": 0, "proof_replays": 0,
              "kernel_object_keys_recomputed": 0, "ledger_payload_read": False,
              "outer_opens": 0, "inner_streams": 0, "canonical_acceptance_changed": False}
    C.atomic_json(output/"RESULT.json", result)
    started = time.monotonic()
    try:
        resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
        resource.setrlimit(resource.RLIMIT_CPU, (240, 240))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        archive = Path(binding["zip"]["path"])
        actual = C.pin_file(archive)
        C.require(all(actual[k] == binding["zip"][k] for k in ("bytes", "sha256")), "retained whole ZIP")
        result["zip"] = actual
        inner = output/"lake.tar.zst"
        result["outer_opens"] = 1
        C.atomic_json(output/"RESULT.json", result)
        with zipfile.ZipFile(archive) as zipped:
            members = zipped.infolist()
            C.require(len(members) == 281, "outer member count")
            names = [C.safe_name(x.filename) for x in members]
            C.require(len(set(names)) == 281, "outer duplicate paths")
            C.require(sum(x.file_size for x in members) <= 536870912, "outer expansion bound")
            for member in members:
                C.require(not(member.flag_bits & 1), "encrypted outer member")
                C.require(stat.S_IFMT(member.external_attr >> 16) != stat.S_IFLNK, "outer link")
            selected_inner = zipped.getinfo("lake.tar.zst")
            C.require(selected_inner.file_size == 60586422, "inner size")
            with zipped.open(selected_inner) as source, inner.open("xb") as target:
                remaining = selected_inner.file_size
                while remaining:
                    block = source.read(min(1048576, remaining))
                    C.require(block, "truncated inner")
                    target.write(block)
                    remaining -= len(block)
                C.require(source.read(1) == b"", "inner trailing bytes")
        inner_pin = C.pin_file(inner)
        C.require(all(inner_pin[k] == binding["inner"][k] for k in ("bytes", "sha256")), "inner container hash")
        result["inner"] = inner_pin
        C.require(shutil.which("zstd"), "zstd available")
        tar_path = output/"lake.tar"
        process = C.run_process(["zstd","-d","--no-progress","-o",str(tar_path),str(inner)],
            output,dict(os.environ),output/"zstd.stdout.txt",output/"zstd.stderr.txt",
            120,2147483648,536870912)
        result["decompression"] = process
        C.atomic_json(output/"RESULT.json", result)
        C.require(process["returncode"] == 0 and process["termination"] is None, "decompression")
        C.require(tar_path.stat().st_size <= 536870912, "tar bound")
        result["inner_streams"] = 1
        C.atomic_json(output/"RESULT.json", result)
        library = output/"lib"/"lean"
        result["inspection"] = C.read_foundation_tar(tar_path,cache["files"],binding["selected"],
                                                     library,4096,536870912,started+280)
        result["restored"] = []
        for row in binding["selected"]:
            path = library/C.module_file(row["module"],".olean")
            actual = C.pin_file(path)
            C.require(all(actual[k] == row["object"][k] for k in ("bytes","sha256")), "restored original")
            result["restored"].append({"module":row["module"],"path":str(path),"pin":actual,
                                      "source_sha256":row["source_sha256"],"new_compile":False})
        result["status"] = "EXACT_FOURTEEN_ORIGINAL_IMPORTS_RESTORED"
        result["library"] = str(library)
        result["original_import_closure"] = {"modules":62,"existing_present":48,"restored_originals":14,
            "complete":all((library/C.module_file(m,".olean")).is_file() if m in expected_modules
                           else (original_library/C.module_file(m,".olean")).is_file() for m in reached)}
        C.require(result["original_import_closure"]["complete"], "complete import closure after restoration")
    except BaseException as error:
        result["status"] = "FAILED_WITH_PARTIAL_STATE_PRESERVED"
        result["error"] = {"type":type(error).__name__,"message":str(error)}
        raise
    finally:
        result["elapsed_seconds"] = time.monotonic()-started
        C.atomic_json(output/"RESULT.json", result)
        print(json.dumps(result),flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
