#!/usr/bin/env python3
"""Stage five inactive PrefixInverse-only targets. Never launch a process."""
from pathlib import Path
import hashlib
import json
import os
import sys

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def exact(data, pin, label):
    observed = identity(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in pin:
            require(observed[key] == pin[key], label + ": " + key + " mismatch")
    return observed

def write_exact(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def main():
    require(len(sys.argv) == 3, "usage: PREPARE.py OWNER_BINDINGS.json NEW_ISOLATED_ROOT")
    package = Path(__file__).resolve().parent
    dep = json.loads((package / "DEPENDENCIES.json").read_text())
    archive = json.loads((package / "SOURCE_ARCHIVE.json").read_text())
    template = json.loads((package / "STAGES.json").read_text())
    binding_raw = Path(sys.argv[1]).read_bytes()
    binding = json.loads(binding_raw)
    targets = dep["targets"]
    require(len(targets) == 5, "exactly five selected targets required")
    require(binding["selectedOwner"] == 365, "native launch remains with owner365")
    require(binding["executionAuthorized"] is False and binding["activation"] is None,
            "this materializer accepts only inactive bindings")
    require(binding["oldBudgetReset"] is False, "budget reset forbidden")
    for field in ("preparationAuthority", "currentExecutionRoute", "routeReceipt",
                  "queueReconciliation", "runtimeCopyAuthority", "dependencyCopyAuthority"):
        require(bool(binding.get(field)), "missing current owner binding: " + field)
    for field in ("compilerPath", "checkerPath", "runtimeLibraryPath",
                  "dependencyObjectPath", "dependencyTracePath"):
        require(isinstance(binding.get(field), str) and Path(binding[field]).is_absolute(),
                "missing absolute current path: " + field)
    require(len(binding["targets"]) == 5, "five owner target bindings required")
    for target, selected in zip(targets, binding["targets"]):
        require(selected["module"] == target["module"], "target ordering mismatch")
        require(selected["sourceGit"] == target["source"]["git_blob"], "wrong source")
        require(selected["auditGit"] == target["audit"]["git_blob"], "wrong audit")
        require(bool(selected.get("independentPeerReceipt")), "source peer receipt required")
        require(selected.get("peerMatchesSelectedPair") is True, "exact peer pair not bound")
        require(bool(selected.get("priorChargeReconciliation")), "same-target charges not reconciled")
        require(selected["activation"] is None and selected["executionAuthorized"] is False,
                "target must remain inactive")

    runtime = dep["runtime"]
    require(binding["runtimeManifestSHA256"] == runtime["runtimeManifestSHA256"],
            "incompatible runtime manifest")
    require(binding["runtimeExportReceiptSHA256"] == runtime["runtimeExportReceiptSHA256"],
            "incompatible runtime export receipt")
    compiler = Path(binding["compilerPath"])
    checker = Path(binding["checkerPath"])
    compiler_pin = exact(compiler.read_bytes(), runtime["compiler"], "compiler")
    checker_pin = exact(checker.read_bytes(), runtime["kernelChecker"], "kernel checker")
    require(os.access(compiler, os.X_OK) and os.access(checker, os.X_OK),
            "current tools must be executable")
    require(Path(binding["runtimeLibraryPath"]).is_dir(), "current runtime library missing")
    provider = dep["dependency"]
    object_data = Path(binding["dependencyObjectPath"]).read_bytes()
    trace_data = Path(binding["dependencyTracePath"]).read_bytes()
    object_pin = exact(object_data, provider["object"], "accepted PrefixInverse object")
    trace_pin = exact(trace_data, provider["trace"], "accepted PrefixInverse trace")

    source_members = []
    paths = set()
    for member in archive["files"]:
        relative = Path(member["path"])
        require(not relative.is_absolute() and ".." not in relative.parts,
                "unsafe archive member path")
        require(str(relative) not in paths, "duplicate archive path")
        paths.add(str(relative))
        data = member["content"].encode()
        exact(data, member["pin"], member["path"])
        source_members.append((relative, data))
    require(len(source_members) == 11, "ten target files plus provider-source provenance only")
    require(len(archive["acceptedDependencyCopies"]) == 5, "five isolated provider copies required")
    for copy in archive["acceptedDependencyCopies"]:
        for key in ("objectDestination", "traceDestination"):
            relative = Path(copy[key])
            require(not relative.is_absolute() and ".." not in relative.parts,
                    "unsafe dependency copy path")
            require(str(relative) not in paths, "duplicate dependency copy path")
            paths.add(str(relative))

    isolated_root = Path(sys.argv[2])
    require(isolated_root.is_absolute(), "isolated root must be absolute")
    require(not isolated_root.exists(), "fresh isolated root required; no reuse or reset")
    require(isolated_root.parent.is_dir(), "isolated root parent must already exist")
    isolated_root.mkdir()
    for relative, data in source_members:
        write_exact(isolated_root / relative, data)
    for copy in archive["acceptedDependencyCopies"]:
        write_exact(isolated_root / copy["objectDestination"], object_data)
        write_exact(isolated_root / copy["traceDestination"], trace_data)
    write_exact(isolated_root / "OWNER_BINDINGS.json", binding_raw)

    replacements = {"{compiler}": str(compiler), "{checker}": str(checker),
                    "{root}": str(isolated_root)}
    def resolve(text):
        for old, new in replacements.items():
            text = text.replace(old, new)
        require("{" not in text and "}" not in text, "unbound command placeholder")
        return text
    resolved = dict(template)
    resolved["stages"] = []
    for stage in template["stages"]:
        item = dict(stage)
        item["argv"] = [resolve(arg) for arg in stage["argv"]]
        item["cwd"] = resolve(stage["cwd"])
        item["environment"] = {key: resolve(value) for key, value in stage["environment"].items()}
        item["evidencePaths"] = {key: resolve(value) for key, value in stage["evidencePaths"].items()}
        for value in item["evidencePaths"].values():
            Path(value).parent.mkdir(parents=True, exist_ok=True)
        if stage.get("expectedNewObject"):
            item["expectedNewObject"] = resolve(stage["expectedNewObject"])
        resolved["stages"].append(item)
    resolved["status"] = "PREPARED_INACTIVE_NO_PROCESS_LAUNCHED"
    resolved["ownerBindings"] = identity(binding_raw)
    resolved["activation"] = None
    resolved["execution"] = None
    resolved["cost"] = None
    write_exact(isolated_root / "RESOLVED_STAGES.json", json_bytes(resolved))
    receipt = {
        "schema": "p196-five-earlier-tables-isolated-preparation-receipt-v1",
        "status": "PREPARED_INACTIVE_NO_PROCESS_LAUNCHED",
        "targets": targets,
        "compiler": compiler_pin,
        "checker": checker_pin,
        "acceptedObject": object_pin,
        "acceptedTrace": trace_pin,
        "sourceMembers": len(source_members),
        "acceptedDependencyCopies": 5,
        "acceptedDependencyCompilations": 0,
        "acceptedDependencyReplays": 0,
        "nativeProcesses": 0,
        "oldBudgetReset": False,
        "currentOwner": 365,
        "queueReconciliation": binding["queueReconciliation"],
        "routeReceipt": binding["routeReceipt"],
        "note": "Owner365 must separately bind its existing execution controller and per-target budgets. This materializer never launches the fifteen emitted commands.",
    }
    write_exact(isolated_root / "PREPARATION_RECEIPT.json", json_bytes(receipt))
    print(json.dumps({"status": receipt["status"], "targets": len(targets),
                      "nativeProcesses": 0, "root": str(isolated_root)}))

if __name__ == "__main__":
    main()
