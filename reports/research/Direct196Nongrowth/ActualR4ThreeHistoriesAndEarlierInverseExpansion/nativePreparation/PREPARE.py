#!/usr/bin/env python3
"""Materialize one inactive FourEarlierPredecessors preparation; launch no process."""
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
    dependencies = json.loads((package / "DEPENDENCIES.json").read_text())
    archive = json.loads((package / "SOURCE_ARCHIVE.json").read_text())
    template = json.loads((package / "STAGES.json").read_text())
    binding_raw = Path(sys.argv[1]).read_bytes()
    binding = json.loads(binding_raw)
    target = dependencies["target"]

    require(binding["target"] == target["module"], "wrong selected module")
    require(binding["sourceGit"] == target["source"]["git_blob"], "wrong source")
    require(binding["auditGit"] == target["audit"]["git_blob"], "wrong audit")
    require(binding["selectedOwner"] in (365, 390), "execution owner must be 365 or 390")
    require(binding["executionAuthorized"] is False and binding["activation"] is None,
            "this preparation accepts only inactive bindings")
    require(binding["oldBudgetReset"] is False, "budget reset forbidden")
    for field in ("preparationAuthority", "currentExecutionRoute", "routeReceipt",
                  "queueReconciliation", "runtimeCopyAuthority", "dependencyCopyAuthority"):
        require(bool(binding.get(field)), "missing current owner binding: " + field)
    for field in ("compilerPath", "checkerPath", "runtimeLibraryPath",
                  "dependencyObjectPath", "dependencyTracePath"):
        require(isinstance(binding.get(field), str) and Path(binding[field]).is_absolute(),
                "missing absolute current path: " + field)

    runtime = dependencies["runtime"]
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

    dep = dependencies["dependency"]
    object_data = Path(binding["dependencyObjectPath"]).read_bytes()
    trace_data = Path(binding["dependencyTracePath"]).read_bytes()
    object_pin = exact(object_data, dep["object"], "accepted PrefixInverse object")
    trace_pin = exact(trace_data, dep["trace"], "accepted PrefixInverse trace")
    source_members = []
    for member in archive["files"]:
        relative = Path(member["path"])
        require(not relative.is_absolute() and ".." not in relative.parts,
                "unsafe archive member path")
        data = member["content"].encode()
        exact(data, member["pin"], member["path"])
        source_members.append((relative, data))

    isolated_root = Path(sys.argv[2])
    require(isolated_root.is_absolute(), "isolated root must be absolute")
    require(not isolated_root.exists(), "isolated root already exists; no reuse or reset")
    require(isolated_root.parent.is_dir(), "isolated root parent must already exist")
    isolated_root.mkdir()
    for relative, data in source_members:
        write_exact(isolated_root / relative, data)
    write_exact(isolated_root / archive["acceptedObjectDestination"], object_data)
    write_exact(isolated_root / archive["acceptedTraceDestination"], trace_data)
    write_exact(isolated_root / "OWNER_BINDINGS.json", binding_raw)

    replacements = {
        "{compiler}": str(compiler),
        "{checker}": str(checker),
        "{root}": str(isolated_root),
    }
    def resolve(text):
        for old, new in replacements.items():
            text = text.replace(old, new)
        require("{" not in text and "}" not in text, "unbound command placeholder")
        return text
    resolved = dict(template)
    resolved["cwd"] = resolve(template["cwd"])
    resolved["environment"] = {key: resolve(value) for key, value in template["environment"].items()}
    resolved["stages"] = [
        dict(stage, argv=[resolve(arg) for arg in stage["argv"]])
        for stage in template["stages"]
    ]
    resolved["status"] = "PREPARED_INACTIVE_NO_PROCESS_LAUNCHED"
    resolved["ownerBindings"] = identity(binding_raw)
    resolved["activation"] = None
    resolved["execution"] = None
    resolved["cost"] = None
    write_exact(isolated_root / "RESOLVED_STAGES.json", json_bytes(resolved))
    receipt = {
        "schema": "p196-four-earlier-isolated-preparation-receipt-v1",
        "status": "PREPARED_INACTIVE_NO_PROCESS_LAUNCHED",
        "module": target["module"],
        "source": target["source"],
        "audit": target["audit"],
        "compiler": compiler_pin,
        "checker": checker_pin,
        "acceptedObject": object_pin,
        "acceptedTrace": trace_pin,
        "sourceMembers": len(source_members),
        "acceptedDependencyCopies": 1,
        "acceptedDependencyCompilations": 0,
        "acceptedDependencyReplays": 0,
        "nativeProcesses": 0,
        "oldBudgetReset": False,
        "currentOwner": binding["selectedOwner"],
        "queueReconciliation": binding["queueReconciliation"],
        "routeReceipt": binding["routeReceipt"],
        "note": "The owner must separately validate runtime copy authority, bind its existing controller and budget, and authorize execution. This materializer never launches the emitted commands.",
    }
    write_exact(isolated_root / "PREPARATION_RECEIPT.json", json_bytes(receipt))
    print(json.dumps({"status": receipt["status"], "module": target["module"],
                      "nativeProcesses": 0, "root": str(isolated_root)}))

if __name__ == "__main__":
    main()
