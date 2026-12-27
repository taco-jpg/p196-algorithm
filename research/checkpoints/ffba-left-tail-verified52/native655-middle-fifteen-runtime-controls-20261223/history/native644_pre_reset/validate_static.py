#!/usr/bin/env python3
"""Hash, AST and real-resource checks; no project control imports or native calls."""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import os
import platform
import shutil
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(value):
    require(os.path.isabs(value) and os.path.normpath(value) == value,
            "Canonical absolute path required")
    p = Path(value)
    require(p.anchor == "/" and all(not a.is_symlink() for a in (p, *p.parents)),
            "Single nonsymlink root required")
    return p


def pinned(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, "Pinned bytes differ: " + path.name)
    return json.loads(raw)


def memory_state():
    values = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, value = line.split(":", 1)
        values[key] = int(value.split()[0]) * 1024
    cgroup = None
    for maximum, current in [
        ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current"),
        ("/sys/fs/cgroup/memory/memory.limit_in_bytes",
         "/sys/fs/cgroup/memory/memory.usage_in_bytes")]:
        a, b = Path(maximum), Path(current)
        if a.is_file() and b.is_file():
            limit = a.read_text().strip()
            cgroup = {"limit_file": maximum, "limit": limit,
                      "current": int(b.read_text().strip())}
            if limit != "max":
                cgroup["remaining"] = int(limit) - cgroup["current"]
            break
    return {"mem_available": values["MemAvailable"], "mem_total": values["MemTotal"],
            "cgroup": cgroup}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest-sha", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    packet = canonical(str(Path(__file__).absolute().parent))
    output = canonical(args.output)
    require(not output.exists() and output.parent.is_dir(), "Fresh preflight output required")
    require(output != packet and packet not in output.parents and output not in packet.parents,
            "Preflight evidence must be disjoint from inputs")
    output.mkdir(mode=0o700)
    report = {"schema": "p196-native644-static-resource-preflight/v1",
              "status": "IN_PROGRESS", "python_ast_only": True, "project_imports": 0,
              "compiler_calls": 0, "checker_calls": 0, "payload_calls": 0,
              "verified_files": [], "parsed_python": []}
    code = 2
    try:
        report["host"] = {"platform": sys.platform, "machine": platform.machine(), "python": sys.version}
        require(sys.platform == "linux" and platform.machine() == "x86_64" and
                sys.version_info >= (3, 11), "Reviewed Linux x86_64 and Python3.11+ required")
        manifest = pinned(packet / "controls_manifest.json", args.manifest_sha)
        for row in manifest["files"]:
            path = canonical(str(packet / row["path"]))
            require(path.is_file(), "Pinned input absent")
            raw = path.read_bytes()
            require(len(raw) == row["bytes"] and hashlib.sha256(raw).hexdigest() == row["sha256"],
                    "Input bytes differ: " + row["path"])
            report["verified_files"].append(row["path"])
        plan = json.loads((packet / "target_plan.json").read_text())
        require([p["id"] for p in plan["providers"]] == ["original643", "original38"] and
                len({p["id"] for p in plan["providers"]}) == 2,
                "Exact original643 selected340 and isolated original38 accepted161 providers required")
        ast_inputs = [(packet, manifest["python_asts"])]
        provider_roots = []
        for provider in plan["providers"]:
            copied = canonical(str(packet.parent / provider["packet_directory"]))
            require(copied.is_dir() and copied != packet and
                    copied not in packet.parents and packet not in copied.parents,
                    "Provider packet must be an independent existing sibling")
            require(copied not in provider_roots, "Duplicate provider packet")
            provider_roots.append(copied)
            copy_manifest = pinned(packet / provider["input_manifest_file"],
                                   provider["input_manifest_sha256"])
            for row in copy_manifest["files"]:
                path = canonical(str(copied / row["path"]))
                require(path.is_file(), "Pinned provider input absent")
                raw = path.read_bytes()
                require(len(raw) == row["bytes"] and
                        hashlib.sha256(raw).hexdigest() == row["sha256"],
                        "Provider input differs: " + provider["id"] + "/" + row["path"])
                report["verified_files"].append(provider["id"] + "/" + row["path"])
            ast_inputs.append((copied, copy_manifest["python_asts"]))
        for base, names in ast_inputs:
            for name in names:
                ast.parse((base / name).read_text(encoding="utf-8"), filename=name)
                report["parsed_python"].append(str(base / name))
        resources = plan["resources"]
        memory = memory_state()
        report["memory"] = memory
        require(memory["mem_available"] >= resources["pre_install_memory_available_bytes"],
                "Insufficient memory for fixed tmpfs runtime plus unchanged process cap")
        if memory["cgroup"] and "remaining" in memory["cgroup"]:
            require(memory["cgroup"]["remaining"] >= resources["pre_install_memory_available_bytes"],
                    "Cgroup cannot support fixed runtime and process cap")
        report["tmpfs_free"] = shutil.disk_usage("/dev/shm").free
        report["disk_free"] = shutil.disk_usage(output).free
        require(report["tmpfs_free"] >= resources["pre_install_tmpfs_free_bytes"],
                "Insufficient tmpfs capacity for unchanged installer")
        require(report["disk_free"] >= resources["pre_install_disk_free_bytes"],
                "Insufficient disk for retained inputs and original evidence")
        report["cpu_affinity"] = sorted(os.sched_getaffinity(0))
        require(report["cpu_affinity"], "No CPU available")
        for name in ("root", "manifest", "install_receipt"):
            require(not os.path.lexists(plan["runtime"][name]), "Prior runtime evidence exists")
        report["status"] = "PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"
        code = 0
    except BaseException as error:
        report.update(status="FAILED_STATIC_PREFLIGHT_EVIDENCE_RETAINED",
                      error={"type": type(error).__name__, "detail": str(error)})
    finally:
        (output / "receipt.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, sort_keys=True), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
