#!/usr/bin/env python3
"""Read-only preflight: require the complete genuine finite-facts import closure before Lean."""
import importlib.util
import json
import re
import sys
from pathlib import Path

def main():
    root = Path.cwd()
    here = Path(__file__).resolve().parent
    spec = importlib.util.spec_from_file_location("accepted_objects", here / "restore_accepted_objects.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    destination = Path(sys.argv[1])
    helper.require(not destination.exists(), "Use a fresh preflight receipt")
    record = {"schema": "p196-core-facts-warm-cache-preflight-v1", "status": "STARTED",
              "lean_invocations": 0, "solver_calls": 0, "cache_writes": 0,
              "ledger_writes": 0, "new_proof_acceptance": False}
    try:
        manifest = json.loads((here / "source_manifest.json").read_text())
        for name, identity in manifest["files"].items():
            root_name = ".github/workflows/research-41ada-native22-core-facts.yml" if name == "../../../.github/workflows/research-41ada-native22-core-facts.yml" else name
            path = helper.confined(root, root_name)
            helper.require(path.is_file() and path.stat().st_size == identity["bytes"] and
                           helper.sha_file(path) == identity["sha256"], "Pinned packet input changed: " + name)
        toolchain, groups = helper.load_groups(root, manifest)
        record["accepted_bindings"] = helper.check_objects(root, toolchain, groups, True)
        pinned_sources = groups[-1][1]["source_modules_sha256"]
        pending = [row["module"] for group, _, _ in groups for row in group["required_modules"]]
        pending.extend(manifest["direct_dependency_source_pin"])
        seen, imports, missing = set(), [], []
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            helper.require(helper.MODULE.fullmatch(module) is not None, "Invalid import module")
            relative = module.replace(".", "/")
            source = root / "lean" / (relative + ".lean")
            digest = helper.sha_file(source)
            helper.require(digest == pinned_sources.get(module),
                           "Imported source differs from primary receipt: " + module)
            files = {
                "olean": root / "lean/.lake/build/lib/lean" / (relative + ".olean"),
                "trace": root / "lean/.lake/build/lib/lean" / (relative + ".trace"),
                "ilean": root / "lean/.lake/build/lib/lean" / (relative + ".ilean"),
                "c": root / "lean/.lake/build/ir" / (relative + ".c"),
            }
            identities = {}
            for kind, path in files.items():
                if not path.is_file() or path.stat().st_size == 0:
                    missing.append({"module": module, "kind": kind, "path": str(path.relative_to(root))})
                else:
                    identities[kind] = {"bytes": path.stat().st_size, "sha256": helper.sha_file(path)}
            imports.append({"module": module, "source_sha256": digest, "files": identities})
            for line in source.read_text().splitlines():
                match = re.match(r"^\s*import\s+(.+)$", line)
                if match:
                    pending.extend(name for name in match.group(1).split("--", 1)[0].split()
                                   if name.startswith("P196."))
        record["transitive_imports"] = sorted(imports, key=lambda row: row["module"])
        record["missing_auxiliary_files"] = missing
        helper.require(not missing, "Warm imported object or genuine Lake auxiliary is missing")
        record["status"] = "PASS_COMPLETE_ACCEPTED_WARM_CACHE_READ_ONLY"
    except Exception as error:
        record["status"] = "BLOCKED_BEFORE_LEAN"
        record["error"] = str(error)
        raise
    finally:
        helper.write_receipt(destination, record)
        print(json.dumps({"status": record["status"], "imports": len(record.get("transitive_imports", [])),
                          "missing": len(record.get("missing_auxiliary_files", [])),
                          "lean_invocations": 0}))

if __name__ == "__main__":
    main()
