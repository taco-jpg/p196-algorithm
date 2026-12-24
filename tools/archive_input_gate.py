#!/usr/bin/env python3
"""Skip automatic archive work only when its complete consumed inputs are unchanged."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
FIXED = ("calculation/math_v7.zip", "tools/verify_archive.py", "tools/verify.py", "tools/lean_source.py",
         "tools/registry_fragments.py",
         "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain")
POLICY_KEYS = ("schema", "toolchain", "allowed_axioms")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def consumed_inputs(root):
    tools = str(root / "tools")
    previous = sys.modules.pop("lean_source", None)
    sys.path.insert(0, tools)
    try:
        spec = importlib.util.spec_from_file_location("_archive_gate_runner", root / "tools/verify_archive.py")
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        bundle = runner.read_bundle(root / "calculation/math_v7.zip")
    finally:
        sys.path.remove(tools)
        sys.modules.pop("lean_source", None)
        if previous is not None:
            sys.modules["lean_source"] = previous
    paths = sorted(set(FIXED) | {"lean/" + module.replace(".", "/") + ".lean" for module in bundle[2]})
    registry = json.loads((root / "lean/registry.json").read_bytes())
    policy = {key: registry[key] for key in POLICY_KEYS}
    return paths, policy

def decision(root, before, event, fetch_missing=False):
    result = {"schema": 1, "event": event, "before": before, "should_verify": True,
              "proof_verification": "not-run", "reason": "explicit workflow dispatch or unsupported event"}
    if event != "push":
        return result
    if not re.fullmatch(r"[0-9a-f]{40}", before or "") or before == "0" * 40:
        result["reason"] = "before commit unavailable; verification remains required"
        return result
    try:
        exists = subprocess.run(["git", "cat-file", "-e", before + "^{commit}"], cwd=root,
                                capture_output=True).returncode == 0
        if not exists and fetch_missing:
            subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", before],
                           cwd=root, check=True, capture_output=True)
        paths, policy = consumed_inputs(root)
        def old(path):
            return subprocess.run(["git", "show", before + ":" + path], cwd=root,
                                  check=True, capture_output=True).stdout
        changed, identities = [], {}
        for path in paths:
            current = (root / path).read_bytes()
            previous = old(path)
            identities[path] = {"current_sha256": sha(current), "before_sha256": sha(previous)}
            if current != previous:
                changed.append(path)
        before_registry = json.loads(old("lean/registry.json"))
        before_policy = {key: before_registry[key] for key in POLICY_KEYS}
        if policy != before_policy:
            changed.append("lean/registry.json:consumed-policy")
        result.update(should_verify=bool(changed), changed_consumed_inputs=changed,
            current_active_dependency_modules=len(paths) - len(FIXED), consumed_file_sha256=identities,
            consumed_registry_policy=policy, before_registry_policy=before_policy,
            reason="consumed archive inputs changed" if changed else "all consumed archive inputs unchanged",
            registry_fragments_consumed=False,
            closure_argument="Equal ZIP, parser and every current transitive dependency byte imply the same prior import closure; unrelated project files and registry prose are outside archive preparation.")
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        result.update(should_verify=True, reason="input comparison unavailable; verification remains required",
                      comparison_error=type(error).__name__ + ": " + str(error))
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", default="")
    parser.add_argument("--event", required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--fetch-missing", action="store_true")
    args = parser.parse_args()
    result = decision(ROOT, args.before, args.event, args.fetch_missing)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    import os
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("should-verify=" + str(result["should_verify"]).lower(), file=output)
    print(json.dumps({key: result[key] for key in ("should_verify", "reason", "proof_verification")}))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
