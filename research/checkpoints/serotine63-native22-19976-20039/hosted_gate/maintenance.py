#!/usr/bin/env python3
"""Preserve unchanged repository-maintenance diagnostics separately from Lean."""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=False)
    checks = {}
    for name in ("research_catalog", "check_references", "audit_checkpoints", "audit_preservation"):
        command = ["python3", "tools/" + name + ".py", "--check"]
        with (args.output_dir / (name + ".log")).open("x") as stream:
            result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
        checks[name] = {"command": command, "returncode": result.returncode}
    report = {"scope": "repository maintenance; not mathematical acceptance", "checks": checks,
              "native_invocations": 0, "source_or_pin_repairs_performed": False}
    (args.output_dir / "maintenance.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return int(any(result["returncode"] for result in checks.values()))


if __name__ == "__main__":
    raise SystemExit(main())
