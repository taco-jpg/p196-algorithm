#!/usr/bin/env python3
"""Four assigned sixth-column refinements of [11,11,0,0].

Reuse the saved existing inverse/probe code without executing its old roots.
Only [11,11,0,0,a,b] for a,b in {0,11} are investigated. All output remains
computational until independently checked by a Lean certificate.
"""
import argparse
import ast
import hashlib
import json
import sys
from pathlib import Path

ROOTS = [(11,11,0,0,0,0), (11,11,0,0,0,11),
         (11,11,0,0,11,0), (11,11,0,0,11,11)]

def load_saved_probe(path):
    source = path.read_text()
    parsed = ast.parse(source, filename=str(path))
    allowed = {"no_pred", "overflow_tail", "pred", "probe"}
    nodes = [n for n in parsed.body
             if isinstance(n, (ast.Import, ast.ImportFrom))
             or isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in allowed]
    env = {}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), "exec"), env)
    return env["probe"], hashlib.sha256(source.encode()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inverse-source", type=Path, required=True)
    parser.add_argument("--output", type=Path,
        default=Path(__file__).with_name("prefix1100_sixth_probe.json"))
    args = parser.parse_args()
    probe, source_hash = load_saved_probe(args.inverse_source)
    sys.setrecursionlimit(30000)
    result = {"status": "RUNNING_UNVERIFIED",
              "source_relation": "existing Agent124.FastPred.pred2 probe",
              "inverse_source_sha256": source_hash,
              "assigned_roots": ROOTS,
              "per_root_saved_probe_row_cap": 10000,
              "probes": []}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    for root in ROOTS:
        try:
            value = probe(root)
        except Exception as exc:
            value = {"root": root, "status": "UNKNOWN_EXCEPTION",
                     "exception": type(exc).__name__ + ": " + str(exc)}
        result["probes"].append(value)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({k: v for k, v in value.items()
                          if k not in ("rows", "entry_stack", "cycle")}))
        print(json.dumps({"root": root,
                          "rows": len(value.get("rows", [])),
                          "entry_stack_length": len(value.get("entry_stack", [])),
                          "cycle_length": None if not value.get("cycle") else len(value["cycle"]) - 1}))
    result["status"] = "UNVERIFIED_TARGET_SPECIFIC_COMPUTATION"
    args.output.write_text(json.dumps(result, indent=2) + "\n")

if __name__ == "__main__":
    main()
