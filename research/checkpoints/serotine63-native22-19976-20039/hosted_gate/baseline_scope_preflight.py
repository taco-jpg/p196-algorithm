#!/usr/bin/env python3
"""Read-only exact-baseline diagnostics and the original canonical scope planner.

This executes the pinned verifier's unchanged AST prefix ending before its build
phase.  It grants no compilation, replay, axiom-audit, or proof acceptance.  The
subsequent native gate still invokes the original tools/verify.py directly.
"""
import argparse
import ast
import atexit
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback

sys.dont_write_bytecode = True
EXPECTED_VERIFIER = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
EXPECTED_BASE = "857ca39d3056291a55dd661f6c707e2380dc3de4"
EXPECTED_REGISTRY_TREE = "c047efa6ce1f66fca9eb6165ae34402c1a943b31"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as handle:
        json.dump(value, handle, sort_keys=True, indent=2)
        handle.write("\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--canonical-report", type=Path, required=True)
    parser.add_argument("--exception-output", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    outputs = (args.output.resolve(), args.canonical_report.resolve(), args.exception_output.resolve())
    if len(set(outputs)) != 3 or any(path.exists() for path in outputs):
        raise SystemExit("refusing to overwrite or alias existing evidence")
    for path in outputs:
        if path == repo or repo in path.parents:
            raise SystemExit("diagnostic outputs must be outside the repository")
        path.parent.mkdir(parents=True, exist_ok=True)
    result = {
        "schema": "p196-r63-exact-baseline-canonical-scope-preflight-v1",
        "status": "incomplete",
        "native_executed_by_this_script": False,
        "acceptance_granted": False,
        "verifier_file_or_policy_modified": False,
        "canonical_ledger_written": False,
        "diagnostic_script_sha256": digest(Path(__file__).read_bytes()),
    }
    phase = "frozen_controls"
    namespace = None
    fragment_namespace = None
    try:
        manifest = json.loads(args.manifest.read_text())
        base = manifest["base_commit"]
        if base != EXPECTED_BASE:
            raise ValueError("baseline differs from the reviewed immutable commit")
        verifier = repo / "tools/verify.py"
        source = verifier.read_bytes()
        if digest(source) != EXPECTED_VERIFIER:
            raise ValueError("original verifier source identity differs")
        for relative, expected in manifest["canonical_controls"].items():
            if digest((repo / relative).read_bytes()) != expected:
                raise ValueError("canonical control changed: " + relative)
        if os.environ.get("LEAN4CHECKER"):
            raise ValueError("LEAN4CHECKER override is forbidden")
        tree = ast.parse(source, filename=str(verifier))
        loader = next(node for node in tree.body if isinstance(node, ast.FunctionDef)
                      and node.name == "load_fragments")
        changed_block = next(node for node in tree.body if isinstance(node, ast.If)
                             and node.lineno == 208)
        fragment_block = next(node for node in changed_block.body if isinstance(node, ast.If)
                              and node.lineno == 228)
        fragment_try = next(node for node in fragment_block.body if isinstance(node, ast.Try))
        fragment_prefix = fragment_block.body[:fragment_block.body.index(fragment_try)]
        boundary = next(index for index, node in enumerate(tree.body)
                        if isinstance(node, ast.FunctionDef) and node.name == "ram_gb")
        prefix = tree.body[:boundary]
        if len(prefix) != 52 or prefix[-1].end_lineno != 285 or tree.body[boundary].lineno != 290:
            raise ValueError("reviewed pre-native AST boundary differs")
        result.update(base=base, original_verifier_sha256=digest(source),
                      canonical_prefix_ast_nodes=len(prefix), canonical_prefix_last_line=285,
                      canonical_prefix_source_sha256=digest(b"".join(source.splitlines(keepends=True)[:285])))

        def run_original(nodes, values, diagnostic_key):
            previous_trace = sys.gettrace()
            exceptions = []

            def observe(frame, event, detail):
                relevant_line = 78 <= frame.f_lineno <= 89 or 208 <= frame.f_lineno <= 256
                if event == "exception" and frame.f_code.co_filename == str(verifier) and relevant_line and len(exceptions) < 100:
                    kind, error, _ = detail
                    exceptions.append({"line": frame.f_lineno, "function": frame.f_code.co_name,
                                       "fragment": frame.f_locals.get("n"),
                                       "type": kind.__name__, "message": str(error)})
                return observe

            try:
                sys.settrace(observe)
                exec(compile(ast.Module(body=nodes, type_ignores=[]), str(verifier), "exec"), values)
            finally:
                sys.settrace(previous_trace)
                result[diagnostic_key] = exceptions

        def git(*items):
            return subprocess.run(["git", "-C", str(repo), *items], capture_output=True, text=True)

        phase = "exact_baseline_objects"
        resolved = git("rev-parse", "--verify", base + "^{commit}")
        if resolved.returncode or resolved.stdout.strip() != base:
            raise ValueError("exact baseline commit unavailable: " + resolved.stderr)
        registry_tree = git("rev-parse", base + ":lean/registry.d")
        if registry_tree.returncode or registry_tree.stdout.strip() != EXPECTED_REGISTRY_TREE:
            raise ValueError("exact baseline registry tree differs: " + registry_tree.stderr)
        legacy = git("show", base + ":lean/registry.json")
        if legacy.returncode:
            raise ValueError("baseline registry read failed: " + legacy.stderr)
        if digest(legacy.stdout.encode()) != manifest["canonical_controls"]["lean/registry.json"]:
            raise ValueError("baseline legacy registry identity differs")
        fragment_namespace = {
            "__file__": str(verifier), "__name__": "canonical_baseline_fragment_diagnostic",
            "os": os, "json": json, "subprocess": subprocess, "git": git,
            "ROOT": str(repo), "BASE": base, "fail": [],
            "old_reg": json.loads(legacy.stdout)["projects"],
        }
        # The original try body is used without its broad exception handler so
        # the diagnostic retains the precise exception instead of suppressing it.
        read_only_nodes = [loader, *fragment_prefix, *fragment_try.body]
        run_original(read_only_nodes, fragment_namespace, "original_fragment_read_observed_exceptions")
        names = fragment_namespace["_old"]
        if len(names) != 269:
            raise ValueError("exact baseline fragment count differs")
        batch = fragment_namespace["batch"]
        result["baseline_fragment_read"] = {
            "status": "passed-original-loader-source-only", "count": len(names),
            "registry_tree": registry_tree.stdout.strip(),
            "batch_bytes": len(batch.stdout), "batch_sha256": digest(batch.stdout),
            "batch_stderr": batch.stderr.decode(),
        }

        phase = "original_canonical_scope_prefix"
        if "lean_source" in sys.modules:
            raise ValueError("canonical source-support module unexpectedly preloaded")
        namespace = {"__file__": str(verifier), "__name__": "canonical_scope_source_diagnostic"}
        previous_argv, previous_path = sys.argv[:], sys.path[:]
        try:
            sys.argv = [str(verifier), "--changed", base, "--report-json", str(outputs[1])]
            sys.path.insert(0, str(repo / "tools"))
            run_original(prefix, namespace, "original_prefix_observed_exceptions")
        finally:
            sys.argv, sys.path[:] = previous_argv, previous_path
            save_report = namespace.get("save_report")
            if callable(save_report):
                save_report()
                atexit.unregister(save_report)
        original_report = namespace["REPORT"]
        result["canonical_prefix_report"] = {
            "path": str(outputs[1]), "sha256": digest(outputs[1].read_bytes()),
            "status": original_report["status"], "mode": original_report.get("mode"),
            "phases": original_report.get("phases"),
            "full_check_reasons": original_report.get("full_check_reasons", []),
        }
        if not namespace["CHANGED"] or namespace["targets"] is None or original_report.get("mode") != "changed":
            raise ValueError("original canonical planner requested a full build; native execution is blocked")
        targets = sorted(namespace["targets"])
        projects = sorted(namespace["audit_projects"])
        if targets != sorted(manifest["source_modules"]) or projects != sorted(manifest["projects"]):
            result.update(requested_build_modules=targets, requested_audit_projects=projects)
            raise ValueError("original canonical planner differs from the exact two-module scope")
        for module, pin in manifest["source_modules"].items():
            if original_report["source_modules_sha256"].get(module) != pin["sha256"]:
                raise ValueError("original canonical source hash differs: " + module)
        for name, expected in manifest["projects"].items():
            for field in ("modules", "roots", "endpoints", "endpoint_modules"):
                if namespace["REG"]["projects"][name].get(field) != expected[field]:
                    raise ValueError("original canonical endpoint binding differs: " + name + "/" + field)
        result.update(status="passed-source-scope-only", source_commit=original_report["source_commit"],
                      requested_build_modules=targets, requested_audit_projects=projects,
                      new_endpoint_count=6, existing_dependency_endpoint_count=5,
                      limitation="The subsequent unchanged verifier re-evaluates its inputs. This preflight is not a native result or a substitute for the actual canonical receipt.")
        write_json(outputs[0], result)
        print(json.dumps({"status": result["status"], "requested_build_modules": targets,
                          "requested_audit_projects": projects, "native_executed": False}))
        return 0
    except BaseException as error:
        detail = traceback.format_exc()
        result.update(status="failed-before-native", failure_phase=phase,
                      error_type=type(error).__name__, error=str(error), traceback=detail)
        if fragment_namespace is not None:
            result["fragment_diagnostic_context"] = {
                "last_fragment": fragment_namespace.get("n"),
                "loader_errors": fragment_namespace.get("fail", []),
            }
            if "old_tree" in fragment_namespace:
                result["fragment_diagnostic_context"]["ls_tree_stderr"] = fragment_namespace["old_tree"].stderr
        if isinstance(error, subprocess.CalledProcessError):
            result["subprocess"] = {"command": error.cmd, "returncode": error.returncode,
                                    "stdout": str(error.stdout), "stderr": str(error.stderr)}
        if namespace is not None and "REPORT" in namespace:
            result["canonical_prefix_failure_report"] = {
                key: namespace["REPORT"].get(key) for key in ("status", "mode", "phases", "full_check_reasons", "errors")}
        write_json(outputs[0], result)
        outputs[2].write_text(detail)
        print(detail, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
