"""Bounded official lexical parser for only the frozen next26 source bodies.
This source is inert until explicitly executed; it does not establish Lean acceptance.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time
import types

INVENTORY = {"git_blob": "72c1c87ace43e75a9f0e80c70c68c8dc0e7bbd3a", "sha256": "07e287acc39e4ebf1fc88351d682258920f723ecab51071d0369aa1118c1a851", "bytes": 191756}
IDENTITY191 = {"git_blob": "a07e3960ba701879432fb1254417030afb61cc43", "sha256": "db4d5e1e8e3f72715bca2d8a0627de016cd85974d103abf08b966ba85a2b6fc5", "bytes": 159307}
OFFICIAL_PARSER = {"git_blob": "e5be91155c1263d12742047dee17bfc1a831b411", "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764", "bytes": 2359}
MAX_SECONDS = 120
MAX_BYTES = 2147483648

def require(condition, message):
    if not condition:
        raise ValueError(message)

def fingerprint(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}

def read_blob(repo, expected):
    require(re.fullmatch(r"[0-9a-f]{40}", expected["git_blob"]) is not None, "Invalid immutable blob identity")
    result = subprocess.run(["git", "-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m",
                             "cat-file", "blob", expected["git_blob"]],
                            cwd=repo, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
    require(fingerprint(result.stdout) == expected, "Immutable source or metadata bytes differ")
    return result.stdout

def timeout_handler(signum, frame):
    raise TimeoutError("Bounded new26 lexical parser exceeded120 seconds")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", required=True)
    ap.add_argument("--record", required=True)
    args = ap.parse_args()
    repo = Path(args.repo_root).resolve()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    record = Path(args.record).resolve()
    require(record.parent == temp and record.name == "w20-after34-26-parser.json",
            "Parser receipt must use its fixed owned temporary path")
    require(not record.exists() and not record.is_symlink(), "Parser receipt already exists")
    resource.setrlimit(resource.RLIMIT_AS, (MAX_BYTES, MAX_BYTES))
    signal.signal(signal.SIGALRM, timeout_handler)
    signal.alarm(MAX_SECONDS)
    started = time.monotonic()
    receipt = {"schema": "p196-after34-26-official-parser-execution-v2", "status": "running",
        "inventory": INVENTORY, "inherited191_identity": IDENTITY191, "official_parser": OFFICIAL_PARSER,
        "script": fingerprint(Path(__file__).read_bytes()), "source_commit": os.environ.get("GITHUB_SHA"),
        "selected_sources_parsed": 0, "registry_records_checked": 0, "prior191_sources_reparsed": 0,
        "selected_imports": {}, "registered_endpoint_declarations": {}, "inline_print_axioms": {},
        "endpoint_check_kind": "registered-public-theorem-declarations",
        "inline_print_axioms_required": False, "selected_source_sha256": {},
        "command_wall_limit_seconds": MAX_SECONDS, "process_virtual_memory_limit_bytes": MAX_BYTES,
        "native_compiler_invoked": False, "canonical_verifier_invoked": False,
        "archive_acquired": False, "archive_inner_read": False, "object_key_recomputed": False,
        "cache_installed": False, "ledger_written": False, "ref_mutated": False,
        "actual34_acceptance_inferred": False, "new26_acceptance_inferred": False}
    exit_code = 1
    try:
        inv = json.loads(read_blob(repo, INVENTORY))
        old = json.loads(read_blob(repo, IDENTITY191))
        require(inv["schema"] == "p196-after34-a1a3-prospective26-source-inventory-v1"
                and inv["ready"] is False and isinstance(inv["actual34_acceptance"], dict)
                and inv["actual34_acceptance"] and all(value is None for value in inv["actual34_acceptance"].values()),
                "Unexpected prospective inventory or acceptance claim")
        require(inv["inherited191_identity"] == IDENTITY191, "Inherited191 identity binding differs")
        require(inv["counts"] == {"new_modules": 26, "new_groups": 26, "declared_endpoints": 35,
                "required_closure": 89, "actual_accepted_foundations_in_required_closure": 55,
                "current34_not_yet_accepted_dependencies": 8,
                "conditional_foundation_union_after_full34_acceptance": 191,
                "conditional_total_source_union": 217}, "Frozen26 scope differs")
        graph = dict(inv["imports"])
        selected = set(inv["selected_source_pins"])
        require(len(selected) == 26 and len(old["imports"]) == 191
                and set(old["imports"]).isdisjoint(selected)
                and set(graph) == set(old["imports"]) | selected, "Import graph partition differs")
        require(all(graph[module] == imports for module, imports in old["imports"].items()),
                "An inherited import record changed")
        parser_raw = read_blob(repo, OFFICIAL_PARSER)
        parser = types.ModuleType("p196_frozen26_official_lean_source")
        exec(compile(parser_raw, "immutable-tools/lean_source.py", "exec"), parser.__dict__)
        receipt["official_parser_code_executed"] = True
        projects = {}
        for path, expected in sorted(inv["registry_files"].items()):
            require(path.startswith("lean/registry.d/") and path.endswith(".json"), "Unexpected registry path")
            value = json.loads(read_blob(repo, expected))
            require(len(value) == 1, "Registry must contain exactly one project")
            name, project = next(iter(value.items()))
            require(path == "lean/registry.d/" + name + ".json" and name not in projects
                    and project == inv["projects"][name], "Exact registered project differs")
            projects[name] = project
            receipt["registry_records_checked"] += 1
        require(projects == inv["projects"] and len(projects) == 26, "Registry scope differs")
        all_endpoints = []
        for module in sorted(selected):
            expected = inv["selected_source_pins"][module]
            path = "lean/" + module.replace(".", "/") + ".lean"
            require(inv["source_files"][path] == expected, "Selected source path identity differs")
            raw = read_blob(repo, expected)
            source = raw.decode("utf-8")
            imports = parser.imports(source)
            require(imports == graph[module], "Official import parser differs: " + module)
            clean = parser.strip(source)
            require(not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),
                    "Selected source violates lexical policy: " + module)
            namespace = module.removeprefix("P196.")
            require(re.search(r"^namespace[ \t]+" + re.escape(namespace) + r"[ \t]*$", clean, re.M),
                    "Selected namespace differs: " + module)
            printed = re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+([A-Za-z0-9_.']+)[ \t]*$", clean, re.M)
            names = [name if "." in name else namespace + "." + name for name in printed]
            expected_endpoints = [endpoint for project in projects.values()
                                  if module in project["modules"] for endpoint in project["endpoints"]]
            declared = re.findall(r"^[ \t]*theorem[ \t]+([A-Za-z0-9_']+)(?=[ \t\r\n(])",
                                  clean, re.M)
            require(len(expected_endpoints) == len(set(expected_endpoints))
                    and all(endpoint.startswith(namespace + ".")
                            and declared.count(endpoint[len(namespace) + 1:]) == 1
                            for endpoint in expected_endpoints),
                    "Registered public theorem declaration absent or duplicated: " + module)
            require(len(names) == len(set(names)) and set(names) <= set(expected_endpoints),
                    "Optional inline axiom-print commands differ: " + module)
            receipt["selected_imports"][module] = imports
            receipt["registered_endpoint_declarations"][module] = expected_endpoints
            receipt["inline_print_axioms"][module] = names
            receipt["selected_source_sha256"][module] = expected["sha256"]
            receipt["selected_sources_parsed"] += 1
            all_endpoints.extend(expected_endpoints)
        require(len(all_endpoints) == len(set(all_endpoints)) == 35, "Endpoint union differs")
        seen, todo = set(), list(selected)
        while todo:
            module = todo.pop()
            if module in seen or module == "Std":
                continue
            require(module in graph, "Missing repository import: " + module)
            seen.add(module)
            todo.extend(graph[module])
        require(seen == set(inv["required_import_closure"]) and len(seen) == 89, "Required closure differs")
        remaining, layers = set(selected), []
        while remaining:
            layer = sorted(module for module in remaining
                           if not (set(graph[module]) & remaining))
            require(layer, "Selected source graph contains a cycle")
            layers.append(layer)
            remaining.difference_update(layer)
        require(layers == inv["topological_layers"], "Selected topological layers differ")
        receipt.update(status="passed", endpoint_count=35, required_closure_count=89,
                       inherited_import_records_reused=191, topological_layers=layers)
        exit_code = 0
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
    finally:
        signal.alarm(0)
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["returncode"] = exit_code
        record.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        print(json.dumps(receipt, sort_keys=True), flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
