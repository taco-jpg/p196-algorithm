"""Bounded official lexical parser for only the frozen terminal16 leaf4 source bodies.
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

INVENTORY = {"bytes":102135,"git_blob":"65ce012967b717ff6a698d774bc83bc7d550df81","sha256":"73287983a124c26fc0804d0e98179ed5edd1718efcc52acf3d0ade62359fc8b7"}
IDENTITY191 = {"bytes":60474,"sha256":"578bbfe601ab4c4e8e06505931e75f28bccbd1b7eb0fc297620ffd570b59a83d","git_blob":"b81550e3d6dd0db18961fc6c8a26fe9f8bd5d7a0"}
OFFICIAL_PARSER = {"git_blob": "e5be91155c1263d12742047dee17bfc1a831b411", "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764", "bytes": 2359}
ACTUAL191_INTAKE = {"bytes":9129,"sha256":"a36b97acfdebb2447f909bf739e7681b2312379b5cafa60a9b9cfca9a5110dae","git_blob":"fd762b605006b8fcd19eeaac4139ebdc5ec978df"}
ACTUAL191_REVIEW = {"bytes":24646,"sha256":"14f1c690731ef9463df82f7650f0a9420196698f78827a710a8db15dc72828df","git_blob":"70627343df6de8efb8a7b98f33fb446864b9ab5c"}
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
    raise TimeoutError("Bounded leaf4 lexical parser exceeded120 seconds")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", required=True)
    ap.add_argument("--record", required=True)
    args = ap.parse_args()
    repo = Path(args.repo_root).resolve()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    record = Path(args.record).resolve()
    require(record.parent == temp and record.name == "w20-terminal16-leaf4-parser.json",
            "Parser receipt must use its fixed owned temporary path")
    require(not record.exists() and not record.is_symlink(), "Parser receipt already exists")
    resource.setrlimit(resource.RLIMIT_AS, (MAX_BYTES, MAX_BYTES))
    signal.signal(signal.SIGALRM, timeout_handler)
    signal.alarm(MAX_SECONDS)
    started = time.monotonic()
    receipt = {"schema": "p196-terminal16-leaf4-official-parser-execution-v1", "status": "running",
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
        "actual191_acceptance_inferred": False, "new4_acceptance_inferred": False}
    exit_code = 1
    try:
        inv = json.loads(read_blob(repo, INVENTORY))
        old = json.loads(read_blob(repo, IDENTITY191))
        require(inv["schema"] == "p196-terminal16-leaf4-source-inventory-v1"
                and inv["ready"] is False and inv["actual191_acceptance"] == ACTUAL191_INTAKE
                and inv["actual191_independent_review"] == ACTUAL191_REVIEW,
                "Unexpected leaf4 inventory or actual191 binding")
        require(inv["inherited191_identity"] == IDENTITY191, "Inherited191 identity binding differs")
        require(inv["counts"] == {"new_modules": 4, "new_groups": 4, "declared_endpoints": 4,
                "required_closure": 54, "accepted_foundations_in_required_closure": 50,
                "accepted_foundation_union": 191, "total_source_union": 195}, "Frozen4 scope differs")
        graph = dict(inv["imports"])
        selected = set(inv["selected_source_pins"])
        require(len(selected) == 4 and len(old["imports"]) == 191
                and set(old["imports"]).isdisjoint(selected)
                and set(graph) == set(old["imports"]) | selected, "Import graph partition differs")
        require(all(graph[module] == imports for module, imports in old["imports"].items()),
                "An inherited import record changed")
        parser_raw = read_blob(repo, OFFICIAL_PARSER)
        parser = types.ModuleType("p196_leaf4_official_lean_source")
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
        require(projects == inv["projects"] and len(projects) == 4, "Registry scope differs")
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
        require(len(all_endpoints) == len(set(all_endpoints)) == 4, "Endpoint union differs")
        seen, todo = set(), list(selected)
        while todo:
            module = todo.pop()
            if module in seen or module == "Std":
                continue
            require(module in graph, "Missing repository import: " + module)
            seen.add(module)
            todo.extend(graph[module])
        require(seen == set(inv["required_import_closure"]) and len(seen) == 54, "Required closure differs")
        remaining, layers = set(selected), []
        while remaining:
            layer = sorted(module for module in remaining
                           if not (set(graph[module]) & remaining))
            require(layer, "Selected source graph contains a cycle")
            layers.append(layer)
            remaining.difference_update(layer)
        require(layers == inv["topological_layers"], "Selected topological layers differ")
        receipt.update(status="passed", endpoint_count=4, required_closure_count=54,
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
