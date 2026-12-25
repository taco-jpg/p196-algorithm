#!/usr/bin/env python3
"""Guard the exact FixedCarryHead extension; execute no Lean or publish refs here.

The unchanged official verifier runs separately. This source binds genuine
6931 plus two files and checks one module and five endpoints after execution.
Preparation is not acceptance. Original-path evidence remains historical.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
BASE = "6931f8727b64ebebe33d77f12b73dae29670c944"
BASE_TREE = "98cffa64041c1acc50aa12de982ca76a88f118cd"
CANDIDATE = "b1fe8c3121a200665c44457bfeb8e08a9d57c46a"
CANDIDATE_TREE = "a859539dbd350f34d76a3eff2d549c4dc70b187b"
PRIOR_BASE = "a24ad3757ad1ab3c31209641d54f2e554cbc8d93"
PRIOR_BASE_TREE = "adcfb87b8fe34f504bdac219f819b9e730c0d13f"
FROZEN_BASE = "f1456b7c541ac609c61e2124121ae82f9aeb8712"
FROZEN_BASE_TREE = "442a418d6d6c27117a04800db6d00dfcf32f2279"
PRIOR_REGISTRY_SHA256 = "67fe9dfc867b9cd8d239a615476dbd3e16cba26b55cd620c1f1c802660b2bf2f"
CANONICAL_FROZEN_TREE = "89f8e643cce4ff8a71b8b151a4cd8b390686ca9b"
BRANCH = "refs/heads/maintenance/subject-migration-changed-native-20261225"
SELECTED_MODULE = "P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryHead"
SELECTED_PROJECT = "NeutralRightFixedCarryHead"
ENDPOINTS = [
    "NeutralNineCap.FixedCarryHead.fixed_zero_root_head",
    "NeutralNineCap.FixedCarryHead.fixed_two_root_head",
    "NeutralNineCap.FixedCarryHead.fixed_root_head_options",
    "NeutralNineCap.FixedCarryHead.fixed_root_head_ne_eight",
    "NeutralNineCap.FixedCarryHead.fixed_root_head_ne_ten",
]
PAIR_FILES = {
    "lean/P196/Boundaries/UniformCaps/NeutralNineCap/FixedCarryHead.lean":
        (9015, "4ff6b70a8e14faa913705f131cccfd9e28aeea00",
         "a6084e36750bd2865c806a2d7796abc7761c8efd68cd419c068bb9799d173696"),
    "lean/registry.d/boundaries/uniform-caps/neutral-nine-cap/NeutralRightFixedCarryHead.json":
        (1704, "daedf2ed46e47733d10bb233ef8cb1d667729ac3",
         "c994d9b90b0a602d4147b1e0cd0c35eb4585b987ba26daed791bf6af918317c8"),
}
INPUTS = {
    "inputs/frozen-native-inputs.json": (3378716, "010e1675c005b978821313fbdc0481ebec825fc4",
        "eba7471764c0486024d78e75c852906b095f59526d7a9a111625e403ae9129fd"),
    "inputs/relocated106.json": (1245335, "b9d6d857e1b9425ea2fbcab78a6cfa84a3b2604b",
        "eb45ff9f07e75de9f563f35791603f62ad7ecb4c4f9d9d5b438990fd6a8c64de"),
    "inputs/relocated8.json": (233089, "824af1ac781c619cdbf659762435a0dcb877f458",
        "bd600d596f4606e3d4d75b971aca5042c26ef46dc0ba5c8b7d1cb330d9dade21"),
    "inputs/fixed-carry-head.json": (235843, "51d3d512b995aef8f74e32ca0364ed43e43464a7",
        "50fd0cd432347b9c523b5d282aba667b2ef833857a0099caa225c173a37428b7"),
}
CONTROLS = {
    "run_phase.py": (15646, "97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4",
        "f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429"),
    "prepare_runtime.py": (17593, "a4016ccc054c2af560b0297f9b0ddb2f45c47c26",
        "b5391c06594fe39a38b56d2db21eff0c832265cbc6b8dbd0c2b3866ac1a5008f"),
}
CONSUMER = (178720, "a7a8153479ce84fbe05ee20d6d0dd693ddb132fb",
    "ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2")
HEX40 = re.compile(r"[0-9a-f]{40}\Z")

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes": len(raw), "git_blob": hashlib.sha1(
        b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "sha256": hashlib.sha256(raw).hexdigest()}

def pin_tuple(raw):
    record = identity(raw)
    return record["bytes"], record["git_blob"], record["sha256"]

def unique(pairs):
    out = {}
    for name, value in pairs:
        need(name not in out, "Duplicate JSON key")
        out[name] = value
    return out

def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()

def read(path, maximum=None):
    path = Path(path)
    need(path.is_absolute() and path.resolve() == path, "Redirected path: " + str(path))
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        first = os.fstat(stream.fileno())
        need(stat.S_ISREG(first.st_mode) and (maximum is None or first.st_size <= maximum),
             "Input type/size differs: " + str(path))
        raw = stream.read()
        last = os.fstat(stream.fileno())
        need((first.st_dev, first.st_ino, first.st_size, first.st_mtime_ns) ==
             (last.st_dev, last.st_ino, last.st_size, last.st_mtime_ns),
             "Input changed during read")
        return raw, stat.S_IMODE(first.st_mode)

def checked(path, pin):
    raw, mode = read(path, pin[0])
    need(pin_tuple(raw) == pin and mode == 0o644, "Pinned input differs: " + str(path))
    return raw

def put(path, value):
    need(path.parent.resolve() == path.parent, "Redirected evidence parent")
    raw = json.dumps(value, indent=2, sort_keys=True).encode() + b"\n"
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return identity(raw)

def git(root, *argv, input_bytes=None):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1",
        GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null")
    for name in list(env):
        if name.startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_")) or name in (
                "GIT_CONFIG_COUNT", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_REPLACE_REF_BASE"):
            env.pop(name, None)
    result = subprocess.run(["git", "--no-replace-objects", "-c", "core.fsmonitor=false",
        "-c", "core.hooksPath=/dev/null", "-C", str(root), *argv], input=input_bytes,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, timeout=120, check=False)
    need(result.returncode == 0, "Read-only Git command failed: " + " ".join(argv))
    return result.stdout

def tree(root, ref):
    out = {}
    for record in git(root, "ls-tree", "-r", "-z", ref).split(b"\0"):
        if not record:
            continue
        left, path = record.split(b"\t", 1)
        mode, kind, oid = left.decode("ascii").split()
        path = path.decode("utf-8")
        need(path not in out, "Duplicate Git tree path")
        out[path] = {"mode": mode, "type": kind, "git_blob": oid}
    return out

def mathematical(path):
    parts = path.split("/")
    return parts[0] == "lean" and ".lake" not in parts and (
        path.endswith((".lean", ".json", ".toml")) or parts[-1] == "lean-toolchain")

def module(name, path, verified_raw):
    value = types.ModuleType(name)
    value.__file__, value.__package__ = str(path), ""
    sys.modules[name] = value
    exec(compile(verified_raw, str(path), "exec"), value.__dict__)
    return value

def input_summary(expected):
    tuples = [row for _, row in sorted(expected.items())]
    math = {path: row["git_blob"] for path, row in expected.items() if mathematical(path)}
    return {"native_count": len(tuples),
        "native_tuple_sha256": hashlib.sha256(canonical(tuples)).hexdigest(),
        "mathematical_count": len(math),
        "mathematical_input_sha256": hashlib.sha256(canonical(math)).hexdigest()}

def embedded(record):
    raw = record["complete_utf8"].encode("utf-8")
    need(identity(raw) == {key: record[key] for key in ("bytes", "git_blob", "sha256")},
         "Embedded original source identity differs")
    return parse(raw)

def capture(args):
    root, out = args.repo, args.evidence_dir
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve()
    here = Path(__file__).absolute().parent
    need(root.is_absolute() and root.resolve() == root and root == workspace / "changed-repository",
         "Expected the distinct isolated checkout")
    need(out.is_absolute() and out.resolve() == out and out == temporary / "subject-migration-changed-native",
         "Expected outside-checkout evidence")
    need(here.resolve() == here and here == workspace / ".changed-control/docs/audit/migrations/changed-native",
         "Unexpected immutable control path")
    need(os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_REF") == BRANCH
         and os.environ.get("GITHUB_JOB") == "changed_native", "Unexpected execution context")
    execution = {name: os.environ[name] for name in (
        "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
        "GITHUB_WORKFLOW", "GITHUB_JOB", "GITHUB_EVENT_NAME")}
    need(HEX40.fullmatch(execution["GITHUB_SHA"])
         and args.candidate_commit == CANDIDATE and args.candidate_tree == CANDIDATE_TREE
         and os.environ.get("P196_CANDIDATE_COMMIT") == CANDIDATE
         and os.environ.get("P196_CANDIDATE_TREE") == CANDIDATE_TREE
         and os.environ.get("P196_CHANGED_BASE") == BASE
         and execution["GITHUB_EVENT_NAME"] == "push"
         and int(execution["GITHUB_RUN_ID"]) > 0
         and int(execution["GITHUB_RUN_ATTEMPT"]) > 0, "Unbound actual candidate/execution")
    for name, pin in CONTROLS.items():
        checked(here / name, pin)
    inventory = parse(checked(here / "inputs/frozen-native-inputs.json", INPUTS["inputs/frozen-native-inputs.json"]))
    prior_packet = parse(checked(here / "inputs/relocated106.json", INPUTS["inputs/relocated106.json"]))
    previous_packet = parse(checked(here / "inputs/relocated8.json", INPUTS["inputs/relocated8.json"]))
    packet = parse(checked(here / "inputs/fixed-carry-head.json", INPUTS["inputs/fixed-carry-head.json"]))
    need(inventory["candidate_commit"] == FROZEN_BASE and inventory["candidate_tree"] == FROZEN_BASE_TREE,
         "Genuine frozen inventory differs")
    need(prior_packet["schema"] == "p196.c7eef-relocated-mathematical-inputs.v1"
         and prior_packet["isolated_candidate_interface"]["base_tree"] == CANONICAL_FROZEN_TREE,
         "Original relocated106 packet context differs")
    need(len(prior_packet["files"]) == 106
         and sum(r["role"] == "lean" for r in prior_packet["files"]) == 90
         and sum(r["role"] == "registry" for r in prior_packet["files"]) == 16,
         "Retained input cohort differs")
    need(previous_packet["schema"] == "p196.2e2-relocated-eight-mathematical-inputs.v1"
         and previous_packet["source_cut"]["isolated_materialization_parent"] == PRIOR_BASE
         and previous_packet["source_cut"]["isolated_materialization_base_tree"] == PRIOR_BASE_TREE
         and previous_packet["source_cut"]["candidate_tree"] == BASE_TREE
         and len(previous_packet["files"]) == 8
         and sum(r["role"] == "lean" for r in previous_packet["files"]) == 7
         and sum(r["role"] == "registry" for r in previous_packet["files"]) == 1
         and previous_packet["previous30_dependency_rows"] == prior_packet["existing_dependency_rows"],
         "Preserved NEW8 cohort or dependency context differs")
    need(packet["schema"] == "p196.fixed-carry-head.relocated-native-pair.v1"
         and packet["source_cut"]["isolated_materialization_parent"] == BASE
         and packet["source_cut"]["isolated_materialization_base_tree"] == BASE_TREE
         and packet["source_cut"]["candidate_commit"] == CANDIDATE
         and packet["source_cut"]["candidate_tree"] == CANDIDATE_TREE
         and len(packet["files"]) == 2
         and {row["path"] for row in packet["files"]} == set(PAIR_FILES)
         and [row["role"] for row in packet["files"]].count("lean") == 1
         and [row["role"] for row in packet["files"]].count("registry") == 1,
         "Exact FixedCarryHead pair or candidate context differs")
    for row in packet["files"]:
        need(row["mode"] == "100644"
             and pin_tuple(row["complete_utf8"].encode("utf-8")) == PAIR_FILES[row["path"]]
             and (row["bytes"], row["git_blob"], row["sha256"]) == PAIR_FILES[row["path"]],
             "FixedCarryHead payload pin differs")
    contract = embedded(packet["source_basis"]["strict_contract"])
    closure = embedded(packet["source_basis"]["dependency_closure"])
    need(contract["schema"] == "p196.fixed-carry-head.strict-native-execution-contract.v1"
         and contract["scope"]["selected_changed_modules"] == [SELECTED_MODULE]
         and contract["scope"]["selected_registry_projects"] == [SELECTED_PROJECT]
         and contract["scope"]["endpoints"] == ENDPOINTS
         and contract["scope"]["selected_endpoint_entries"] == 5,
         "Preserved original execution contract differs")
    need(closure["schema"] == "p196.fixed-carry-head.exact-dependency-closure.v1"
         and closure["root_module"] == SELECTED_MODULE and len(closure["modules"]) == 196
         and closure["external_imports"] == ["Init", "Std"] and closure["implicit_prelude"] == "Init",
         "Preserved static dependency closure differs")
    dependency_rows = {row["module"]: row for row in closure["modules"]}
    dependency_paths = {row["path"] for row in closure["modules"]}
    need(len(dependency_rows) == 196 and len(dependency_paths) == 196,
         "Duplicate static dependency identity")
    control = workspace / ".changed-control"
    need(git(control, "rev-parse", "HEAD").decode().strip() == execution["GITHUB_SHA"]
         and not git(control, "status", "--porcelain=v1", "--untracked-files=all"),
         "Control checkout is not the exact clean controller")
    need(git(root, "rev-parse", "HEAD").decode().strip() == args.candidate_commit
         and git(root, "rev-parse", "HEAD^{tree}").decode().strip() == args.candidate_tree
         and not git(root, "status", "--porcelain=v1", "--untracked-files=all"),
         "Candidate HEAD/tree/cleanliness differs")
    commit = git(root, "cat-file", "commit", args.candidate_commit)
    parents = [line[7:].decode("ascii") for line in commit.split(b"\n\n", 1)[0].splitlines()
               if line.startswith(b"parent ")]
    need(parents == [BASE] and git(root, "rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE,
         "Genuine baseline commit/tree/parent is unavailable")
    baseline_commit = git(root, "cat-file", "commit", BASE)
    baseline_parents = [line[7:].decode("ascii")
        for line in baseline_commit.split(b"\n\n", 1)[0].splitlines() if line.startswith(b"parent ")]
    need(baseline_parents == [PRIOR_BASE]
         and git(root, "rev-parse", PRIOR_BASE + "^{tree}").decode().strip() == PRIOR_BASE_TREE,
         "Preserved NEW8 comparison ancestry differs")
    prior_base, base, current = tree(root, PRIOR_BASE), tree(root, BASE), tree(root, "HEAD")
    need(git(root, "rev-parse", FROZEN_BASE + "^{tree}").decode().strip() == FROZEN_BASE_TREE,
         "Original frozen commit/tree is unavailable")
    frozen_tree = tree(root, FROZEN_BASE)
    expected = {r["path"]: r for r in inventory["repository_inputs"]}
    need(len(expected) == 7665, "Frozen tuple count differs")
    for path, row in expected.items():
        need(frozen_tree.get(path) == {k: row[k] for k in ("mode", "type", "git_blob")},
             "Actual original frozen tuple differs: " + path)
    need({p for p in frozen_tree if mathematical(p)} == {p for p in expected if mathematical(p)},
         "Original frozen mathematical input set differs")
    wanted_base = dict(frozen_tree)
    for row in prior_packet["files"]:
        path = row["path"]
        need(path not in wanted_base and path not in expected and row["mode"] == "100644",
             "Prior106 source collides with the genuine original tree")
        need(identity(row["complete_utf8"].encode()) ==
             {k: row[k] for k in ("bytes", "git_blob", "sha256")}, "Prior106 body pin differs")
        expected[path] = {"path": path, "type": "blob",
            **{k: row[k] for k in ("bytes", "git_blob", "sha256", "mode")}}
        wanted_base[path] = {k: expected[path][k] for k in ("mode", "type", "git_blob")}
    need(prior_base == wanted_base and len(expected) == 7771,
         "Preserved a24ad baseline is not exactly the genuine f145 tree plus retained106")
    for row in previous_packet["files"]:
        path = row["path"]
        need(path not in wanted_base and path not in expected and row["mode"] == "100644",
             "Preserved NEW8 source collides with the genuine predecessor")
        need(identity(row["complete_utf8"].encode()) ==
             {key: row[key] for key in ("bytes", "git_blob", "sha256")}, "Preserved NEW8 body pin differs")
        expected[path] = {"path": path, "type": "blob",
            **{key: row[key] for key in ("bytes", "git_blob", "sha256", "mode")}}
        wanted_base[path] = {key: expected[path][key] for key in ("mode", "type", "git_blob")}
    need(base == wanted_base and input_summary(expected) == packet["expected_predecessor_inputs"],
         "Immediate 6931 baseline is not exactly the genuine frozen inputs plus106 plus8")
    additions = {}
    for row in packet["files"]:
        path = row["path"]
        need(path not in base and path not in additions and row["mode"] == "100644",
             "New input collides with existing Git path")
        need(identity(row["complete_utf8"].encode()) ==
             {k: row[k] for k in ("bytes", "git_blob", "sha256")}, "Relocated body pin differs")
        additions[path] = {"path": path, "type": "blob",
            **{k: row[k] for k in ("bytes", "git_blob", "sha256", "mode")}}
    wanted_tree = dict(base)
    wanted_tree.update({p: {k: r[k] for k in ("mode", "type", "git_blob")} for p, r in additions.items()})
    need(current == wanted_tree, "Whole isolated candidate is not exactly genuine 6931 plus the two pinned files")
    expected.update(additions)
    need(input_summary(expected) == packet["expected_current_inputs"],
         "Complete expected FixedCarryHead input universe differs")
    tuples = []
    verified_helpers = {}
    dependency_bodies = {}
    for path, row in sorted(expected.items()):
        raw, mode = read(root / path, row["bytes"])
        need(identity(raw) == {k: row[k] for k in ("bytes", "git_blob", "sha256")}
             and mode == (0o755 if row["mode"] == "100755" else 0o644),
             "Actual candidate bytes/mode differ: " + path)
        tuples.append(row)
        if path in ("tools/lean_source.py", "tools/registry_fragments.py"):
            verified_helpers[path] = raw
        if path in dependency_paths:
            dependency_bodies[path] = raw
    for dep in prior_packet["existing_dependency_rows"]:
        row = expected.get(dep["new_path"])
        need(row is not None and all(row[k] == dep["frozen_f145_identity"][k]
             for k in ("bytes", "git_blob", "sha256", "mode")), "Frozen dependency changed")
    for dep in previous_packet["existing_dependency_rows"]:
        row = expected.get(dep["new_path"])
        need(row == dep["base_a24ad_identity"] and dep["new_path"] in prior_base,
             "Exact preserved NEW8 frozen/prior106 direct dependency changed")
    registry = module("registry_fragments", root / "tools/registry_fragments.py",
                      verified_helpers["tools/registry_fragments.py"])
    lexical = module("lean_source", root / "tools/lean_source.py", verified_helpers["tools/lean_source.py"])
    consumer = module("p196_changed_native_consumer", root / "tools/check_composed_evidence.py",
                      checked(root / "tools/check_composed_evidence.py", CONSUMER))
    snap = consumer.snapshot(root)
    math = {p: r["git_blob"] for p, r in expected.items() if mathematical(p)}
    census = {"native_repository_inputs": len(tuples), "mathematical_inputs": len(math),
        "lean_modules": len(snap["source_modules_sha256"]),
        "registry_fragments": sum(path.startswith("lean/registry.d/") and path.endswith(".json")
                                  for path in current),
        "registered_projects": len(snap["registry"]["projects"]),
        "registered_endpoint_entries": sum(len(project["endpoints"])
            for project in snap["registry"]["projects"].values())}
    need(snap["input_git_blob_sha1"] == math and len(math) == 7777 and len(tuples) == 7781
         and len(snap["source_modules_sha256"]) == 7146 and len(snap["registry"]["projects"]) == 627
         and census == packet["conditional_census"]
         and census == contract["scope"]["conditional_census_for_exact_6931_plus_pair"],
         "Exact actual FixedCarryHead native/mathematical census differs")
    need(snap["toolchain"] == inventory["runtime_pins"]["TOOLCHAIN"]
         and sorted(snap["registry"]["allowed_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
         "Toolchain/axiom policy changed")
    # Read every genuine baseline registry object before invoking --changed.
    # Any failure here stops before native execution, never falls back to full.
    old = registry.decode_registry(git(root, "show", BASE + ":lean/registry.json").decode(), "baseline registry")
    fragments = [p for p in sorted(base) if p.startswith("lean/registry.d/") and p.endswith(".json")]
    batch = git(root, "cat-file", "--batch",
                input_bytes="".join(BASE + ":" + p + "\n" for p in fragments).encode())
    offset = 0
    for path in fragments:
        end = batch.index(b"\n", offset)
        oid, kind, size = batch[offset:end].split()
        need(kind == b"blob" and oid.decode() == base[path]["git_blob"], "Baseline fragment unavailable")
        offset = end + 1
        raw = batch[offset:offset + int(size)]
        offset += int(size)
        need(batch[offset:offset + 1] == b"\n", "Baseline batch boundary differs")
        offset += 1
        name, project = registry.parse_fragment(raw.decode(), path)
        need(name not in old["projects"], "Duplicate baseline project")
        old["projects"][name] = project
    need(offset == len(batch) and len(fragments) == 626 and len(old["projects"]) == 626
         and hashlib.sha256(json.dumps(old, sort_keys=True).encode()).hexdigest()
             == PRIOR_REGISTRY_SHA256,
         "Genuine baseline registry incomplete or different")
    new_projects = {}
    for row in packet["files"]:
        if row["role"] == "registry":
            name, entry = registry.parse_fragment(row["complete_utf8"], row["path"])
            need(name not in old["projects"] and name not in new_projects, "New registry project collides")
            new_projects[name] = entry
    need(snap["registry"]["projects"] == {**old["projects"], **new_projects}
         and set(new_projects) == {SELECTED_PROJECT},
         "Current contracts are not exactly the unchanged626 contracts plus FixedCarryHead")
    selected = new_projects[SELECTED_PROJECT]
    need(selected["roots"] == [SELECTED_MODULE] and selected["modules"] == [SELECTED_MODULE]
         and selected["endpoints"] == ENDPOINTS
         and selected["endpoint_modules"] == {endpoint: SELECTED_MODULE for endpoint in ENDPOINTS},
         "FixedCarryHead module or endpoint ownership differs")
    imports = []
    for row in packet["files"]:
        if row["role"] != "lean":
            continue
        for dep in lexical.imports(row["complete_utf8"]):
            need(dep in snap["source_modules_sha256"] if dep.startswith("P196.")
                 else dep in ("Init", "Std"), "Missing/unexpected import: " + dep)
            imports.append({"path": row["path"], "module": dep})
    need(set(dependency_bodies) == dependency_paths, "Static dependency payload is missing")
    for name, row in dependency_rows.items():
        path = row["path"]
        need(path == "lean/" + name.replace(".", "/") + ".lean"
             and row["mode"] == "100644"
             and all(expected[path][key] == row[key] for key in ("bytes", "git_blob", "sha256", "mode"))
             and lexical.imports(dependency_bodies[path].decode("utf-8")) == row["imports"]
             and (path in base) == (name != SELECTED_MODULE),
             "Actual preserved dependency identity/import differs: " + name)
    visited, external, pending = set(), {"Init"}, [SELECTED_MODULE]
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        need(name in dependency_rows, "Unlisted project dependency: " + name)
        visited.add(name)
        for dep in dependency_rows[name]["imports"]:
            if dep.startswith("P196."):
                pending.append(dep)
            else:
                external.add(dep)
    need(visited == set(dependency_rows) and sorted(external) == closure["external_imports"],
         "Actual lexical closure differs from the preserved 196-module source closure")
    index, _ = read(root / ".git/index")
    stage = git(root, "ls-files", "--stage", "-z")
    guards = {"candidate_commit": args.candidate_commit, "candidate_tree": args.candidate_tree,
        "genuine_comparison_base": BASE, "isolated_materialization_base_tree": BASE_TREE,
        "canonical_workspace_tree_reference": CANONICAL_FROZEN_TREE,
        "index": identity(index), "stage_stream": identity(stage),
        "native_tuple_count": len(tuples), "native_tuple_sha256": hashlib.sha256(canonical(tuples)).hexdigest(),
        "mathematical_input_count": len(math), "mathematical_input_sha256": hashlib.sha256(canonical(math)).hexdigest(),
        "control_commit": execution["GITHUB_SHA"],
        "actual_census": census, "preserved_predecessor": PRIOR_BASE,
        "preserved_predecessor_tree": PRIOR_BASE_TREE,
        "comparison_registry_sha256": PRIOR_REGISTRY_SHA256,
        "dependency_closure": {key: packet["source_basis"]["dependency_closure"][key]
                               for key in ("bytes", "git_blob", "sha256")},
        "selected_module": SELECTED_MODULE, "selected_project": SELECTED_PROJECT,
        "selected_endpoints": ENDPOINTS}
    return root, out, inventory, packet, consumer, snap, execution, guards, imports

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight", "finalize"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--candidate-commit", required=True)
    parser.add_argument("--candidate-tree", required=True)
    args = parser.parse_args()
    root, out, inventory, packet, consumer, snap, execution, guards, imports = capture(args)
    if args.action == "preflight":
        need(out.is_dir(), "Outside evidence directory is missing")
        put(out / "candidate-input-snapshot.json", {
            "schema": "p196.isolated-changed-native.inputs.v1",
            "status": "EXACT_INPUTS_BOUND_NOT_NATIVE_ACCEPTANCE",
            "execution": execution, "guards": guards,
            "input_pins": INPUTS, "runtime_controls": CONTROLS, "consumer": CONSUMER,
            "new_imports": imports, "native_verification": "not-run",
            "original_path_acceptance_reused": False})
        print(json.dumps({"input_preflight": "passed", "native_acceptance": False,
                          "candidate_commit": args.candidate_commit,
                          "native_inputs": guards["native_tuple_count"]}, sort_keys=True))
        return 0
    before_raw, _ = read(out / "candidate-input-snapshot.json", 8 << 20)
    before = parse(before_raw)
    need(before["status"] == "EXACT_INPUTS_BOUND_NOT_NATIVE_ACCEPTANCE"
         and before["execution"] == execution and before["guards"] == guards,
         "Source/index/controller guards changed")
    phase_raw, _ = read(out / "changed-verification.json", 8 << 20)
    phase = parse(phase_raw)
    need(phase["status"] == "passed" and type(phase["returncode"]) is int and phase["returncode"] == 0
         and type(phase["runner_exit_code"]) is int and phase["runner_exit_code"] == 0,
         "Original changed-verification phase did not pass")
    need(all(phase["run"].get(k) == v for k, v in execution.items())
         and phase["run"].get("P196_CANDIDATE_COMMIT") == args.candidate_commit
         and phase["run"].get("P196_CANDIDATE_TREE") == args.candidate_tree, "Actual phase execution differs")
    argv = ["python3", "-B", "tools/verify.py", "--changed", BASE,
            "--report-json", str(out / "extension-verification.json")]
    need(phase["argv"] == argv and phase["argv_exact"] is True and phase["cwd"] == str(root)
         and phase["timeout_seconds"] == 17880, "Actual verifier invocation/bound differs")
    log_raw, _ = read(out / "changed-verification.log", 256 << 20)
    need(phase["log"]["sha256"] == identity(log_raw)["sha256"]
         and phase["log"]["bytes"] == len(log_raw), "Original phase log differs")
    report_raw, _ = read(out / "extension-verification.json", 16 << 20)
    report = parse(report_raw)
    need(type(report["schema"]) is int and report["schema"] == 1 and report["status"] == "passed"
         and report["mode"] == "changed" and report["base"] == BASE and not report.get("full_check_reasons")
         and report["source_commit"] == args.candidate_commit, "Changed-only report/base binding differs")
    for field in ("toolchain", "source_modules_sha256"):
        need(report[field] == snap[field], "Report source snapshot differs: " + field)
    expected_endpoints = sum(len(p["endpoints"]) for p in snap["registry"]["projects"].values())
    need(report["registry_sha256"] == hashlib.sha256(json.dumps(snap["registry"], sort_keys=True).encode()).hexdigest()
         and report["registered_projects"] == 627 and report["registered_endpoint_entries"] == expected_endpoints
         and expected_endpoints == 12930, "Report registry scope differs")
    for field in ("verification_script_sha256", "verification_support_sha256", "allowed_axioms"):
        need(report[field] == inventory["expected_native_report_identity_fields"][field],
             "Verifier/support/policy differs")
    for phase_name, field in (("build", "returncode"), ("build", "selected_module_count"),
            ("kernel_replay", "module_count"), ("kernel_replay", "accepted_unchanged_count"),
            ("kernel_replay", "requested_replay_count"), ("kernel_replay", "incomplete_count"),
            ("axioms", "endpoint_entries_checked")):
        need(type(report["phases"][phase_name][field]) is int, "Report count is not an actual integer")
    consumer.validate_phases(report, "FixedCarryHead relocated-identity extension")
    new_modules = {r["path"][5:-5].replace("/", ".") for r in packet["files"] if r["role"] == "lean"}
    new_projects = {next(iter(parse(r["complete_utf8"].encode()))) for r in packet["files"] if r["role"] == "registry"}
    need(new_modules == {SELECTED_MODULE} and report["requested_build_modules"] == [SELECTED_MODULE]
         and new_projects == {SELECTED_PROJECT} and report["requested_audit_projects"] == [SELECTED_PROJECT]
         and set(report["endpoint_audits"]) == new_projects
         and report["phases"]["build"]["selected_module_count"] == 1
         and report["phases"]["kernel_replay"]["module_count"] == 1
         and set(report["phases"]["kernel_replay"]["accepted_module_keys"]) == {SELECTED_MODULE}
         and report["phases"]["axioms"]["endpoint_entries_checked"] == 5,
         "Exact one-module build/replay and five-endpoint audit scope differs")
    for name, audit in report["endpoint_audits"].items():
        need(audit["requested"] == snap["registry"]["projects"][name]["endpoints"],
             "Audited endpoint contract differs")
    runtime_raw, _ = read(out / "runtime/runtime-preparation.json", 8 << 20)
    runtime = parse(runtime_raw)
    need(runtime["status"] == "tools-prepared"
         and runtime["toolchain"] == inventory["runtime_pins"]["TOOLCHAIN"]
         and runtime["lean"]["githash"] == inventory["runtime_pins"]["LEAN_COMMIT"]
         and runtime["checker_source"]["commit"] == inventory["runtime_pins"]["CHECKER_COMMIT"]
         and report["compiler_version"] == runtime["lean"]["version"]
         and report["compiler_version"] ==
             "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
         "Actual runtime binding differs")
    if runtime["replay_cache"]["action"] != "retained-exact-tool-bound-ledger":
        need(report["phases"]["kernel_replay"]["accepted_unchanged_count"] == 0,
             "Unbound replay acceptance was reused")
    need(("ALL CHECKS PASSED (changed files only, against " + BASE + ")").encode() in log_raw.splitlines(),
         "Original verifier terminal success line missing")
    receipt = {
        "schema": "p196.isolated-changed-native.receipt.v1",
        "status": "CHANGED_NATIVE_REPORT_PASSED_COMPOSITION_PENDING",
        "execution": execution, "guards": guards, "source_guards_unchanged": True,
        "input_preflight": identity(before_raw), "phase": identity(phase_raw),
        "raw_report": {"path": "extension-verification.json", **identity(report_raw)},
        "raw_log": identity(log_raw), "runtime_preparation": identity(runtime_raw),
        "selected_build_modules": report["requested_build_modules"],
        "selected_audit_projects": report["requested_audit_projects"],
        "kernel_replay": report["phases"]["kernel_replay"],
        "endpoint_entries_checked": report["phases"]["axioms"]["endpoint_entries_checked"],
        "composition": "Pending the genuine fresh full archive, exact prior106 raw extension, accepted NEW8 raw extension, then this third raw extension through the unchanged checker.",
        "full_baseline_run_duplicated": False, "old_path_acceptance_relabelled": False,
        "whole_repository_organization": "pending", "main_publication": "not-performed", "P196": "unresolved"}
    put(out / "changed-native-receipt.json", receipt)
    print(json.dumps({"status": receipt["status"], "selected_modules": len(report["requested_build_modules"]),
                      "audited_projects": len(report["requested_audit_projects"]),
                      "actual_source_commit": report["source_commit"]}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
