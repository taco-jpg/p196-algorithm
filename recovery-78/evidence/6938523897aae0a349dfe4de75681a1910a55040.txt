#!/usr/bin/env python3
"""Exact public map derivation and generated-family binding.

The reviewed ordinary public controller invokes this adapter. Only read-only
local Git commands and the unchanged public validator run here. Generators,
audit commands, native verification and publication remain separate.
"""
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import traceback

SCHEMA = "p196.public-manifest-binding-cli.v1"
MAX_BLOB = 100663296
MAX_EVIDENCE = 2147483648
MAX_PATHS = 146904
MAP_PATH = "docs/history/physical_migration.json"
BASE = "517b895d18591aaa1fb7730d1e016de89cc23153"
OBSERVED = "869a38e8edb46b7d79802296fa0acb639d7a11a6"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def safe(root, name):
    need(isinstance(name, str) and name and not name.startswith("/")
         and "\\" not in name and "\0" not in name
         and all(p not in ("", ".", "..") for p in name.split("/")), "Safe relative path")
    root = root.resolve(strict=True)
    result = root
    for part in name.split("/"):
        result = result / part
        need(not result.is_symlink(), "No linked input or output path")
    need(result.resolve(strict=False).is_relative_to(root), "Contained path")
    return result


def read(path):
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and not path.is_symlink() and st.st_size <= MAX_BLOB,
         "Bounded regular input: " + str(path))
    raw = path.read_bytes()
    need(len(raw) == st.st_size, "Stable whole input size")
    return raw, "100755" if st.st_mode & stat.S_IXUSR else "100644"


def digest_file(path):
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and not path.is_symlink() and st.st_size <= MAX_BLOB,
         "Bounded regular fingerprint input")
    sha, git = hashlib.sha256(), hashlib.sha1()
    git.update(b"blob " + str(st.st_size).encode() + b"\0")
    total = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(1048576)
            if not block:
                break
            total += len(block)
            sha.update(block)
            git.update(block)
    need(total == st.st_size, "Complete fingerprint stream")
    return {"identity": {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()},
            "mode": "100755" if st.st_mode & stat.S_IXUSR else "100644"}


class Evidence:
    def __init__(self, path, repo):
        self.root = path.absolute()
        need(not self.root.exists() and not self.root.is_relative_to(repo),
             "New external evidence directory")
        self.root.mkdir(mode=0o700, parents=True)
        self.bytes = 0
        self.rows = []

    def write(self, name, raw):
        need(type(raw) is bytes and len(raw) <= MAX_BLOB, "Evidence object bound")
        self.bytes += len(raw)
        need(self.bytes <= MAX_EVIDENCE, "Complete evidence byte bound")
        path = safe(self.root, name)
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        need(digest_file(path)["identity"] == identity(raw), "Whole evidence readback")
        pin = {"file": name, "identity": identity(raw), "mode": "100644"}
        self.rows.append(pin)
        return pin

    def json(self, name, value):
        return self.write(name, encode(value))

    def large_json(self, name, value):
        """Retain one complete JSON proof without enlarging any evidence bound."""
        safe(self.root, name)
        raw = encode(value)
        if len(raw) <= MAX_BLOB:
            return self.write(name, raw)
        need(len(raw) <= MAX_EVIDENCE - self.bytes, "Multipart evidence total bound")
        chunk_bytes = min(4194304, MAX_BLOB)
        need(chunk_bytes > 0, "Positive evidence part bound")
        parts = []
        for number, offset in enumerate(range(0, len(raw), chunk_bytes)):
            body = raw[offset:offset + chunk_bytes]
            parts.append({"file": name + ".parts/%04d.bin" % number,
                          "offset": offset, "identity": identity(body), "mode": "100644"})
        whole = identity(raw)
        descriptor = {
            "schema": SCHEMA + ".multipart-json", "original_name": name,
            "encoding": "utf-8", "whole": whole, "parts": parts,
            "part_byte_limit": chunk_bytes, "complete_byte_inverse": True,
            "qualification": "Concatenate every part in listed order, check all part and whole identities, then decode the complete original JSON proof.",
        }
        index_raw = encode(descriptor)
        need(len(index_raw) <= MAX_BLOB, "Multipart evidence index bound")
        need(self.bytes + len(raw) + len(index_raw) <= MAX_EVIDENCE,
             "Multipart evidence total including index")
        for part in parts:
            offset = part["offset"]
            saved = self.write(part["file"], raw[offset:offset + part["identity"]["bytes"]])
            need(saved == {k: part[k] for k in ("file", "identity", "mode")},
                 "Multipart evidence exact stored part")
        sha256 = hashlib.sha256()
        git_sha1 = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0")
        count = 0
        for part in parts:
            body, mode = read(safe(self.root, part["file"]))
            need(mode == part["mode"] and identity(body) == part["identity"]
                 and part["offset"] == count, "Multipart evidence part readback")
            count += len(body)
            sha256.update(body)
            git_sha1.update(body)
        need({"bytes": count, "sha256": sha256.hexdigest(),
              "git_blob": git_sha1.hexdigest()} == whole,
             "Multipart evidence complete byte inverse")
        return self.write(name, index_raw)


def git(repo, argv, maximum=MAX_BLOB):
    command = [shutil.which("git") or "git"] + argv
    result = subprocess.run(command, cwd=repo, capture_output=True, timeout=120, check=False,
                            env={**os.environ, "GIT_TERMINAL_PROMPT": "0",
                                 "GIT_NO_REPLACE_OBJECTS": "1", "GIT_OPTIONAL_LOCKS": "0"})
    need(result.returncode == 0 and len(result.stdout) <= maximum
         and len(result.stderr) <= 1048576,
         "Bounded read-only Git command: " + repr(argv) + "; " + result.stderr[:1000].decode(errors="replace"))
    return result.stdout


def commit(repo, expected):
    need(set(expected) == {"commit", "tree"}
         and all(re.fullmatch(r"[0-9a-f]{40}", expected[k]) for k in expected),
         "Exact public commit/tree selectors")
    need(git(repo, ["rev-parse", expected["commit"] + "^{commit}"]).decode().strip()
         == expected["commit"], "Exact commit exists")
    need(git(repo, ["rev-parse", expected["commit"] + "^{tree}"]).decode().strip()
         == expected["tree"], "Exact tree exists")


def tree(repo, selected, evidence, label):
    commit(repo, selected)
    raw = git(repo, ["ls-tree", "-r", "-z", "-l", "--full-tree", selected["commit"]])
    evidence.write("trees/" + label + ".ls-tree", raw)
    entries = {}
    need(raw.endswith(b"\0"), "Complete local tree stream")
    for record in raw[:-1].split(b"\0"):
        header, name = record.split(b"\t", 1)
        mode, kind, blob, size = header.decode("ascii").split()
        path = name.decode("utf-8", errors="strict")
        safe(repo, path)
        need(kind == "blob" and mode in ("100644", "100755")
             and re.fullmatch("[0-9a-f]{40}", blob) and size.isdecimal()
             and path not in entries, "Exact supported local tree tuple")
        entries[path] = {"mode": mode, "type": kind, "git_blob": blob, "bytes": int(size)}
    need(len(entries) <= MAX_PATHS, "Selected finite public tracked-path limit")
    return entries


def bind_input(controls, descriptor):
    need(set(descriptor) >= {"file", "identity"}, "Typed fixture descriptor")
    raw, mode = read(safe(controls, descriptor["file"]))
    need(mode == descriptor.get("mode", "100644") and identity(raw) == descriptor["identity"],
         "Exact complete fixture: " + descriptor["file"])
    return raw


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    need(spec is not None and spec.loader is not None, "Exact module loader")
    obj = importlib.util.module_from_spec(spec)
    sys.modules[name] = obj
    spec.loader.exec_module(obj)
    return obj


def controls_and_modules(repo, controls, plan):
    need(plan.get("schema") == SCHEMA + ".plan" and plan.get("remote_writes") is False
         and plan.get("native_commands") is False and plan.get("private_controllers") is False,
         "Ordinary public plan scope")
    need(plan["limits"] == {"manifest_bytes": MAX_BLOB, "tracked_paths": MAX_PATHS,
                           "evidence_bytes": MAX_EVIDENCE}, "Literal public limits")
    for name, pin in plan["source_pins"].items():
        need(digest_file(safe(repo, name))["identity"] == pin, "Exact public source: " + name)
    for name, pin in plan["control_pins"].items():
        need(digest_file(safe(controls, name))["identity"] == pin, "Exact public control: " + name)
    required = {
        "tools/physical_migration.py", "tools/maintenance_preservation_edits.py",
        "tools/maintenance_preservation_map.py", "tools/maintenance_history_accounting.py",
        "tools/audit_preservation.py", "tools/research_catalog.py", "tools/catalog_source_payload.py",
        "tools/reference_audit_support.py", "tools/audit_checkpoints.py"}
    need(required <= set(plan["source_pins"]), "Complete literal public primitive domain")
    need({"public_manifest_binding_cli.py", "public_manifest_rebind_core.py",
          "public_generated_manifest_binding.py"} <= set(plan["control_pins"]),
         "Exact new control domain")
    sys.path.insert(0, str(repo / "tools"))
    P = module(repo / "tools/physical_migration.py", "physical_migration")
    L = module(repo / "tools/maintenance_preservation_edits.py", "maintenance_preservation_edits")
    B = module(repo / "tools/maintenance_preservation_map.py", "maintenance_preservation_map")
    A = module(repo / "tools/maintenance_history_accounting.py", "maintenance_history_accounting")
    C = module(controls / "public_manifest_rebind_core.py", "public_manifest_rebind_core")
    G = module(controls / "public_generated_manifest_binding.py", "public_generated_manifest_binding")
    if plan["context"].get("historical_origin_selection") is not None:
        need(plan["control_pins"].get("public_historical_origin_insertion.py") == C.HISTORICAL_ORIGIN_VALIDATOR_PIN,
             "Source-bound measured-origin validator")
        need(plan["source_pins"].get("tools/historical_origins.py") == {'bytes': 24571, 'git_blob': 'e620f910e6b40b2dc10b5e4507c00b96f15b205b', 'sha256': '7500273c994d388b86a5f6662876b8f1449e97e7c5fe00036426ee1253683e09'},
             "Literal adopted origin reader required")
    need(C.MAX_MANIFEST_BYTES == MAX_BLOB and C.BASE_COMMIT == BASE and A.MAX_CORRECTIONS == 3,
         "Unchanged preservation and correction limits")
    need(plan["baseline"]["commit"] == BASE and plan["inspected"]["commit"] == OBSERVED,
         "Exact observed and original public endpoints")
    commit(repo, plan["target"])
    need(git(repo, ["rev-parse", "HEAD"]).decode().strip() == plan["target"]["commit"],
         "Exact selected checkout")
    catalog_source, _ = read(safe(repo, "tools/research_catalog.py"))
    assignments = [n for n in ast.parse(catalog_source).body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "OUTPUTS" for t in n.targets)]
    need(len(assignments) == 1, "One original research_catalog.OUTPUTS authority")
    catalog = tuple(ast.literal_eval(assignments[0].value))
    ref = module(repo / "tools/reference_audit_support.py", "reference_audit_support")
    migration = P.load_migration(repo, required=True)
    references = tuple(sorted(migration.resolve(p) for p in ref.OUTPUTS))
    domains = {"catalog": catalog, "references": references,
               "checkpoints": ("docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv")}
    need(catalog == G.selected_domains(plan["context"])["catalog"] and set(references) == set(G.REFERENCES)
         and domains["checkpoints"] == G.CHECKPOINTS,
         "Selected-version assertions for original generated domains")
    return C, G, B, L, P, A, domains


def original_reader(repo, baseline):
    expected = {row["git_blob"]: row["bytes"] for row in baseline.values()}

    def get(blob):
        need(blob in expected and expected[blob] <= MAX_BLOB, "Selected original object")
        raw = git(repo, ["cat-file", "blob", blob])
        need(len(raw) == expected[blob] and identity(raw)["git_blob"] == blob,
             "Complete original Git object")
        return raw
    return get


def validate(repo, raw, baseline, P, evidence):
    migration = P.PhysicalMigration(repo, json.loads(raw))
    migration._baseline = {p: (r["git_blob"], r["mode"], r["type"]) for p, r in baseline.items()}
    failures = migration.validate()
    receipt = {"scope": "unchanged public physical_migration.validate",
               "map": identity(raw), "errors": failures, "passed": not failures,
               "native_acceptance": False}
    evidence.json("public-validator.json", receipt)
    need(not failures, "Unchanged public physical validator refused candidate")
    return receipt


def atomic_replace(path, old, new):
    need(type(new) is bytes and len(new) <= MAX_BLOB, "Bounded replacement")
    actual, mode = read(path)
    need(actual == old and mode == "100644", "Exact current replacement preimage")
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(prefix=".public-map-", dir=path.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(new)
            stream.flush()
            os.fsync(stream.fileno())
        temporary.chmod(0o644)
        need(digest_file(temporary)["identity"] == identity(new), "Prepared exact replacement")
        need(read(path)[0] == old, "Unchanged final replacement preimage")
        os.replace(temporary, path)
        temporary = None
        need(read(path)[0] == new, "Exact replacement readback")
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def previous(repo, descriptor_path, plan):
    raw, _ = read(descriptor_path)
    record = json.loads(raw)
    need(record.get("schema") == SCHEMA + ".result" and record.get("status") == "PASS"
         and record.get("target") == plan["target"] and record.get("map_written") is True,
         "Exact preceding successful public binding")
    actual, _ = read(safe(repo, MAP_PATH))
    need(identity(actual) == record["after_manifest"], "Preceding exact current map")
    return raw, record


def optional_historical_origin_inputs(repo, controls, context, evidence):
    """Authenticate one optional bundle for inspection, proposal and production."""
    selection = context.get("historical_origin_selection")
    if selection is None:
        return None
    need(type(selection) is dict and type(selection.get("inputs")) is dict,
         "Exact selected native input map")
    I = module(controls / "public_historical_origin_insertion.py", "public_historical_origin_insertion")
    O = module(repo / "tools/historical_origins.py", "_public_measured_historical_origins")
    bodies = {}
    for role, descriptor in selection["inputs"].items():
        need(type(role) is str and (role in I.BASE_ROLES or re.fullmatch(r"fetch-[0-9]{3}\.(stdout|stderr)\.log", role)),
             "Exact selected native diagnostic role")
        body = bind_input(controls, descriptor)
        evidence.write("inputs/historical-origins/" + role + ".bytes", body)
        bodies[role] = body
    return {"validator": I, "reader": O, "bodies": bodies}



def literal_extension_relocations(operations, C):
    """Represent an unambiguous same-stage D+A as the existing literal R.

    A deletion is never admitted on its own. The selected original operations
    remain unchanged and are retained by the caller beside this exact inverse.
    The existing Core then checks every preimage, absent destination, complete
    tree, commit chain and original-owner relocation rule without modification.
    """
    need(type(operations) is list and operations,
         "Complete selected extension operation list")
    if not any(type(op) is dict and op.get("operation") == "D" for op in operations):
        return operations, []
    need(all(type(op) is dict and op.get("operation") in ("A", "M", "R", "D")
             for op in operations), "Known selected extension operations")
    paths = [C.safe_name(op.get("path")) for op in operations]
    need(len(set(paths)) == len(paths) and C.MAP_PATH not in paths,
         "Unique non-map selected extension paths")
    fields = {"operation", "path", "before", "after"}
    tuple_fields = {"mode", "type", "git_blob", "bytes"}
    additions = [i for i, op in enumerate(operations) if op["operation"] == "A"]
    paired_additions, replacements, pairs = set(), {}, []
    for i, deleted in enumerate(operations):
        if deleted["operation"] != "D":
            continue
        need(set(deleted) == fields and deleted["after"] is None
             and type(deleted["before"]) is dict
             and set(deleted["before"]) == tuple_fields,
             "Literal relocation deletion has one complete preimage")
        C.typed_tree({deleted["path"]: deleted["before"]})
        matches = [j for j in additions
                   if operations[j].get("before") is None
                   and operations[j].get("after") == deleted["before"]]
        need(len(matches) == 1 and matches[0] not in paired_additions,
             "Deletion requires one unambiguous same-stage literal addition")
        j = matches[0]
        added = operations[j]
        need(set(added) == fields and added["path"] != deleted["path"]
             and type(added["after"]) is dict
             and set(added["after"]) == tuple_fields,
             "Literal relocation addition has one complete destination tuple")
        C.typed_tree({added["path"]: added["after"]})
        relocation = {"operation": "R", "path": deleted["path"],
                      "destination": added["path"], "before": deleted["before"],
                      "after": added["after"]}
        replacements[i] = relocation
        paired_additions.add(j)
        pairs.append({"delete_index": i, "addition_index": j,
                      "original_delete": deleted, "original_addition": added,
                      "literal_relocation": relocation})
    normalized = [replacements.get(i, op) for i, op in enumerate(operations)
                  if i not in paired_additions]
    need(len(normalized) + len(pairs) == len(operations),
         "Every normalized relocation consumes exactly one addition")
    inverse, cursor = [], 0
    for i, op in enumerate(operations):
        if i in paired_additions:
            inverse.append(op)
        else:
            selected = normalized[cursor]
            cursor += 1
            need(selected == replacements.get(i, op),
                 "Literal normalized operation correspondence")
            inverse.append(op if i in replacements else selected)
    need(cursor == len(normalized) and inverse == operations,
         "Complete original extension operation inverse")
    return normalized, pairs


def do_derive(repo, controls, plan, evidence, libraries, *, inspect_formatting=False):
    C, G, B, L, P, A, domains = libraries
    need(git(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=all"]) == b"",
         "Clean initial public checkout")
    baseline = tree(repo, plan["baseline"], evidence, "baseline")
    inspected = tree(repo, plan["inspected"], evidence, "inspected")
    current = tree(repo, plan["target"], evidence, "target")
    need(len(baseline) == plan["baseline_files"] and len(inspected) == plan["inspected_files"],
         "Exact measured complete tree counts")
    raw, mode = read(safe(repo, MAP_PATH))
    need(mode == "100644", "Manifest mode")
    evidence.write("before-map.json", raw)
    fixtures = {}
    for role in ("stale_rows", "baseline_observations", "relocations", "prior_additions"):
        body = bind_input(controls, plan["fixtures"][role])
        evidence.write("inputs/" + role + ".json", body)
        fixtures[role] = json.loads(body)
    need(fixtures["relocations"]["inspected_target"] == plan["inspected"]
         and fixtures["relocations"]["baseline"] == plan["baseline"]
         and fixtures["prior_additions"]["map_before"] == plan["context"]["map_before"],
         "Exact relocation/prior-source input endpoints")
    for observation in fixtures["baseline_observations"]:
        need(baseline.get(observation["old_path"]) == observation["baseline"]
             and inspected.get(observation["current_path"]) == observation["actual"],
             "Exact complete original baseline observation")
    prior_bodies = {}
    for record in fixtures["prior_additions"]["sources"]:
        body = record["complete_utf8"].encode("utf-8")
        need(identity(body) == record["identity"]
             and record["identity"]["git_blob"] not in prior_bodies,
             "Complete unique predecessor addition body")
        prior_bodies[record["identity"]["git_blob"]] = body
    need(len(prior_bodies) == 14, "All fourteen original predecessor additions")
    extension_normalizations = []
    extensions = []
    for number, descriptor in enumerate(plan["extensions"]):
        body = bind_input(controls, descriptor)
        evidence.write("inputs/extension-%03d.json" % number, body)
        stage = json.loads(body)
        need(stage.get("schema") == SCHEMA + ".extension"
             and stage.get("selection_status") == "ROOT_SELECTED_PUBLIC_PHYSICAL_TRANSITION"
             and stage.get("physical_adoption") is not None,
             "Explicit separately selected public extension")
        commit(repo, stage["source"])
        commit(repo, stage["target"])
        operations, relocation_pairs = literal_extension_relocations(stage["operations"], C)
        if relocation_pairs:
            extension_normalizations.append({
                "schema": SCHEMA + ".literal-relocation-normalization.v1",
                "selected_extension": identity(body), "source": stage["source"],
                "target": stage["target"], "physical_adoption": stage["physical_adoption"],
                "original_operations": stage["operations"], "operations": operations,
                "pairs": relocation_pairs, "complete_operation_inverse": True,
                "deletion_authority": False,
            })
        extensions.append({"source_commit": stage["source"]["commit"],
                           "target_commit": stage["target"]["commit"],
                           "operations": operations})
    context = dict(plan["context"])
    context["target_commit"] = plan["target"]["commit"]
    payload_number = 0

    def emit(kind, name, original, prior, final, proof):
        nonlocal payload_number
        prefix = "payloads/%04d/" % payload_number
        payload_number += 1
        record = {"kind": kind, "path": name}
        for label, body in (("original", original), ("prior", prior), ("current", final)):
            if body is not None:
                record[label] = evidence.write(prefix + label + ".bytes", body)
        record["proof"] = evidence.json(prefix + "proof.json", proof)
        return record

    def read_prior_addition(blob):
        # The retained fourteen bodies cover the original inspection only.
        # Core calls this after selecting an exact original new_files row.
        if blob in prior_bodies:
            return prior_bodies[blob]
        need(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
             "Exact predecessor addition selector")
        body = git(repo, ["cat-file", "blob", blob])
        need(type(body) is bytes and len(body) <= MAX_BLOB
             and identity(body)["git_blob"] == blob,
             "Exact whole predecessor addition Git object")
        return body

    options = {"inspect_formatting": True} if inspect_formatting else {}
    origin_inputs = optional_historical_origin_inputs(repo, controls, context, evidence)
    if origin_inputs is not None:
        options["historical_origin_inputs"] = origin_inputs
    result = C.derive(
        raw, baseline, inspected, current, context, fixtures["stale_rows"],
        fixtures["baseline_observations"], fixtures["relocations"]["relocations"], extensions,
        original_reader(repo, baseline), lambda name: read(safe(repo, name))[0],
        read_prior_addition, B, L, P, A, emit, **options)
    if inspect_formatting:
        need(result.get("schema") == "p196.public-map.row-format-inspection.v1"
             and result.get("status") == "MEASURED_UPSTREAM_DERIVATION_ONLY"
             and result.get("candidate_map_emitted") is False
             and result.get("map_written") is False
             and result.get("production_derivation_complete") is False
             and result.get("selection_status") == "UNSELECTED",
             "Exact unselected format-inspection result")
        need(read(safe(repo, MAP_PATH)) == (raw, mode)
             and git(repo, ["status", "--porcelain=v1", "-z",
                            "--untracked-files=all"]) == b"",
             "Format inspection leaves the complete checkout unchanged")
        saved = evidence.json("row-format-inspection.json", result)
        return {"before_manifest": identity(raw), "after_manifest": identity(raw),
                "map_written": False, "candidate_map_emitted": False,
                "production_derivation_complete": False,
                "public_validator": None, "inspection": saved,
                "inspection_status": result["status"],
                "unformatted_result_bytes": result["unformatted_result_bytes"],
                "eligible_count": result["eligible_count"],
                "eligible_total_saving": result["eligible_total_saving"],
                "generated_domains": domains,
                **({"extension_normalizations": extension_normalizations}
                   if extension_normalizations else {})}
    after = result.pop("map")
    evidence.write("after-map.json", after)
    evidence.large_json("map-forward-inverse.json", result.pop("map_evidence"))
    evidence.json("derivation.json", result)
    receipt = validate(repo, after, baseline, P, evidence)
    atomic_replace(safe(repo, MAP_PATH), raw, after)
    return {"before_manifest": identity(raw), "after_manifest": identity(after),
            "map_written": True, "public_validator": receipt,
            "selected_discrepancies_closed": len(result["selected_discrepancy_closure"]),
            "counts": result["counts"], "current_files": result["current_file_count"],
            "new_declarations": result["new_declarations"],
            "generated_domains": domains,
            **({"extension_normalizations": extension_normalizations}
               if extension_normalizations else {})}


def do_propose_format(repo, controls, plan, evidence, libraries,
                      inspection_path, selectors_path):
    """Write an unselected proposal only; production recomputes the full measurement."""
    C, G, B, L, P, A, domains = libraries
    need(git(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=all"]) == b"",
         "Clean format-proposal checkout")
    raw, mode = read(safe(repo, MAP_PATH))
    inspection_raw, _ = read(inspection_path)
    selectors_raw, _ = read(selectors_path)
    inspection, selectors = json.loads(inspection_raw), json.loads(selectors_raw)
    evidence.write("input-inspection.json", inspection_raw)
    evidence.write("input-selectors.json", selectors_raw)
    current = tree(repo, plan["target"], evidence, "format-proposal-target")
    context = dict(plan["context"])
    context["target_commit"] = plan["target"]["commit"]
    origin_inputs = optional_historical_origin_inputs(repo, controls, context, evidence)
    historical_origins = None
    if origin_inputs is not None:
        historical_origins = origin_inputs["validator"].prepare(
            raw, current, context, context["historical_origin_selection"], origin_inputs["bodies"],
            B, L, origin_inputs["reader"])
        C.checked_historical_insertion(raw, historical_origins, B, L)
    need(inspection.get("source_map") == identity(raw)
         and inspection.get("scope") == C.row_format_scope(context, current, L, historical_origins=historical_origins),
         "Exact current map and derivation-scope proposal")
    proposal = C.propose_row_format_selection(inspection, selectors, L)
    need(proposal["selection_status"] == "UNSELECTED_EXACT_FORMAT_PROPOSAL"
         and proposal["Root_review"] is None,
         "Proposal cannot supply Root formatting authority")
    selected = {(r["collection"], r["index"]): r for r in proposal["rows"]}
    pairs = []
    for event in B.events(raw):
        if event[0] != "row" or (event[1], event[2]) not in selected:
            continue
        _, collection, index, row, start, end = event
        record = selected[collection, index]
        before = raw[start:end]
        after = C.render_compact_row(row, L)
        need(before == L.render_row(row) and start == record["offset"]
             and identity(before) == record["before"]
             and identity(after) == record["after"]
             and len(before) - len(after) == record["saving"],
             "Complete actual unchanged legacy proposal pair")
        pairs.append({"collection": collection, "index": index, "offset": start,
                      "before": before.decode("utf-8"), "after": after.decode("utf-8"),
                      "before_identity": identity(before), "after_identity": identity(after),
                      "saving": len(before) - len(after)})
    need(len(pairs) == proposal["row_count"], "Complete actual proposal pair domain")
    pair_record = {"schema": "p196.public-map.unselected-format-pairs.v1",
                   "selection_status": proposal["selection_status"], "Root_review": None,
                   "proposal": identity(encode(proposal)), "source_map": identity(raw),
                   "pairs": pairs, "original_row_bytes_retained": True,
                   "candidate_map_emitted": False, "map_written": False}
    pair_pin = evidence.large_json("row-format-selected-pairs.json", pair_record)
    saved = evidence.json("row-format-proposal.json", proposal)
    need(read(safe(repo, MAP_PATH)) == (raw, mode)
         and git(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=all"]) == b"",
         "Format proposal leaves the complete checkout unchanged")
    return {"before_manifest": identity(raw), "after_manifest": identity(raw),
            "map_written": False, "candidate_map_emitted": False,
            "production_derivation_complete": False, "public_validator": None,
            "proposal": saved, "selected_pairs": pair_pin,
            "proposal_status": proposal["selection_status"],
            "Root_review": None, "row_count": proposal["row_count"],
            "saving": proposal["saving"],
            "projected_result_bytes": proposal["projected_result_bytes"],
            "qualification": "The proposal does not authenticate a supplied report as a completed production derivation. Root must bind its actual inspection custody; selected production recomputes and matches every measurement field."}


def capture_paths(repo, domains, context, G):
    names = [p for family in domains.values() for p in family]
    need(len(names) == len(set(names)), "Disjoint original generated output families")
    candidates = names + [G.S.LEGACY_PATH]
    present = {p for p in candidates if safe(repo, p).exists() or safe(repo, p).is_symlink()}
    selected = G.capture_names(context, present)
    need(set(selected) == set(names), "Exact selected physical capture domain")
    return selected


def all_output_pins(repo, domains, physical_paths=None):
    names = [p for family in domains.values() for p in family]
    need(len(names) == len(set(names)), "Disjoint original generated output families")
    selected = {p: p for p in names} if physical_paths is None else physical_paths
    need(set(selected) == set(names), "Complete physical output census")
    return {name: digest_file(safe(repo, selected[name])) for name in names}


def do_capture(repo, controls, plan, evidence, libraries, family, previous_path):
    C, G, B, L, P, A, domains = libraries
    prior_raw, prior_record = previous(repo, previous_path, plan)
    evidence.write("previous-result.json", prior_raw)
    baseline = tree(repo, plan["baseline"], evidence, "baseline")
    raw, _ = read(safe(repo, MAP_PATH))
    map_pin = evidence.write("before-map.json", raw)
    physical_paths = capture_paths(repo, domains, plan["context"], G)
    priors = {}
    for name in domains[family]:
        body, mode = read(safe(repo, physical_paths[name]))
        priors[name] = {"body": body, "mode": mode}
    context = dict(plan["context"])
    context["target_commit"] = plan["target"]["commit"]
    state = G.capture(raw, baseline, family, priors, context,
                      original_reader(repo, baseline), C, B, L, P, A)
    stored = {p: evidence.write("before/" + p, value["body"]) for p, value in priors.items()}
    capture = {"schema": SCHEMA + ".capture", "family": family, "target": plan["target"],
               "plan": plan, "before_manifest": map_pin, "before_outputs": stored,
               "all_output_pins": all_output_pins(repo, domains, physical_paths),
               "physical_input_paths": physical_paths, "generated_domains": domains,
               "prior_result": identity(prior_raw), "map_written": False,
               "native_acceptance": False}
    capture_pin = evidence.json("capture.json", capture)
    return {"before_manifest": identity(raw), "after_manifest": identity(raw),
            "map_written": False, "capture": capture_pin,
            "captured_family": family, "expected_outputs": list(state["paths"]),
            "previous_result": identity(prior_raw)}


def do_bind(repo, controls, plan, evidence, libraries, capture_path):
    C, G, B, L, P, A, domains = libraries
    capture_raw, _ = read(capture_path)
    capture = json.loads(capture_raw)
    need(capture.get("schema") == SCHEMA + ".capture"
         and capture["target"] == plan["target"] and capture["plan"] == plan
         and capture["generated_domains"] == {k: list(v) for k, v in domains.items()},
         "Exact selected capture plan, target and original domains")
    evidence.write("capture-input.json", capture_raw)
    folder = capture_path.resolve().parent
    before = bind_input(folder, capture["before_manifest"])
    current, _ = read(safe(repo, MAP_PATH))
    need(current == before, "Generator must preserve current manifest")
    family = capture["family"]
    need(family in domains and set(capture["before_outputs"]) == set(domains[family]),
         "Exact captured generated family")
    current_physical_paths = capture_paths(repo, domains, plan["context"], G)
    if "catalog_source_encoding" in plan["context"] and family == "catalog":
        need(current_physical_paths[G.S.SOURCE_PATH] == G.S.SOURCE_PATH,
             "Catalog generator completed the selected physical encoding transition")
    current_outputs = all_output_pins(repo, domains, current_physical_paths)
    need(set(capture["all_output_pins"]) == set(current_outputs), "Complete original output census")
    for path, pin in capture["all_output_pins"].items():
        if path not in domains[family]:
            need(current_outputs[path] == pin, "Generator changed a different output family")
    priors = {}
    for name, descriptor in capture["before_outputs"].items():
        priors[name] = {"body": bind_input(folder, descriptor), "mode": descriptor["mode"]}
    finals = {}
    for name in domains[family]:
        body, mode = read(safe(repo, name))
        need(mode == "100644", "Generated output executable-mode change")
        finals[name] = body
        evidence.write("actual-generated/" + name, body)
    baseline = tree(repo, plan["baseline"], evidence, "baseline")
    context = dict(plan["context"])
    context["target_commit"] = plan["target"]["commit"]
    state = G.capture(before, baseline, family, priors, context,
                      original_reader(repo, baseline), C, B, L, P, A)
    expected_inputs = {p: p for family_paths in domains.values() for p in family_paths}
    if "catalog_source_encoding" in plan["context"] and family == "catalog":
        source = next(s for s in state["sources"] if s["path"] == G.S.SOURCE_PATH)
        expected_inputs[G.S.SOURCE_PATH] = source["previous_path"]
        evidence.write("source-catalog/original.json", source["original"])
        evidence.write("source-catalog/prior.bin", source["prior"])
    need(capture.get("physical_input_paths") == expected_inputs,
         "Complete original physical capture paths")
    generator_source, _ = read(safe(repo, "tools/research_catalog.py"))
    result = G.close_family(state, finals, generator_source, C, B, L, P, A)
    after = result.pop("map")
    bound_finals = result.pop("finals")
    evidence.write("before-map.json", before)
    evidence.write("after-map.json", after)
    evidence.large_json("map-forward-inverse.json", result.pop("map_evidence"))
    evidence.large_json("binding.json", result)
    changed_after_generator = []
    for name in domains[family]:
        evidence.write("bound-generated/" + name, bound_finals[name])
        if bound_finals[name] != finals[name]:
            need(family == "catalog" and name == G.CSV_PATH,
                 "Only the exact catalog CSV size cell may change after render")
            changed_after_generator.append(name)
            atomic_replace(safe(repo, name), finals[name], bound_finals[name])
    receipt = validate(repo, after, baseline, P, evidence)
    atomic_replace(safe(repo, MAP_PATH), before, after)
    return {"before_manifest": identity(before), "after_manifest": identity(after),
            "map_written": True, "family": family, "capture": identity(capture_raw),
            "public_validator": receipt, "size_corrections": result.get("size_corrections", []),
            "post_render_paths": changed_after_generator,
            "before_outputs": result["before_output_pins"],
            "after_outputs": result["after_output_pins"], "generated_domains": domains}


def do_validate(repo, controls, plan, evidence, libraries, previous_path):
    C, G, B, L, P, A, domains = libraries
    previous_raw, old = previous(repo, previous_path, plan)
    evidence.write("previous-result.json", previous_raw)
    raw, _ = read(safe(repo, MAP_PATH))
    baseline = tree(repo, plan["baseline"], evidence, "baseline")
    receipt = validate(repo, raw, baseline, P, evidence)
    return {"before_manifest": identity(raw), "after_manifest": identity(raw),
            "map_written": True, "manifest_unchanged": True,
            "public_validator": receipt, "previous_result": identity(previous_raw)}


def do_consistent(repo, controls, plan, evidence, libraries, binding_paths):
    """Close one actual, unchanged complete generator sweep; no generator runs."""
    C, G, B, L, P, A, domains = libraries
    need(len(binding_paths) == 3, "One complete final three-family sweep")
    records, seen = [], set()
    for number, path in enumerate(binding_paths):
        body, _ = read(path)
        record = json.loads(body)
        evidence.write("binding-%d.json" % number, body)
        family = record.get("family")
        need(record.get("schema") == SCHEMA + ".result" and record.get("status") == "PASS"
             and record.get("operation") == "bind" and record.get("map_written") is True
             and record.get("target") == plan["target"] and family in domains
             and record.get("plan") == identity(encode(plan)) and family not in seen,
             "Exact successful final family binding")
        seen.add(family)
        need(record["before_manifest"] == record["after_manifest"]
             and record["before_outputs"] == record["after_outputs"]
             and not record["post_render_paths"],
             "Final generated sweep has not reached exact stability")
        if records:
            need(records[-1]["after_manifest"] == record["before_manifest"],
                 "Consecutive final generated binding chain")
        need(set(record["after_outputs"]) == set(domains[family]),
             "Final complete original family domain")
        for name, pin in record["after_outputs"].items():
            need(digest_file(safe(repo, name)) == pin, "Exact final generated file")
        records.append(record)
    need(seen == set(domains), "Every original generated family closed")
    current, _ = read(safe(repo, MAP_PATH))
    need(identity(current) == records[-1]["after_manifest"], "Exact stable current manifest")
    baseline = tree(repo, plan["baseline"], evidence, "baseline")
    receipt = validate(repo, current, baseline, P, evidence)
    return {"before_manifest": identity(current), "after_manifest": identity(current),
            "map_written": True, "manifest_unchanged": True,
            "all_generated_families_stable": True, "generated_domains": domains,
            "public_validator": receipt,
            "caller_obligation": "The outer public controller must separately bind successful original generator commands and final public audits to these three actual capture/bind intervals."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("derive", "capture", "bind", "validate", "consistent",
                                              "inspect-format", "propose-format"))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--plan", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--family", choices=("catalog", "references", "checkpoints"))
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--capture", type=Path)
    parser.add_argument("--bindings", type=Path, nargs=3)
    parser.add_argument("--format-inspection", type=Path)
    parser.add_argument("--format-selectors", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    controls = args.plan.resolve(strict=True).parent
    evidence = Evidence(args.output, repo)
    status = {"schema": SCHEMA + ".result", "status": "INCOMPLETE",
              "operation": args.operation, "map_written": False,
              "native_acceptance": False, "remote_writes": 0, "private_operations": 0}
    try:
        plan_raw, _ = read(args.plan)
        plan = json.loads(plan_raw)
        status["target"] = plan["target"]
        status["plan"] = identity(plan_raw)
        evidence.write("selected-plan.json", plan_raw)
        libraries = controls_and_modules(repo, controls, plan)
        status["entry_manifest"] = digest_file(safe(repo, MAP_PATH))["identity"]
        need((args.operation == "consistent") == (args.bindings is not None),
             "Exact final consistency argument domain")
        need((args.operation == "propose-format")
             == (args.format_inspection is not None and args.format_selectors is not None)
             and ((args.format_inspection is None) == (args.format_selectors is None)),
             "Exact separate format-proposal argument domain")
        if args.operation in ("derive", "inspect-format"):
            need(args.previous is None and args.capture is None and args.family is None,
                 "Exact derive argument domain")
            options = {"inspect_formatting": True} if args.operation == "inspect-format" else {}
            result = do_derive(repo, controls, plan, evidence, libraries, **options)
        elif args.operation == "propose-format":
            need(args.previous is None and args.capture is None and args.family is None,
                 "Exact format-proposal argument domain")
            result = do_propose_format(repo, controls, plan, evidence, libraries,
                                       args.format_inspection, args.format_selectors)
        elif args.operation == "capture":
            need(args.previous is not None and args.family is not None and args.capture is None,
                 "Exact capture argument domain")
            result = do_capture(repo, controls, plan, evidence, libraries, args.family, args.previous)
        elif args.operation == "bind":
            need(args.capture is not None and args.previous is None and args.family is None,
                 "Exact bind argument domain")
            result = do_bind(repo, controls, plan, evidence, libraries, args.capture)
        elif args.operation == "validate":
            need(args.previous is not None and args.capture is None and args.family is None,
                 "Exact validate argument domain")
            result = do_validate(repo, controls, plan, evidence, libraries, args.previous)
        else:
            need(args.previous is None and args.capture is None and args.family is None,
                 "Exact consistent argument domain")
            result = do_consistent(repo, controls, plan, evidence, libraries, args.bindings)
        status.update(result)
        status["status"] = "PASS"
    except BaseException as error:
        status["status"] = "FAILED"
        status["error_type"] = type(error).__name__
        status["error"] = str(error)
        evidence.write("exception.txt", traceback.format_exc().encode())
        try:
            status["observed_failure_manifest"] = digest_file(safe(repo, MAP_PATH))["identity"]
            status["map_written"] = ("entry_manifest" in status and
                                     status["observed_failure_manifest"] != status["entry_manifest"])
        except (OSError, ValueError):
            status["observed_failure_manifest"] = None
    status["complete_evidence_bytes_before_result"] = evidence.bytes
    status["evidence_records"] = evidence.rows.copy()
    evidence.json("result.json", status)
    print(json.dumps({"schema": SCHEMA + ".terminal", "status": status["status"],
                      "operation": args.operation, "result": identity(encode(status)),
                      "map_written": status["map_written"], "native_acceptance": False},
                     sort_keys=True), flush=True)
    return 0 if status["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
