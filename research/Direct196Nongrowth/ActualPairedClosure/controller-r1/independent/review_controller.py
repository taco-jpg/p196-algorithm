#!/usr/bin/env python3
"""Independent, data-only Actual20 R1 controller delta review.

No Lean, replay checker, network, provider-original acquisition, candidate, or
ref operation is performed. Actual old object/trace bytes are deliberately not
supplied. Expected copy receipts are models, never successful copy evidence.
"""
from __future__ import annotations
import argparse
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import sys
import tempfile

sys.dont_write_bytecode = True
OWNER = "0d5e74d84be5544925449600a3e64e340caf99e3"
BASE = "18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e"
FAILED = "db7b9622445ad439e6a206e1f700a370bdae95c7"
REPAIR_DIR = "research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1"
SCOPE = dict(new_modules=20, full_endpoints=22, new_native_stages=60,
             old_modules=57, old_selected_files=119, old_native_stages=0,
             project_closure=77)
INPUTS = {
    "proposal": ("build_v1/READY_PROPOSAL.json", 7634619,
                 "036f768d04280daa29975904f3af506cb09f2a06c0d80810e147e8f07b14aad6"),
    "baseline": ("inputs/BASELINE_PROPOSAL.json", 5899711,
                 "982baa3e2e7014119f14dfbc165a81c59f24d7b9eb52ccd95138e638f5f5ed37"),
    "original_review": ("inputs/ORIGINAL_CONTROLLER_REVIEW.json", 2084469,
                        "ec0909f41e60795f597716484078dba76f91322ad7df62cdf6740c5fe9778855"),
    "source_packet": ("inputs/SOURCE_PACKET.json", 1081842,
                      "acce9217f52c92f4184d4f81176e3c8f51ba74f5e80c1c08d19751dfb2c48be7"),
    "source_review": ("inputs/SOURCE_REVIEW.json", 118015,
                      "0d62098e2b7eb30086b7db7e071f03a227bdddaa2d97a65ada2f2010e06210ff"),
}

def dumps(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())

def core(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}

class Review:
    def __init__(self):
        self.checks = []
        self.rejections = []
    def check(self, condition, name, **evidence):
        if not condition:
            raise AssertionError(name + (": " + json.dumps(evidence, ensure_ascii=False) if evidence else ""))
        row = dict(name=name, passed=True)
        if evidence:
            row["evidence"] = evidence
        self.checks.append(row)
    def reject(self, name, fn, expected, fixture_root=None):
        try:
            fn()
        except (ValueError, FileNotFoundError, AssertionError) as exc:
            text = str(exc)
            self.check(expected in text, "Rejection reaches intended guard: " + name,
                       expected=expected)
            if fixture_root:
                text = text.replace(str(fixture_root), "<isolated-text-fixture>")
            self.rejections.append(dict(name=name, rejected=True,
                                        exception=type(exc).__name__, message=text))
            return
        raise AssertionError("Expected rejection did not occur: " + name)

def tree_identity(leaves):
    root = {}
    trees = {}
    for path, desc in leaves.items():
        parts = PurePosixPath(path).parts
        if not parts or PurePosixPath(path).is_absolute() or any(p in {"", ".", ".."} for p in parts):
            raise ValueError("Unsafe payload path")
        node = root
        for part in parts[:-1]:
            node = node.setdefault(part, {})
        if parts[-1] in node:
            raise ValueError("Duplicate payload path")
        node[parts[-1]] = desc["git_blob"]
    def walk(node, prefix):
        entries = []
        for name, value in node.items():
            is_tree = isinstance(value, dict)
            sha = walk(value, prefix + name + "/") if is_tree else value
            body = (b"40000" if is_tree else b"100644") + b" " + name.encode() + b"\0" + bytes.fromhex(sha)
            entries.append(((name + ("/" if is_tree else "")).encode(), body))
        raw = b"".join(body for _, body in sorted(entries))
        sha = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        trees[prefix.rstrip("/")] = dict(sha=sha, entries=len(entries))
        return sha
    return walk(root, ""), trees

def functions(text):
    lines = text.splitlines(keepends=True)
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            start = min([node.lineno] + [d.lineno for d in node.decorator_list])
            result[node.name] = "".join(lines[start - 1:node.end_lineno])
    return result

def constants(text):
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return result

def normalized_module(text):
    module = ast.parse(text)
    module.body = [node for node in module.body
                   if not (isinstance(node, ast.FunctionDef) and node.name == "validate_texts")
                   and not (isinstance(node, ast.Assign) and any(
                       isinstance(target, ast.Name) and target.id in {"PLAN_PIN", "BRANCH", "CURRENT_SOURCE_BINDINGS"}
                       for target in node.targets))]
    return ast.dump(module, include_attributes=False)

def load_binding(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def write(path, raw):
    if isinstance(raw, str):
        raw = raw.encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)

def materialize(root, proposal, old_sources):
    for name, row in proposal["files"].items():
        write(root / name, row["content"])
    write(root / "payload_manifest.json", proposal["manifest"]["content"])
    for module, source in old_sources.items():
        write(root / ("work/" + module.replace(".", "/") + ".lean"), source)

def check_entry(r, entry, name):
    r.check(pin(entry["content"]) == core(entry), "Exact text body: " + name)

def review(base_dir, old_source_path):
    r = Review()
    raws, data, inputs = {}, {}, {}
    for key, (name, length, digest) in INPUTS.items():
        raw = (base_dir / name).read_bytes()
        r.check(len(raw) == length and hashlib.sha256(raw).hexdigest() == digest,
                "Pinned immutable review input: " + key)
        raws[key], data[key], inputs[key] = raw, json.loads(raw), pin(raw)
    ctx_raw = (base_dir / "inputs/AUTHOR_CONTEXT.json").read_bytes()
    ctx = json.loads(ctx_raw)
    inputs["author_context"] = pin(ctx_raw)
    r.check(inputs["author_context"] == dict(bytes=156025,
            sha256="08de4cd787207b92415813a30f9168f02a016af45b3f75638a4fa5d175f2edbe",
            git_blob="061b845b13669814487283229f1d07162f5c309e"),
            "Exact saved original candidate, published-source and failure context input")
    old_raw = old_source_path.read_bytes()
    r.check(pin(old_raw) == dict(bytes=992039,
            sha256="b5392171d00740452d14d59bd3b7519bcf9d0bf2bdc4071e8fa3471c2ae088b2",
            git_blob="9b5ea92eebe07fc5c7841e27326b811cc582175a"),
            "Exact genuine source-only old57 map")
    old_sources = json.loads(old_raw)
    inputs["old57_sources"] = pin(old_raw)
    p, b, old_review, sp, sr = (data[k] for k in
                               ["proposal", "baseline", "original_review", "source_packet", "source_review"])
    r.check(p["schema"] == "P196_ACTUAL20_R1_CONTROLLER_PROPOSAL_V1"
            and p["status"] == "FROZEN_AUTHOR_DATA_CHECKED_INDEPENDENT_REVIEW_PENDING", "Current inactive proposal schema")
    r.check(p["required_primary_parent"] == OWNER and p["original_failed_candidate"] == FAILED,
            "Actual failure/source-owner primary and original candidate")
    r.check(p["branch"] == "research/serotine91-actual-paired-ancestry-r1-verify-20261224"
            and p["directory"] == "research/checkpoints/serotine91-actual-paired-ancestry-r1-verification-20261224"
            and p["workflow_path"] == ".github/workflows/serotine91-actual-paired-ancestry-r1.yml",
            "Dedicated current branch, payload, and workflow")
    r.check(p["scope"] == b["scope"] == SCOPE, "Exact fixed20/full22/60/old57/119/native0/closure77")
    r.check(p["activation_owner"] == "Root only" and p["required_independent_review"] is True
            and p["review_and_publication_metadata_outside_strict_payload"] is True,
            "Independent review and Root activation remain explicit")
    r.check(p["baseline_proposal"] == inputs["baseline"]
            and p["original_controller_review"] == inputs["original_review"]
            and p["source_packet"] == inputs["source_packet"]
            and p["independent_source_review"] == inputs["source_review"], "Whole genuine predecessor/source authority pins")
    r.check(inputs["original_review"]["git_blob"] == "3c6a54480c2fc6ab0e5f61ae25915beaeac240c2",
            "Existing accepted independent original controller authority")
    r.check(old_review["checks"] == old_review["checks_passed"] == len(old_review["results"]) == 1965
            and old_review["findings_count"] == 28 and not old_review["correction_required"],
            "Reuse existing1965+28 controller verdict without repeating its source mathematics")
    r.check(all(row.get("passed", row.get("pass")) is True for row in old_review["results"]),
            "All original independent controller result rows pass")
    r.check(sr["status"] == "PASS_SOURCE_DELTA_API_NATIVE_PENDING"
            and sr["counts"]["checks"] == len(sr["checks"]) == 497
            and sr["counts"]["findings"] == len(sr["findings"]) == 12
            and sr["correction_requested"] is False
            and all(row["pass"] is True for row in sr["checks"]), "Actual497+12 repaired-source authority")
    r.check(inputs["source_packet"]["git_blob"] == "2c2c3b953c319c79b2d3edcabb064dcafd6339e8"
            and inputs["source_review"]["git_blob"] == "6ebb1d1e499059439d5b3654ad9e9580da7edeba",
            "Source repair and independent review genuine identities")
    r.check(ctx["source_packet_pin"] == inputs["source_packet"] and ctx["source_review_pin"] == inputs["source_review"],
            "Author context binds same independently held source authorities")

    leaves_by_version, manifests = {}, {}
    for label, q in [("original", b), ("current", p)]:
        r.check(len(q["files"]) == 77 and len(q["immutable_references"]) == 119,
                label + " exact77 inline and119 selected old references")
        for name, entry in q["files"].items():
            check_entry(r, entry, label + "/" + name)
        for key in ["manifest", "expected_prepared_control", "workflow"]:
            check_entry(r, q[key], label + "/" + key)
        manifest = json.loads(q["manifest"]["content"])
        manifests[label] = manifest
        expected_files = {name: core(entry) for name, entry in q["files"].items()}
        r.check(not set(expected_files) & set(q["immutable_references"]), label + " inline/reference paths disjoint")
        for name, ref in q["immutable_references"].items():
            r.check(ref["type"] == "blob" and ref["mode"] == "100644"
                    and ref["repository"] == "taco-jpg/p196-algorithm" and ref["commit"] == BASE,
                    label + " existing copy-only Git source", path=name)
            expected_files[name] = ref["pin"]
        r.check(manifest["files"] == expected_files and len(expected_files) == 196,
                label + " complete exact manifest membership and pins")
        r.check(manifest["scope"] == SCOPE and manifest["canonical_commit"] == BASE,
                label + " manifest preserves original accepted input authority")
        leaves = dict(expected_files, **{"payload_manifest.json": core(q["manifest"])})
        leaves_by_version[label] = leaves
        tree, trees = tree_identity(leaves)
        r.check(tree == q["payload_tree"], label + " entire Git tree reconstructed", tree=tree)
        expected_trees = {row["path"]: dict(sha=row["sha"], entries=row["entries"]) for row in q["payload_trees"]}
        r.check(trees == expected_trees, label + " every nested Git tree reconstructed", count=len(trees))
    r.check(p["payload_tree"] == "3bd13f1ad3416bb851ae4bb6c2acef8d021c4ec0", "Frozen current197 subtree")
    r.check(p["immutable_references"] == b["immutable_references"], "All119 genuine selected old references unchanged")
    r.check(set(leaves_by_version["current"]) == set(leaves_by_version["original"]), "No added/deleted payload member")
    changed = [name for name in leaves_by_version["current"]
               if leaves_by_version["current"][name] != leaves_by_version["original"][name]]
    r.check(changed == p["changed_payload_paths"] and len(changed) == 20, "Exactly20 changed existing payload paths")
    r.check(set(p["original197_retention"]) == set(leaves_by_version["original"]), "All197 original identities retained")
    for name, original_pin in leaves_by_version["original"].items():
        record = p["original197_retention"][name]
        expected_kind = "current-byte-exact" if name not in changed else "original-failed-candidate-and-complete-baseline-proposal"
        r.check(record["pin"] == original_pin and record["retention"] == expected_kind
                and record["actual_original_candidate"] == FAILED
                and record["actual_original_payload_path"] == b["directory"] + "/" + name,
                "Exact predecessor retention", path=name)
    actual_tree = ctx["baseline_actual_tree"]
    actual_leaves = {v["path"]: v for v in actual_tree["tree"] if v["type"] == "blob"}
    r.check(not actual_tree["truncated"] and set(actual_leaves) == set(leaves_by_version["original"]),
            "Original actual candidate complete197-file tree evidence")
    for name, expected in leaves_by_version["original"].items():
        row = actual_leaves[name]
        r.check(row["sha"] == expected["git_blob"] and row["size"] == expected["bytes"] and row["mode"] == "100644",
                "Actual original tree leaf binding", path=name)
    r.check(ctx["baseline_actual_candidate"]["sha"] == FAILED and ctx["repair_owner"]["sha"] == OWNER,
            "Actual saved commit objects match required history")

    for name, row in sp["files"].items():
        check_entry(r, row, "source-repair/" + name)
    repair = json.loads(sp["files"]["REPAIR.json"]["content"])
    original_plan = json.loads(b["files"]["provenance/NEW20_FULL22_PLAN.json"]["content"])
    plan = json.loads(p["files"]["provenance/NEW20_FULL22_PLAN.json"]["content"])
    original_origin = json.loads(b["files"]["provenance/BUNDLE_ORIGIN.json"]["content"])
    origin = json.loads(p["files"]["provenance/BUNDLE_ORIGIN.json"]["content"])
    revision = plan["source_revision"]
    source_map = revision["source_bindings"]
    r.check(revision["owner"] == OWNER and revision["directory"] == REPAIR_DIR
            and revision["original_candidate"] == FAILED and revision["original_payload_tree"] == b["payload_tree"],
            "Current source revision authenticates published owner and exact old payload")
    for key, expected in [("source_packet", inputs["source_packet"]), ("independent_source_review", inputs["source_review"]),
                          ("original_plan", core(b["files"]["provenance/NEW20_FULL22_PLAN.json"])),
                          ("original_bundle_origin", core(b["files"]["provenance/BUNDLE_ORIGIN.json"]))]:
        check_entry(r, revision[key], "embedded revision/" + key)
        r.check(core(revision[key]) == expected, "Embedded whole authority matches independent input: " + key)
    r.check(revision["source_packet"]["content"].encode() == raws["source_packet"]
            and revision["independent_source_review"]["content"].encode() == raws["source_review"],
            "Embedded current packet and review whole bytes")
    r.check(revision["original_controller_independent_review"] == inputs["original_review"],
            "Original controller review retained as separate authority")
    r.check(set(source_map) == set(plan["new_order"]) and len(source_map) == 20,
            "Exactly20 current source bindings")
    owner_entries = {x["path"]: x for x in ctx["repair_owner_directory"]}
    r.check(len(owner_entries) == 15, "Actual published15 repaired-source entries")
    source_table = []
    edit_count = 0
    for index, (row, old_row, delta, review_row) in enumerate(zip(
            plan["modules"], original_plan["modules"], repair["modules"], sr["modules"])):
        module = row["module"]
        stem = module.rsplit(".", 1)[1]
        prefix = "targets/" + stem + "/"
        binding = source_map[module]
        original_body = sp["files"]["original/" + stem + ".lean.txt"]
        current_body = sp["files"][("repaired/" if delta["source_changed"] else "original/") + stem + ".lean.txt"]
        r.check(row["index"] == old_row["index"] == delta["index"] == review_row["index"] == index
                and module == old_row["module"] == delta["module"] == review_row["module"] == plan["new_order"][index],
                "Exact target order and current source-review row", module=module)
        r.check(original_body["content"] == b["files"][prefix + "source.lean.txt"]["content"]
                and core(original_body) == core(old_row["source"]) == review_row["original_source"],
                "Exact original body retained with source authority", module=module)
        r.check(current_body["content"] == p["files"][prefix + "source.lean.txt"]["content"]
                and core(current_body) == core(row["source"]) == review_row["current_source"],
                "Exact current repaired or unchanged source", module=module)
        r.check(binding["original"] == dict(old_row["source"], ref=BASE) and binding["current"] == row["source"]
                and binding["original_source_authority"] == old_row["original_source_authority"]
                and binding["repaired"] == delta["source_changed"] == review_row["source_changed"],
                "Complete original/current source map", module=module)
        r.check(row["selected_source_authority"] == {k: binding["current"][k] for k in ["ref", "path"]}
                and row["original_source_authority"] == old_row["original_source_authority"],
                "Current copy origin distinct from retained historical authority", module=module)
        if delta["source_changed"]:
            expected_path = REPAIR_DIR + "/repaired/" + stem + ".lean.txt"
            saved = owner_entries[expected_path]
            r.check(row["source"]["ref"] == OWNER and row["source"]["path"] == expected_path
                    and saved["sha"] == row["source"]["git_blob"] and saved["size"] == row["source"]["bytes"],
                    "Actual current published source body/path/owner binding", module=module)
        else:
            r.check(row["source"] == dict(old_row["source"], ref=BASE) and row["source"]["ref"] == BASE,
                    "Unchanged source retains canonical18e supplier", module=module)
        reconstructed = original_body["content"]
        for edit in review_row["edits"]:
            r.check(reconstructed.count(edit["old"]) == 1, "Unique already-reviewed repair span", module=module, kind=edit["kind"])
            reconstructed = reconstructed.replace(edit["old"], edit["new"])
            edit_count += 1
        r.check(reconstructed == current_body["content"], "Exact complete already-reviewed source repair reconstruction", module=module)
        inverse = current_body["content"]
        for edit in reversed(review_row["edits"]):
            r.check(inverse.count(edit["new"]) == 1, "Unique already-reviewed inverse span", module=module, kind=edit["kind"])
            inverse = inverse.replace(edit["new"], edit["old"])
        r.check(inverse == original_body["content"], "Exact complete source repair inverse", module=module)
        for field, filename in [("audit", "ImportedAudit.lean.txt"), ("endpoints_file", "ENDPOINTS.json")]:
            r.check(p["files"][prefix + filename] == b["files"][prefix + filename]
                    and row[field] == old_row[field], "Whole original audit or endpoint metadata unchanged",
                    module=module, file=filename)
        meta = json.loads(p["files"][prefix + "ENDPOINTS.json"]["content"])
        r.check(row["endpoints"] == old_row["endpoints"] == review_row["public_endpoints"] == meta["endpoints"]
                and len(meta["type_examples"]) == row["full_endpoint_count"] == old_row["full_endpoint_count"],
                "Complete endpoint/type-example inventory unchanged", module=module)
        if "source" in meta:
            r.check(core(meta["source"]) == core(old_row["source"]), "Preserved raw metadata is explicitly historical", module=module)
        expected_row = copy.deepcopy(old_row)
        expected_row["source"] = row["source"]
        expected_row["selected_source_authority"] = row["selected_source_authority"]
        expected_row["native_status"] = "R1_NATIVE_PENDING"
        r.check(row == expected_row, "No unrecorded target-row field mutation", module=module)
        source_table.append(dict(index=index, module=module, repaired=binding["repaired"],
                                 original_source=core(old_row["source"]), current_source=core(row["source"]),
                                 source_origin=row["selected_source_authority"], audit=core(row["audit"]),
                                 endpoint_metadata=core(row["endpoints_file"]), endpoints=meta["endpoints"],
                                 full_endpoint_count=row["full_endpoint_count"]))
    r.check(sum(x["repaired"] for x in source_table) == 15 and edit_count == 16,
            "Exactly15 repaired sources with16 already-approved spans; five unchanged")
    expected_plan = copy.deepcopy(original_plan)
    expected_plan["modules"] = plan["modules"]
    expected_plan["source_revision"] = plan["source_revision"]
    expected_plan["status"] = "ROOT_REPAIRED_CURRENT_SOURCES_NATIVE_PENDING"
    r.check(plan == expected_plan, "Original plan changes only current source rows and explicit revision history")
    r.check(origin["source_revision"]["source_bindings"] == source_map
            and origin["new_plan"] == core(p["files"]["provenance/NEW20_FULL22_PLAN.json"]),
            "Bundle origin and current plan agree")
    for path, original_pin in original_origin["files"].items():
        payload_path = path if path in p["files"] else "provenance/" + path
        expected = core(p["files"][payload_path]) if payload_path in p["files"] else original_pin
        r.check(origin["files"][path] == expected, "Bundle inventory exact current or retained body", path=path)
    expected_origin = copy.deepcopy(original_origin)
    expected_origin.update(status="CURRENT_SOURCE_REVISION_R1_WITH_ORIGINAL_INVENTORY_RETAINED",
                           new_plan=core(p["files"]["provenance/NEW20_FULL22_PLAN.json"]),
                           files=origin["files"], source_revision=origin["source_revision"])
    r.check(origin == expected_origin, "No other bundle-origin context mutation")

    custody = revision["original_failure_custody"]
    r.check(custody["commit"] == OWNER and custody["native_prefix_accepted"] == 0,
            "Actual failed-original custody retained with no accepted prefix")
    r.check(len(custody["files"]) == 14 and custody["selected_original_tree"] == ctx["selected_original_tree"],
            "Complete selected custody context retained")
    for name, row in custody["files"].items():
        check_entry(r, row, "original-failure/" + name)
    r.check(custody["files"]["ROOT_FAILURE_REPORT.json"]["content"] == ctx["failure_report"],
            "Original Root failure assessment whole bytes")
    for name, raw in ctx["failure_custody"].items():
        r.check(custody["files"][name]["content"] == raw, "Original custody record unchanged", path=name)
    for name, raw in ctx["selected_originals"].items():
        r.check(custody["files"]["selected-originals/" + name]["content"] == raw,
                "Actual saved original text unchanged", path=name)
    failure = json.loads(ctx["failure_report"])
    r.check(failure["source_commit"] == FAILED and repair["original_candidate"] == FAILED
            and str(repair["original_run"]) == "51985020796", "Source repair linked to genuine original failure")
    r.check(custody["archive_status"] == "Root ZIP1 spent and saved in Library; full600-member semantic extraction not claimed here; no new acquisition"
            and "Full 600-member semantic extraction remains pending" in failure["archive_status"]
            and failure["proof_credit"] is False,
            "Incomplete semantic extraction remains qualified")

    recipes = p["code_delta"]
    r.check(len(recipes) == 11 and sum(x["path"] == "frozen_input_binding.py" for x in recipes) == 6
            and sum(x["path"] == "workflow.template.yml" for x in recipes) == 5, "Exact six adapter and five workflow recipes")
    intermediate = {name: row["content"] for name, row in b["files"].items()}
    for index, edit in enumerate(recipes):
        before = intermediate[edit["path"]]
        r.check(pin(before) == edit["before"] and before.count(edit["old"]) == edit["count"],
                "Forward code recipe input and multiplicity", index=index, path=edit["path"])
        after = before.replace(edit["old"], edit["new"])
        r.check(pin(after) == edit["after"] and after.count(edit["new"]) == edit["count"]
                and after.replace(edit["new"], edit["old"]) == before,
                "Code recipe exact byte inverse", index=index, path=edit["path"])
        intermediate[edit["path"]] = after
    for path in {x["path"] for x in recipes}:
        r.check(intermediate[path] == p["files"][path]["content"], "Complete code/template forward reconstruction", path=path)
    for edit in reversed(recipes):
        intermediate[edit["path"]] = intermediate[edit["path"]].replace(edit["new"], edit["old"])
    r.check(all(intermediate[path] == b["files"][path]["content"] for path in {x["path"] for x in recipes}),
            "Complete code/template reverse reconstruction")
    python_inventory, preserved = [], []
    for name in sorted(p["files"]):
        if not name.endswith(".py"):
            continue
        source = p["files"][name]["content"]
        compile(source, name, "exec")
        old_functions, new_functions = functions(b["files"][name]["content"]), functions(source)
        r.check(set(old_functions) == set(new_functions), "Actual Python AST function inventory unchanged", path=name)
        python_inventory.append(dict(path=name, functions=len(new_functions), source=core(p["files"][name])))
        for function, body in old_functions.items():
            if name == "frozen_input_binding.py" and function == "validate_texts":
                r.check(body != new_functions[function], "Single authorized executable function changed")
                continue
            r.check(body == new_functions[function], "Exact inherited executable function", path=name, function=function)
            preserved.append(dict(path=name, function=function, pin=pin(body)))
        if name != "frozen_input_binding.py":
            r.check(source == b["files"][name]["content"], "Whole other Python file unchanged", path=name)
    r.check(len(python_inventory) == 9, "Nine actual Python scripts parse and byte-compile without execution")
    old_adapter, adapter = b["files"]["frozen_input_binding.py"]["content"], p["files"]["frozen_input_binding.py"]["content"]
    r.check(normalized_module(old_adapter) == normalized_module(adapter),
            "Outside validate_texts only three authorized top-level data literals differ")
    const = constants(adapter)
    r.check(const["CURRENT_SOURCE_BINDINGS"] == source_map
            and const["PLAN_PIN"] == core(p["files"]["provenance/NEW20_FULL22_PLAN.json"])
            and const["BRANCH"] == p["branch"], "Executable source map/plan/branch match complete current bytes")
    r.check(all(p["files"][x] == b["files"][x] for x in
                ["actual_paired_gate.py", "prepare_actual_paired.py", "successor_gate.py",
                 "lean_source.py", "consumer_runtime_hydrate.py", "archive_inventory.py", "save_job_outcomes.py"]),
            "Native driver, preparer, helpers, runtime, and failure preservation unchanged")
    rendered = p["files"]["workflow.template.yml"]["content"].replace(
        "__PAYLOAD_MANIFEST_SHA256__", p["manifest"]["sha256"]).replace(
        "__PREPARED_CONTROL_SHA256__", p["expected_prepared_control"]["sha256"])
    r.check(rendered == p["workflow"]["content"] and "__PAYLOAD_" not in rendered and "__PREPARED_" not in rendered,
            "Whole installed workflow renders exact manifest and actual Python model hashes")
    r.check("contents: read" in rendered and "actions: read" in rendered and "shell: bash" in rendered
            and "cancel-in-progress: false" in rendered and rendered.count("if: always()") == 3,
            "Reviewed workflow preserves read-only permissions and every failure-preservation stage")

    with tempfile.TemporaryDirectory(prefix="data-review-", dir=str(base_dir.parent)) as temp:
        temp = Path(temp)
        current_root, original_root = temp / "current", temp / "original"
        materialize(current_root, p, old_sources)
        materialize(original_root, b, old_sources)
        module = load_binding(current_root / "frozen_input_binding.py", "independent_actual20_r1_binding")
        old_module = load_binding(original_root / "frozen_input_binding.py", "independent_actual20_original_binding")
        context = module.read_context(current_root)
        old_context = old_module.read_context(original_root)
        rows, selected, validation = module.validate_texts(current_root, context)
        old_rows, old_selected, old_validation = old_module.validate_texts(original_root, old_context)
        r.check(len(rows) == len(old_rows) == 20 and len(selected) == len(old_selected) == 119
                and selected == old_selected, "Actual Python data/source validation accepts exact current and original text inputs")
        r.check(validation["native_processes"] == old_validation["native_processes"] == 0
                and validation["old_source_bodies_checked"] == 57
                and validation["source_policy_checked_new_modules"] == validation["full_audits_exact"] == 20,
                "Source-policy execution remains data-only with no old binary credit")
        r.check(set(old_sources) == set(context["ACCEPTED_OLD57_INPUTS.json"]["old_order"]),
                "Exact selected57 cached old source inventory")
        for name, body in old_sources.items():
            r.check(pin(body) == core(context["ACCEPTED_OLD57_INPUTS.json"]["modules"][name]["source"]),
                    "Actual cached old source identity", module=name)
        control, generated = module.prepare_model(current_root, manifests["current"],
                                                  p["manifest"]["content"].encode(), context, rows, selected, validation)
        old_control, old_generated = old_module.prepare_model(original_root, manifests["original"],
                    b["manifest"]["content"].encode(), old_context, old_rows, old_selected, old_validation)
        r.check(dumps(control) == p["expected_prepared_control"]["content"].encode(),
                "Whole current1600791-byte prepared control reproduced by real Python data path", pin=pin(dumps(control)))
        r.check(dumps(old_control) == b["expected_prepared_control"]["content"].encode(),
                "Whole original1600181-byte prepared control reproduced by same real Python data path")
        r.check(len(control["files"]) == len(old_control["files"]) == 219
                and control["dependencies"] == old_control["dependencies"], "Exact219 prepared members and unchanged old57 dependency records")
        r.check(list(control["files"]) == sorted(control["files"], key=lambda name: PurePosixPath(name).parts),
                "Current prepared ordering uses actual Python path components")
        r.check(control["limits"] == dict(memory_bytes=8*1024**3, cpu_seconds=1200, wall_seconds=1200, jobs=1)
                and control["runtime"] == old_control["runtime"]
                and control["toolchain"] == old_control["toolchain"]
                and control["checker_commit"] == old_control["checker_commit"],
                "Exact accepted runtime, toolchain, memory/time/thread limits")
        r.check(control["dependency_compilations"] == control["dependency_replays"] == control["dependency_audits"] == 0
                and control["original_intake"] == old_control["original_intake"]
                and p["original_intake"] == b["original_intake"]
                and control["original_intake"] == dict(preferred="ONE_ZIP_ARTIFACT",
                    provider_acquisitions_by_controller=0, console_binary_export=False, root_exclusive_acquisition=True),
                "Zero old native stages and unchanged Root-exclusive one-ZIP policy")
        for row, old_row in zip(control["modules"], old_control["modules"]):
            expected = copy.deepcopy(old_row)
            current = source_map[row["module"]]["current"]
            for key, value in [("source_sha256", current["sha256"]), ("source_bytes", current["bytes"]),
                               ("source_git_blob", current["git_blob"]), ("source_origin", {k:current[k] for k in ["ref","path"]}),
                               ("canonical_source", current)]:
                expected[key] = value
            r.check(row == expected, "Prepared target changes only authenticated current source fields", module=row["module"])
        r.check(not any(current_root.rglob("*.olean")) and not any(current_root.rglob("*.trace")),
                "Actual binary/trace bodies deliberately absent from independent text fixtures")
        r.reject("full production copy rejects missing original binary", lambda: module.actual_copy_receipt(current_root, context, selected),
                 "Required ordinary file absent", temp)
        object_name = next(name for name in selected if name.endswith(".olean"))
        fake_path = current_root / object_name
        write(fake_path, b"NOT_AN_ORIGINAL_OBJECT\n")
        r.reject("production byte hashing rejects a false object descriptor", lambda:
                 module.actual_copy_receipt(current_root, context, {object_name:selected[object_name]}),
                 "Actual old copied bytes differ", temp)
        fake_path.unlink()
        r.reject("strict full payload does not accept text-only fixture", lambda:
                 module.validate_payload(current_root, p["manifest"]["sha256"]),
                 "Strict payload membership differs", temp)

        def reject_context(label, mutate, expected):
            changed_context = copy.deepcopy(context)
            mutate(changed_context)
            r.reject(label, lambda: module.validate_texts(current_root, changed_context), expected, temp)
        plan_key, origin_key = "NEW20_FULL22_PLAN.json", "BUNDLE_ORIGIN.json"
        first_module, first_row = plan["new_order"][0], plan["modules"][0]
        reject_context("altered current source owner", lambda c: c[plan_key]["modules"][0]["source"].update(ref=BASE),
                       "Actual current source owner, path, or original authority differs")
        reject_context("altered current source path", lambda c: c[plan_key]["modules"][0]["source"].update(path="unreviewed/source.lean"),
                       "Actual current source owner, path, or original authority differs")
        reject_context("forged plan source map", lambda c: c[plan_key]["source_revision"]["source_bindings"][first_module]["current"].update(bytes=1),
                       "Authenticated source-revision map differs")
        reject_context("forged origin source map", lambda c: c[origin_key]["source_revision"]["source_bindings"][first_module]["current"].update(bytes=1),
                       "Bundle source-revision map differs")
        reject_context("wrong selected source authority", lambda c: c[plan_key]["modules"][0]["selected_source_authority"].update(ref=BASE),
                       "Actual current source owner, path, or original authority differs")
        reject_context("changed historical source authority", lambda c: c[plan_key]["modules"][0].update(original_source_authority={}),
                       "Actual current source owner, path, or original authority differs")
        reject_context("wrong current body inventory", lambda c: c[origin_key]["files"]["targets/"+first_module.rsplit(".",1)[1]+"/source.lean.txt"].update(bytes=1),
                       "Current source body inventory differs")
        reject_context("old native scope enabled", lambda c: c[plan_key].update(old_native_stages=1),
                       "Exact frozen scope differs")
        reject_context("full endpoint scope reduced", lambda c: c[plan_key].update(full_endpoints=21),
                       "Exact frozen scope differs")
        prefix = "targets/" + first_module.rsplit(".",1)[1] + "/"
        source_path = current_root / (prefix + "source.lean.txt")
        current_bytes = source_path.read_bytes()
        write(source_path, b["files"][prefix+"source.lean.txt"]["content"])
        r.reject("rollback to original failed source", lambda: module.validate_texts(current_root, context),
                 "Exact text identity differs", temp)
        write(source_path, current_bytes)
        endpoint_path = current_root / (prefix + "ENDPOINTS.json")
        endpoint_bytes = endpoint_path.read_bytes()
        meta = json.loads(endpoint_bytes)
        changed_meta = copy.deepcopy(meta)
        changed_meta["source"] = core(first_row["source"])
        changed_bytes = dumps(changed_meta)
        write(endpoint_path, changed_bytes)
        changed_context = copy.deepcopy(context)
        changed_pin = pin(changed_bytes)
        changed_context[plan_key]["modules"][0]["endpoints_file"].update(changed_pin)
        changed_context[origin_key]["files"][prefix+"ENDPOINTS.json"] = changed_pin
        r.reject("historical endpoint source pin relabeled as current", lambda:
                 module.validate_texts(current_root, changed_context),
                 "Preserved endpoint metadata must bind the original source pin", temp)
        write(endpoint_path, endpoint_bytes)
        audit_path = current_root / (prefix + "ImportedAudit.lean.txt")
        audit_bytes = audit_path.read_bytes()
        changed_bytes = audit_bytes + b"\n"
        write(audit_path, changed_bytes)
        changed_context = copy.deepcopy(context)
        changed_pin = pin(changed_bytes)
        changed_context[plan_key]["modules"][0]["audit"].update(changed_pin)
        changed_context[origin_key]["files"][prefix+"ImportedAudit.lean.txt"] = changed_pin
        r.reject("modified full audit with self-consistent new hash", lambda:
                 module.validate_texts(current_root, changed_context),
                 "Unchanged original full audit render differs", temp)
        write(audit_path, audit_bytes)
        new_object = current_root / ("work/" + first_module.replace(".", "/") + ".olean")
        write(new_object, b"NOT_A_FRESH_RESULT\n")
        r.reject("preexisting new-target object", lambda: module.validate_texts(current_root, context),
                 "New target object already exists", temp)
        new_object.unlink()
        source_path.unlink()
        source_path.symlink_to(original_root / (prefix + "source.lean.txt"))
        r.reject("symlinked target source", lambda: module.validate_texts(current_root, context),
                 "Symlink rejected", temp)
        source_path.unlink()
        write(source_path, current_bytes)
        for unsafe in ["../x", "/x", "work/../x", "work\\x"]:
            r.reject("unsafe copied path " + unsafe, lambda unsafe=unsafe: module.relative(unsafe),
                     "Unsafe relative path", temp)
        recovered_rows, recovered_selected, recovered_validation = module.validate_texts(current_root, context)
        recovered, recovered_generated = module.prepare_model(current_root, manifests["current"],
                      p["manifest"]["content"].encode(), context, recovered_rows, recovered_selected, recovered_validation)
        r.check(dumps(recovered) == dumps(control) and recovered_generated == generated,
                "All negative fixtures restored; full current model reproduces unchanged")
        data_execution = dict(
            actual_python_version=sys.version.split()[0], actual_python_ast_and_byte_compile=True,
            production_binding_read_context_and_validate_texts_executed=True,
            pure_prepare_model_executed_for_current_and_original=True,
            production_preparer_main_executed=False, native_driver_main_executed=False,
            old_binary_or_trace_bodies_read=0, positive_old_binary_copy_fixture=False,
            full_validate_payload_positive_fixture=False,
            negative_copy_checks="Missing body and deliberately false one-object byte fixture rejected by unchanged production hashing.",
            source_policy_checked=20, full_audits_rendered=20, cached_old_source_bodies_checked=57,
            native_processes=0, old_native_processes=0, provider_original_acquisitions=0,
            network_calls=0, candidate_ref_actions=0)
        generated_pins = {name:pin(body) for name,body in generated.items()}

    findings = [
        "Scope remains exactly twenty new modules, twenty-two full endpoints, sixty new stages, and fifty-seven copied old modules with zero old native stages.",
        "The original 1965-check controller review is a separate genuine authority; this review checks its exact bytes and the current narrow delta, without re-proving the old source mathematics.",
        "The genuine 497-check source review authorizes sixteen proof-only spans in fifteen current sources; five sources remain byte-identical.",
        "All twenty complete audit bodies and raw endpoint metadata remain byte-identical. Their historical source pins are intentionally preserved and checked against the original-source map.",
        "The only changed executable function is frozen_input_binding.validate_texts. All other Python function bodies and eight other whole scripts are byte-identical.",
        "The three changed top-level data items are the dedicated branch, current plan pin, and exact twenty-source mapping.",
        "Each repaired source has the actual published 0d5 owner/path/blob/length; unchanged sources retain the original 18e canonical slots.",
        "Six adapter and five workflow substitutions have exact whole-file forward and reverse reconstruction.",
        "All 197 predecessor leaf identities remain accessible in the exact failed candidate and complete original proposal; 177 are unchanged in the current payload and twenty existing paths change.",
        "All 119 immutable old references and the complete original57 supplier/context inventory are unchanged; no accepted original is rerun.",
        "The current Git tree and every nested directory are independently reconstructed from all197 leaf pins.",
        "The selected original failure texts and archive qualification remain exact. Only saved selected semantic records are claimed; no complete original ZIP extraction is inferred.",
        "Real Python executes the current and original source-policy/data paths, including all twenty full audit renderers and all57 cached source hashes.",
        "Real Python reproduces both complete prepared-control byte strings, including componentwise Path ordering.",
        "Current per-module prepared rows change only authenticated source pins/origins; complete endpoint examples and old dependencies remain exact.",
        "Expected copy receipt bytes are descriptor models until the hosted production adapter hashes real old bodies. No positive old binary/trace fixture is claimed.",
        "The actual production copy routine rejects missing original objects and false one-object bytes; it has no descriptor fallback.",
        "Negative source owner/path/map/authority, raw metadata history, source rollback, audit-render, preexisting-object, symlink, and path guards were executed in isolated text fixtures.",
        "All nine Python files parse and byte-compile; no Lean, object replay, proof audit process, or gate/preparer main is executed by this reviewer.",
        "The accepted runtime,8GiB/1200s/thread1 limits, warning/source policies, native command engine, and original failure preservation are unchanged.",
        "Workflow remains read-only and preserves partial outcomes and complete artifacts; Root alone owns the one original ZIP intake, activation, and final acceptance.",
        "No source correction, controller correction, acceptance count change, original acquisition, candidate, or ref operation is requested or claimed.",
        "Four reviewer-only assertions were corrected before this final run: explicit original ref, native-pending/schema labels, provenance document paths, and the literal archive qualification. Failed reviewer programs are preserved separately; no source or payload changed."
    ]
    return dict(
        schema="p196-independent-actual20-r1-controller-delta-review-v1",
        status="PASS_INACTIVE_CONTROLLER_DATA_REVIEW_NATIVE_PENDING",
        reviewer="verification_route", author="support_witness_lean",
        correction_required=False, native_acceptance=False,
        inputs=inputs, proposal=inputs["proposal"], scope=SCOPE,
        required_primary_parent=OWNER, original_failed_candidate=FAILED,
        branch=p["branch"], directory=p["directory"], workflow_path=p["workflow_path"],
        prior_controller_authority=dict(pin=inputs["original_review"], checks=1965, findings=28, reused=True),
        current_source_authority=dict(packet=inputs["source_packet"], review=inputs["source_review"], checks=497, findings=12),
        payload=dict(leaves=197, inline=77, old_references=119, tree=p["payload_tree"],
                     trees=p["payload_trees"], leaves_pins=leaves_by_version["current"],
                     changed_paths=changed, original_retention=p["original197_retention"]),
        source_table=source_table, full_endpoint_count=sum(row["full_endpoint_count"] for row in source_table),
        original_failure=dict(commit=OWNER, prefix=custody["prefix"], files={k:core(v) for k,v in custody["files"].items()},
                              selected_originals=7, native_prefix_accepted=0, archive_status=custody["archive_status"]),
        python=dict(files=python_inventory, preserved_functions=preserved,
                    only_changed_function="frozen_input_binding.validate_texts", reversible_recipes=recipes),
        prepared_control=core(p["expected_prepared_control"]), original_prepared_control=core(b["expected_prepared_control"]),
        prepared_generated_models=generated_pins, manifest=core(p["manifest"]), workflow=core(p["workflow"]),
        execution=data_execution, check_count=len(r.checks), checks=r.checks,
        rejection_count=len(r.rejections), rejection_results=r.rejections,
        reviewer_harness_history=dict(bytes=201337,
            sha256="8a87522712efe17f488056a38dea9d8007886445b3ebbd3398d51823f1e96bd8",
            git_blob="b8b41b99527ba5756fa519b7da73e21beb41403d",
            corrected_reviewer_assertions=4, payload_changed=False),
        findings_count=len(findings), findings=findings)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", type=Path, required=True)
    ap.add_argument("--old-sources", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    report = review(args.base, args.old_sources)
    report["executed_program"] = pin(Path(__file__).read_bytes())
    raw = dumps(report)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(raw)
    if args.output.read_bytes() != raw:
        raise AssertionError("Review output readback differs")
    print(json.dumps(dict(status=report["status"], checks=report["check_count"],
                         rejections=report["rejection_count"], findings=report["findings_count"],
                         report=pin(raw), program=report["executed_program"]), sort_keys=True))

if __name__ == "__main__":
    main()
