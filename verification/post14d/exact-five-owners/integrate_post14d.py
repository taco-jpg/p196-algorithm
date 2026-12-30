#!/usr/bin/env python3
"""Export the exact reviewed post-14d ledger integration without repository writes."""
from pathlib import Path, PurePosixPath
import argparse
import copy
import hashlib
import json
import os
import resource
import signal
import stat
import sys
import types

SPEC_PIN = {"bytes":9245,"sha256":"23a1a059a04f1194b470ac78becd3ed3242fdd03f9eff5422d641554304008de","git_blob":"aaeae6a24c8d48a358fdf425ced23ec28569f884"}
EXPORTER_PIN = {"bytes":41370,"sha256":"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc","git_blob":"0418c21fcee6b6d5909ae4c807c8e2c9819ea919"}
LOADER_PIN = {"bytes":18001,"sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece","git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"}
BASE = "14dba374dc86ef1d1fcabbd638fba6eabbd557b7"
BASE_TREE = "be2841bee70cffe9a52ee156462cf5f93d19851d"
TARGET = "09c8a77d746ae3e26f4dce9f037e76930324c4af"
TARGET_TREE = "64de60d1218e6994aba295a499e03fdf796904b0"
BASELINE = "517b895d18591aaa1fb7730d1e016de89cc23153"
MANIFEST = "docs/history/physical_migration.json"
KEY = "accepted_post14d_integration"
FILE_CAP = 192 * 1024 * 1024
TOTAL_CAP = 768 * 1024 * 1024
ALLOWED = {"fixed14d.manifest.json", "integrated.manifest.json", "integration.patches.json",
           "source-pairs.jsonl", "operation-accounting.json", "candidate-plan.json",
           "integration-report.json", "terminal.json", "failure.json"}
EXPORT_FILES = {"manifest.before.json", "manifest.after.json", "manifest.patches.json",
                "selected-bodies.jsonl", "selection.json", "repair-report.json"}
STATE = {"stage": "start", "outputs": {}, "actual_export_authenticated": False,
         "repository_mutated": False, "git_mutated": False, "native_commands": 0}

class Refusal(ValueError):
    pass

def need(ok, label):
    if not ok:
        raise Refusal(label)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def complete_pin(value):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}, "COMPLETE_PIN_SHAPE")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= FILE_CAP, "COMPLETE_PIN_SIZE")
    for key, count in (("sha256", 64), ("git_blob", 40)):
        need(isinstance(value[key], str) and len(value[key]) == count
             and all(x in "0123456789abcdef" for x in value[key]), "COMPLETE_PIN_DIGEST")
    return value

def authenticate(data, expected, label):
    need(identity(data) == complete_pin(expected), "IDENTITY:" + label)
    return expected

def unique(items):
    out = {}
    for key, value in items:
        need(key not in out, "DUPLICATE_JSON_KEY")
        out[key] = value
    return out

def parsed(data):
    def nonfinite(value):
        raise Refusal("NONFINITE_JSON")
    return json.loads(data.decode("utf-8", errors="strict"), object_pairs_hook=unique, parse_constant=nonfinite)

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode("utf-8")

def safe_name(name):
    need(isinstance(name, str) and name and "\0" not in name and "\\" not in name, "PATH_TYPE")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name, "PATH_ESCAPE")
    return name

def read_regular(path, cap=FILE_CAP):
    path = Path(path)
    need(not path.is_symlink(), "INPUT_SYMLINK")
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= cap, "INPUT_TYPE_OR_BOUND")
        parts, size = [], 0
        while True:
            block = os.read(fd, min(1024 * 1024, cap + 1 - size))
            if not block:
                break
            parts.append(block)
            size += len(block)
            need(size <= cap, "INPUT_READ_BOUND")
        after = os.fstat(fd)
        need(size == before.st_size and
             (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
             (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), "INPUT_CHANGED")
        return b"".join(parts)
    finally:
        os.close(fd)

def literal_module(path, expected, name):
    raw = read_regular(path)
    authenticate(raw, expected, name)
    module = types.ModuleType(name)
    module.__file__ = str(path)
    sys.modules[name] = module
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module

def install_limits():
    for which, value in ((resource.RLIMIT_AS, 4 * 1024**3), (resource.RLIMIT_CPU, 600),
                         (resource.RLIMIT_FSIZE, FILE_CAP), (resource.RLIMIT_NOFILE, 64)):
        soft, hard = resource.getrlimit(which)
        limit = value if hard == resource.RLIM_INFINITY else min(value, hard)
        if soft != resource.RLIM_INFINITY:
            limit = min(limit, soft)
        resource.setrlimit(which, (limit, limit))
    def expired(signum, frame):
        raise Refusal("AGGREGATE_900_SECONDS")
    signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, 900)

def emit(out, name, data):
    need(name in ALLOWED and name not in STATE["outputs"] and len(STATE["outputs"]) < 9, "OUTPUT_DOMAIN")
    need(len(data) <= FILE_CAP and sum(p["bytes"] for p in STATE["outputs"].values()) + len(data) <= TOTAL_CAP,
         "OUTPUT_BOUND")
    path = out / name
    with path.open("xb") as f:
        need(f.write(data) == len(data), "OUTPUT_SHORT_WRITE")
        f.flush()
        os.fsync(f.fileno())
    got = identity(read_regular(path))
    need(got == identity(data), "OUTPUT_READBACK")
    STATE["outputs"][name] = got
    return got

def tuple_of(pin, mode):
    return None if pin is None else {"mode": mode, "git_blob": pin["git_blob"]}

def exact_delta(base, target, operations):
    expected = {}
    for row in operations:
        path, mode = safe_name(row["path"]), row["mode"]
        need(path not in expected and mode in {"100644", "100755"}, "OPERATION_DOMAIN")
        need(row["action"] in {"A", "M"} and
             ((row["action"] == "A") == (row["before"] is None)), "OPERATION_KIND")
        before, after = tuple_of(row["before"], mode), tuple_of(row["after"], mode)
        need(after is not None and before != after, "OPERATION_EFFECT")
        expected[path] = (before, after)
    actual = {p: (base.get(p), target.get(p)) for p in base.keys() | target.keys()
              if base.get(p) != target.get(p)}
    need(actual == expected, "EXACT_COMPLETE_POST14D_DELTA")
    return {"added": sum(a is None for a, b in actual.values()),
            "modified": sum(a is not None and b is not None for a, b in actual.values()),
            "deleted": sum(b is None for a, b in actual.values())}

def validate_pair(pair, operation):
    need(pair["path"] == operation["path"] and pair["mode"] == operation["mode"], "PAIR_PATH")
    before = pair["before"]["complete_utf8"].encode("utf-8")
    after = pair["after"]["complete_utf8"].encode("utf-8")
    authenticate(before, pair["before"]["identity"], "pair before")
    authenticate(after, pair["after"]["identity"], "pair after")
    need(pair["before"]["identity"] == operation["before"]
         and pair["after"]["identity"] == operation["after"], "PAIR_OPERATION_JOIN")
    return before, after

def modify_baseline_row(E, old, baseline, before, after, mode, evidence, is_move):
    row = copy.deepcopy(old)
    base_pin, before_pin, after_pin = identity(baseline), identity(before), identity(after)
    need(row["old_blob"] == base_pin["git_blob"] and row["new_blob"] == before_pin["git_blob"],
         "ROW_PREIMAGE_IDENTITY")
    for key, value in (("old_bytes", base_pin["bytes"]), ("old_sha256", base_pin["sha256"]),
                       ("old_mode", mode), ("new_bytes", before_pin["bytes"]),
                       ("new_sha256", before_pin["sha256"]), ("new_mode", mode)):
        need(key not in row or row[key] == value, "ROW_PREIMAGE_METADATA:" + key)
    need("post14d_continuation" not in row, "ROW_ALREADY_INTEGRATED")
    row.update({"new_blob": after_pin["git_blob"], "new_bytes": after_pin["bytes"],
                "new_sha256": after_pin["sha256"], "new_mode": mode,
                "content_status": "exact-original-baseline-to-post14d-current-content-edits",
                "post14d_continuation": evidence})
    if not is_move or "content_edits" in row:
        row["content_edits"] = E.exact_hunk(baseline, after)
    return row


PREEXISTING_OWNER_LEDGER = {"bytes":79922751,"git_blob":"f83ee9927afff7a2067113a1909ba2980faf7ac2","sha256":"442794b6ac8c07434748f37dd140be1c7d5387b601e1f3c0424f3ca2992b0d84"}
PREEXISTING_OWNER_QUERY = {"bytes":25517,"sha256":"6ca31f4aec1cb4c0b495582ce919f683b435e6d4439bec58c6d6c4ed144b6a02","git_blob":"efea6def0e934b49cdd957b4df720cf1a909a630"}
PREEXISTING_OWNER_OPERATIONS = json.loads("{\"tools/audit_historical_organization.py\":{\"action\":\"M\",\"after\":{\"bytes\":3693,\"git_blob\":\"61ebdac2452a6941af08715b8c2269cb975e0f56\",\"sha256\":\"0e31a4a43af8b58be9156b1c13f81dac48413c45b9f95d9a7d01163356208a42\"},\"before\":{\"bytes\":3613,\"git_blob\":\"e3badfc9c73ac9622c25c194edd9566040f85b85\",\"sha256\":\"bcfdb045c7b0acf9affaf9c37777276b0fbbf956b627039883ece2dfefe645b8\"},\"mode\":\"100644\",\"path\":\"tools/audit_historical_organization.py\",\"stage\":\"checkpoint-repairs\"},\"tools/audit_r627_checkpoint.py\":{\"action\":\"M\",\"after\":{\"bytes\":25194,\"git_blob\":\"95ae51f75251f4df22661c51b6c302370f89ed62\",\"sha256\":\"f08cdc69763174fde739d69e968ae4da8bd0db422807813faea89cc6c6022d2d\"},\"before\":{\"bytes\":20840,\"git_blob\":\"fea3af92432ab4e35857851e23ef5f7302862d1c\",\"sha256\":\"4dc2eccbba22006d5a11c749e64b9d6a0ee0a99c57d8dc6ca74dce7dac299289\"},\"mode\":\"100644\",\"path\":\"tools/audit_r627_checkpoint.py\",\"stage\":\"checkpoint-repairs\"},\"tools/test_audit_r627_checkpoint.py\":{\"action\":\"M\",\"after\":{\"bytes\":12500,\"git_blob\":\"f6270882f388bcf30156048efc5065ad8a15a906\",\"sha256\":\"ca48987ae8298c94122dbd9cc5c1fd4cd35d33d708605c7d7324ed502e486362\"},\"before\":{\"bytes\":6151,\"git_blob\":\"fc93182a907d17271c14b7750061d345bc2dec16\",\"sha256\":\"e48c55f295c3537e2f5803ffab9952e6a9ab78d7fe8515883e665b5806e02561\"},\"mode\":\"100644\",\"path\":\"tools/test_audit_r627_checkpoint.py\",\"stage\":\"checkpoint-repairs\"},\"tools/frozen_test_inputs.json\":{\"action\":\"M\",\"after\":{\"bytes\":729684,\"git_blob\":\"0b0283db1bf783c2d1710a233049421d3fd697e4\",\"sha256\":\"2088d246f76561b249477fb8a218015ac24aead2d5d2f17bf75bb84e560dab66\"},\"before\":{\"bytes\":707870,\"git_blob\":\"6625c9c62a3fb2ea03ee3655ac927da05f2353be\",\"sha256\":\"e78b6ae6c21ce3addd11c9bbd6e158bcf557d90407603800b0a266f019fb5ac7\"},\"mode\":\"100644\",\"path\":\"tools/frozen_test_inputs.json\",\"stage\":\"checkpoint-repairs\"},\"tools/frozen_test_inputs.py\":{\"action\":\"M\",\"after\":{\"bytes\":12342,\"git_blob\":\"cb3801919774ed1c03d5c26da3f5946d614e4389\",\"sha256\":\"d67cd5264626a8222b9762906f1184ade0e229068761fd01fa382c65847398b8\"},\"before\":{\"bytes\":12342,\"git_blob\":\"8e8c1d3a35891ece93ccc9fac3b23f51811f2ded\",\"sha256\":\"1cdaa2b56cf2826020ce71b96717ee33ad57ff34e0aeb760e48b08f47c587a74\"},\"mode\":\"100644\",\"path\":\"tools/frozen_test_inputs.py\",\"stage\":\"checkpoint-repairs\"}}")

def admit_exact_preexisting_owner(original_pin, operation, old, baseline, current, target,
                                  before, after, move, edit):
    """Account for only the five wholly observed fixed14d files absent from its original ledger."""
    path = operation["path"]
    need(path in PREEXISTING_OWNER_OPERATIONS, "UNDECLARED_EXISTING_POST_BASELINE_FILE")
    need(original_pin == PREEXISTING_OWNER_LEDGER, "PREEXISTING_EXACT_LEDGER")
    need(old == path and old not in baseline and move is None and edit is None,
         "PREEXISTING_OWNER_COLLISION")
    expected = PREEXISTING_OWNER_OPERATIONS[path]
    need(operation == expected, "PREEXISTING_EXACT_OPERATION")
    need(identity(before) == expected["before"] and identity(after) == expected["after"],
         "PREEXISTING_WHOLE_PAIR")
    need(current.get(path) == tuple_of(expected["before"], expected["mode"])
         and target.get(path) == tuple_of(expected["after"], expected["mode"]),
         "PREEXISTING_EXACT_TREES")
    return {"path": path, "blob": expected["before"]["git_blob"], "mode": expected["mode"],
            "bytes": expected["before"]["bytes"], "sha256": expected["before"]["sha256"],
            "reason": "Declare the exact previously existing infrastructure file omitted from the fixed14d ledger; preserve its full predecessor and reversible later edit.",
            "preexisting_ownership": {"schema": "p196.fixed14d.exact-preexisting-owner.v1",
                "observed_query": PREEXISTING_OWNER_QUERY, "fixed14d_ledger": original_pin,
                "original_commit": BASE, "original_tree": BASE_TREE,
                "predecessor": expected["before"], "target_commit": TARGET,
                "target_tree": TARGET_TREE, "successor": expected["after"],
                "baseline_absent": True, "prior_ledger_owner_absent": True,
                "complete_predecessor_in": "source-pairs.jsonl",
                "native_acceptance": None, "canonical_gate_acceptance": None}}

def compose(E, L, repo, original, baseline, current, target, operations, pairs, baseline_read, context):
    text, doc, locations, bounds, close = E.parse_manifest(original)
    need(doc["schema_version"] == 1 and doc["base_commit"] == BASELINE and KEY not in doc, "LEDGER_BASELINE")
    migration = L.PhysicalMigration(repo, doc)
    E.logical_current_check(migration, baseline, current)
    delta = exact_delta(current, target, operations)
    pair_by_path = {p["path"]: p for p in pairs}
    need(len(pair_by_path) == len(pairs) and set(pair_by_path) ==
         {r["path"] for r in operations if r["action"] == "M"}, "COMPLETE_MODIFICATION_DOMAIN")
    indices = {"moves": {r["old_path"]: i for i, r in enumerate(doc["moves"])},
               "edits": {migration.resolve(r["path"]): i for i, r in enumerate(doc["edits"])},
               "new_files": {r["path"]: i for i, r in enumerate(doc["new_files"])}}
    changed = {k: {} for k in indices}
    added = {k: [] for k in indices}
    removed = {k: set() for k in indices}
    pairs_out, accounting = [], []
    admitted_preexisting = []
    original_pin = identity(original)
    for operation in operations:
        path, mode, stage = operation["path"], operation["mode"], operation["stage"]
        evidence = {"stage": stage, "source_before": operation["before"], "source_after": operation["after"],
                    "fixed14d_ledger": original_pin, "context": context,
                    "native_acceptance": None, "canonical_gate_acceptance": None}
        if operation["action"] == "A":
            need(path not in baseline and path not in migration._old_for_new
                 and path not in migration.edits and path not in migration.new_files,
                 "NEW_FILE_OWNERSHIP_COLLISION")
            row = {"path": path, "blob": operation["after"]["git_blob"], "mode": mode,
                   "bytes": operation["after"]["bytes"],
                   "reason": "Retain the exact reviewed post14d addition; no source or native acceptance is inferred.",
                   "post14d_stage": stage}
            if "sha256" in operation["after"]:
                row["sha256"] = operation["after"]["sha256"]
            if "original_path" in operation:
                row["original_path"] = operation["original_path"]
                row["original_commit"] = operation["original_commit"]
            added["new_files"].append(row)
            accounting.append({"path": path, "action": "A", "stage": stage,
                               "before": None, "after": operation["after"],
                               "ledger_owner": "new_files"})
            continue
        before, after = validate_pair(pair_by_path[path], operation)
        old = migration.original_path(path)
        move = migration.moves.get(old)
        edit = migration.edits.get(path)
        new_index = indices["new_files"].get(path)
        base_body = None
        if old in baseline:
            need(new_index is None and baseline[old]["mode"] == mode, "BASELINE_OWNER_COLLISION")
            base_body = baseline_read(baseline[old]["git_blob"])
            need(identity(base_body)["git_blob"] == baseline[old]["git_blob"], "BASELINE_BODY_IDENTITY")
            if edit is not None:
                need(edit["old_blob"] == identity(base_body)["git_blob"]
                     and edit["new_blob"] == identity(before)["git_blob"], "EXISTING_EDIT_IDENTITY")
                if "content_edits" in edit:
                    need(E.forward(base_body, edit["content_edits"]) == before
                         and L.restore_edits(before, edit["content_edits"]) == base_body,
                         "EXISTING_COMPLETE_BASELINE_INVERSE")
                else:
                    need(identity(before)["git_blob"] == edit["new_blob"], "EXISTING_EDIT_BEFORE")
            else:
                need(base_body == before, "MISSING_BASELINE_EDIT")
            immutable = ((move or {}).get("immutable", False) or (edit or {}).get("immutable", False)
                         or (move or {}).get("reference_policy") == "historical"
                         or (edit or {}).get("reference_policy") == "historical"
                         or (old.lower().endswith(L._ARCHIVE_ENDINGS) and old not in L._GENERATED_COMPRESSED))
            need(not immutable or base_body == after, "IMMUTABLE_BASELINE_EDIT")
            if move is not None:
                updated = modify_baseline_row(E, move, base_body, before, after, mode, evidence, True)
                need(updated["old_path"] == old and updated["new_path"] == path, "MOVE_LOCATION_CHANGED")
                changed["moves"][indices["moves"][old]] = updated
            need(base_body != after, "UNEXPECTED_BASELINE_REVERSION_REQUIRES_SEPARATE_REVIEW")
            if edit is None:
                edit = {"path": path, "old_blob": identity(base_body)["git_blob"],
                        "new_blob": identity(before)["git_blob"],
                        "reason": "Compose the exact reviewed later source edit with its original baseline."}
            updated = modify_baseline_row(E, edit, base_body, before, after, mode, evidence, False)
            need(E.forward(base_body, updated["content_edits"]) == after
                 and L.restore_edits(after, updated["content_edits"]) == base_body, "NEW_BASELINE_INVERSE")
            if path in indices["edits"]:
                changed["edits"][indices["edits"][path]] = updated
            else:
                added["edits"].append(updated)
            owner = "baseline"
        else:
            need(move is None and edit is None, "UNDECLARED_EXISTING_POST_BASELINE_FILE")
            if new_index is None:
                row = admit_exact_preexisting_owner(original_pin, operation, old, baseline, current, target,
                                                    before, after, move, edit)
                admitted_preexisting.append(path)
            else:
                row = copy.deepcopy(doc["new_files"][new_index])
            need(not row.get("immutable", False) and row.get("reference_policy") != "historical",
                 "IMMUTABLE_POST_BASELINE_EDIT")
            need(row["path"] == path and row["blob"] == identity(before)["git_blob"]
                 and row["mode"] == mode and "post14d_continuation" not in row, "NEW_FILE_PREIMAGE")
            for key in ("bytes", "sha256"):
                need(key not in row or row[key] == identity(before)[key], "NEW_FILE_PREIMAGE_METADATA")
            row.update({"blob": identity(after)["git_blob"], "bytes": len(after),
                        "sha256": identity(after)["sha256"], "post14d_continuation": evidence})
            if new_index is None:
                added["new_files"].append(row)
            else:
                changed["new_files"][new_index] = row
            owner = "new_files"
        exact = E.exact_hunk(before, after)
        need(E.forward(before, exact) == after and L.restore_edits(after, exact) == before, "LATER_PAIR_INVERSE")
        pairs_out.append({"path": path, "stage": stage, "mode": mode, "owner": owner,
                          "baseline_path": old if base_body is not None else None,
                          "baseline": None if base_body is None else
                              {"identity": identity(base_body), "complete_utf8": base_body.decode("utf-8")},
                          "before": {"identity": identity(before), "complete_utf8": before.decode("utf-8")},
                          "after": {"identity": identity(after), "complete_utf8": after.decode("utf-8")},
                          "coordinate_unit": "original UTF-8 bytes", "forward": exact,
                          "whole_inverse": True, "native_acceptance": None})
        accounting.append({"path": path, "action": "M", "stage": stage,
                           "before": identity(before), "after": identity(after), "ledger_owner": owner})
    if original_pin == PREEXISTING_OWNER_LEDGER:
        need(len(admitted_preexisting) == len(PREEXISTING_OWNER_OPERATIONS)
             and set(admitted_preexisting) == set(PREEXISTING_OWNER_OPERATIONS),
             "PREEXISTING_COMPLETE_DOMAIN")
    continuation = {"schema": "p196.post14d.accepted-source-continuation.v1",
                    "status": "EXACT_SOURCE_CORRESPONDENCE_CURRENT_GATES_PENDING",
                    "fixed14d_manifest": original_pin, "source_context": context,
                    "baseline": BASELINE, "delta": delta, "whole_modification_pairs": len(pairs),
                    "preservation_227_approvals_literal": True,
                    "preexisting_ownership_admissions": sorted(admitted_preexisting),
                    "preexisting_ownership_query": PREEXISTING_OWNER_QUERY if admitted_preexisting else None,
                    "opaque_additions": "Git mode/blob/size only unless an explicit SHA256 was supplied.",
                    "native_acceptance": None, "canonical_gate_result": None}
    splices = []
    for name in indices:
        splices.extend(E.array_splices(text, name, locations[name], bounds[name],
                                       changed[name], removed[name], added[name]))
    insertion = ",\n  " + json.dumps(KEY) + ": " + \
                json.dumps(continuation, ensure_ascii=False, indent=2).replace("\n", "\n  ") + "\n"
    splices.append((close, close, insertion, "top-level/" + KEY))
    patches = E.byte_patches(original, text, splices)
    result = E.forward(original, patches)
    need(len(result) <= FILE_CAP and L.restore_edits(result, patches) == original, "WHOLE_LEDGER_INVERSE")
    after_doc = parsed(result)
    for key, value in doc.items():
        if key not in indices:
            need(after_doc[key] == value, "UNSELECTED_TOP_LEVEL_CHANGED")
    for name in indices:
        expected = [changed[name].get(i, row) for i, row in enumerate(doc[name])]
        expected += added[name]
        need(after_doc[name] == expected, "UNSELECTED_ROW_OR_ORDER_CHANGED")
    E.logical_current_check(L.PhysicalMigration(repo, after_doc), baseline, target)
    return {"raw": result, "patches": patches, "pairs": pairs_out, "accounting": accounting,
            "counts": {k: {"replaced": len(changed[k]), "added": len(added[k])} for k in indices},
            "delta": delta}

def tree_rows(raw):
    rows = []
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, name = record.split(b"\t", 1)
        mode, kind, sha = header.decode("ascii").split(" ")
        name = name.decode("utf-8", errors="strict")
        need("/" not in name and name not in {"", ".", ".."} and "\0" not in name, "TREE_BASENAME")
        need(mode in {"040000", "100644", "100755"} and kind == ("tree" if mode == "040000" else "blob"),
             "TREE_ENTRY_TYPE")
        need(len(sha) == 40 and all(x in "0123456789abcdef" for x in sha), "TREE_SHA")
        rows.append({"path": name, "mode": mode, "type": kind, "sha": sha})
    need(len(rows) == len({r["path"] for r in rows}), "TREE_DUPLICATE")
    return rows

def tree_hash(rows):
    body = b""
    for row in sorted(rows, key=lambda x: (x["path"] + ("/" if x["type"] == "tree" else "")).encode("utf-8")):
        mode = "40000" if row["mode"] == "040000" else row["mode"]
        body += mode.encode("ascii") + b" " + row["path"].encode("utf-8") + b"\0" + bytes.fromhex(row["sha"])
    return hashlib.sha1(b"tree " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest()

def candidate_plan(E, repo, after, original):
    rows, child = [], after["git_blob"]
    for directory, name in (("docs/history", "physical_migration.json"), ("docs", "history"), ("", "docs")):
        ref = TARGET + (":" + directory if directory else "")
        before = tree_rows(E.git_read(repo, ["ls-tree", "-z", ref]))
        expected = E.git_read(repo, ["rev-parse", ref if directory else TARGET + "^{tree}"], 128).strip().decode()
        need(tree_hash(before) == expected, "TARGET_RAW_TREE")
        chosen = [r for r in before if r["path"] == name]
        need(len(chosen) == 1, "TARGET_CHILD")
        if directory == "docs/history":
            need(chosen[0]["sha"] == original["git_blob"] and chosen[0]["mode"] == "100644", "OLD_LEDGER_LEAF")
        newer = [dict(r, sha=child) if r["path"] == name else dict(r) for r in before]
        child = tree_hash(newer)
        rows.append({"directory": directory, "changed_name": name, "before_tree": expected, "after_tree": child,
                     "before": before, "after": newer})
    need(rows[-1]["before_tree"] == TARGET_TREE, "TARGET_ROOT")
    return {"schema": "p196.post14d.integration-candidate.v1", "base_commit": TARGET, "base_tree": TARGET_TREE,
            "ordered_parents": [TARGET], "tree": child, "directories": rows,
            "operation": {"action": "M", "path": MANIFEST, "mode": "100644", "before": original, "after": after},
            "actual_commit": None, "actual_tree_created": False, "authority": None,
            "native_acceptance": None, "canonical_gate_result": None}

def hierarchy_hash(leaves):
    directories = {"": {}}
    for path, row in leaves.items():
        safe_name(path)
        pieces = path.split("/")
        for i in range(len(pieces) - 1):
            directory = "/".join(pieces[:i])
            child = pieces[i]
            need(child not in directories.setdefault(directory, {}) or
                 directories[directory][child]["type"] == "tree", "TREE_FILE_DIRECTORY_COLLISION")
            directories[directory][child] = {"path": child, "mode": "040000", "type": "tree", "sha": None}
            directories.setdefault("/".join(pieces[:i+1]), {})
        parent = "/".join(pieces[:-1])
        need(pieces[-1] not in directories[parent], "TREE_LEAF_COLLISION")
        directories[parent][pieces[-1]] = {"path": pieces[-1], "mode": row["mode"],
                                          "type": "blob", "sha": row["git_blob"]}
    hashes = {}
    for directory in sorted(directories, key=lambda x: (-x.count("/") - bool(x), x)):
        rows = []
        for entry in directories[directory].values():
            entry = dict(entry)
            if entry["type"] == "tree":
                child = directory + "/" + entry["path"] if directory else entry["path"]
                need(child in hashes, "TREE_CHILD_FIRST")
                entry["sha"] = hashes[child]
            rows.append(entry)
        hashes[directory] = tree_hash(rows)
    return hashes[""]

def stage_roots(spec, base, target, operations):
    need(hierarchy_hash(base) == spec["source_base"]["tree"], "COMPLETE_BASE_ROOT_REHASH")
    current = dict(base)
    observed = []
    for stage in spec["stages"]:
        selected = [r for r in operations if r["stage"] == stage["stage"]]
        need(len(selected) == stage["operations"], "STAGE_DOMAIN")
        for row in selected:
            need(current.get(row["path"]) == tuple_of(row["before"], row["mode"]), "STAGE_PREIMAGE")
            current[row["path"]] = tuple_of(row["after"], row["mode"])
        digest = hierarchy_hash(current)
        need(digest == stage["after_tree"], "EXACT_INTERMEDIATE_TREE:" + stage["stage"])
        observed.append({"stage": stage["stage"], "after_tree": digest, "operations": len(selected)})
    need(current == target and observed[-1]["after_tree"] == spec["target"]["tree"], "FULL_TARGET_COMPOSITION")
    return observed

def check_binding(binding, spec):
    need(binding.get("schema") == "p196.post14d.actual-export-binding.v1"
         and binding.get("status") == "ACCEPTED_COMPLETE_FIXED_14D_EXPORT_DATA", "ACTUAL_EXPORT_DATA_NOT_ADOPTED")
    need(binding["specification"] == SPEC_PIN
         and binding["accepted_export_source"] == spec["fixed_export"]["source"]
         and binding["accepted_fixed_specification"] == spec["fixed_export"]["specification"], "BINDING_SOURCE_JOIN")
    complete_pin(binding["Root_export_DATA_adoption"])
    need(binding["actual_export_candidate"] is None, "NO_PUBLISHED_FIXED_EXPORT_CANDIDATE")
    need(binding["executed_candidate_plan"] == spec["fixed_export"]["executed_plan"]
         and binding["executed_source_receipt"] == spec["fixed_export"]["executed_source_receipt"],
         "ACTUAL_EXECUTION_AND_PLAN_BINDING")
    need(set(binding["export_outputs"]) == EXPORT_FILES, "ACTUAL_EXPORT_COMPLETE_DOMAIN")
    for value in binding["export_outputs"].values():
        complete_pin(value)
    need(binding["export_outputs"]["manifest.after.json"] == spec["fixed_export"]["executed_after_identity"],
         "ACTUAL_COMPUTED_AFTERMAP_IDENTITY")
    need(binding["execution_authority"] is None, "DATA_BINDING_IS_NOT_EXECUTION_AUTHORITY")
    return None


def verify_actual_export(E, L, repo, folder, binding, spec, current, baseline, executed_plan, executed_receipt):
    need(folder.is_dir() and not folder.is_symlink(), "ACTUAL_EXPORT_FOLDER")
    need(EXPORT_FILES.issubset({p.name for p in folder.iterdir()}), "MISSING_ACTUAL_EXPORT_FILES")
    selected_raw = {}
    for name in sorted(EXPORT_FILES):
        raw = read_regular(folder / name)
        authenticate(raw, binding["export_outputs"][name], "actual export/" + name)
        if name != "selected-bodies.jsonl":
            selected_raw[name] = raw
    before, after = selected_raw["manifest.before.json"], selected_raw["manifest.after.json"]
    authenticate(before, spec["fixed_export"]["manifest_before"], "original full ledger")
    report = parsed(selected_raw["repair-report.json"])
    patches = parsed(selected_raw["manifest.patches.json"])
    selection = parsed(selected_raw["selection.json"])
    need(report["checkout"] == spec["source_base"]
         and report["baseline"] == spec["baseline"]
         and report["fixed_specification"] == spec["fixed_export"]["specification"]
         and report["selected_targets"] == 425 and report["historical_approvals_preserved"] == 227,
         "ACTUAL_EXPORT_REPORT")
    for field in ("whole_original_manifest_authenticated", "whole_original_json_parsed",
                  "whole_manifest_forward_inverse", "whole_selected_baseline_source_inverses",
                  "all_other_manifest_bytes_literal"):
        need(report[field] is True, "ACTUAL_EXPORT_GUARD")
    need(report["loader_literal"] == spec["literal_inputs"]["physical_loader"]
         and report["historical_preservation_receipt_literal"] == spec["literal_inputs"]["preservation_receipt"]
         and report["repository_mutated"] is False and report["git_objects_created"] is False
         and report["refs_changed"] is False and report["native_commands"] == 0, "ACTUAL_EXPORT_SCOPE")
    ids = report["output_identities_before_report"]
    need(set(ids) == EXPORT_FILES - {"repair-report.json"}
         and all(ids[n] == binding["export_outputs"][n] for n in ids), "ACTUAL_EXPORT_OUTPUT_JOIN")
    need(report["proposed_operations"] == [{"action": "M", "path": MANIFEST, "mode": "100644",
         "before": identity(before), "after": identity(after)}], "ACTUAL_EXPORT_ONLY_ONE_MANIFEST")
    need(patches["manifest_before"] == identity(before) and patches["manifest_after"] == identity(after)
         and patches["coordinate_unit"] == "original UTF-8 bytes" and patches["whole_inverse_exact"] is True,
         "ACTUAL_EXPORT_PATCH_BINDING")
    need(E.forward(before, patches["forward"]) == after
         and L.restore_edits(after, patches["forward"]) == before, "ACTUAL_EXPORT_WHOLE_INVERSE")
    need(selection["fixed_specification"] == spec["fixed_export"]["specification"]
         and len(selection["paths"]) == 425, "ACTUAL_EXPORT_425_SELECTION")
    doc = parsed(after)
    continuation = doc["accepted_generation_n_continuation"]
    need(continuation["fixed_specification"] == spec["fixed_export"]["specification"]
         and continuation["current_source"] == BASE and continuation["selected_paths"] == 425
         and continuation["historical_preservation_approvals_227_literal"] is True, "FIXED_14D_PROVENANCE")
    E.logical_current_check(L.PhysicalMigration(repo, doc), baseline, current)
    expected = dict(current)
    expected[MANIFEST] = {"mode": "100644", "git_blob": identity(after)["git_blob"]}
    need(hierarchy_hash(expected) == executed_plan["tree"]
         and executed_plan["parent"] == BASE and executed_plan["base_tree"] == BASE_TREE
         and executed_plan["tree"] == spec["fixed_export"]["executed_proposed_tree"], "ACTUAL_COMPUTED_EXPORT_TREE")
    need(executed_plan["operation"] == {"action": "M", "path": MANIFEST, "mode": "100644",
         "before": spec["fixed_export"]["manifest_before"]["git_blob"], "after": identity(after)},
         "ACTUAL_EXPORT_PLAN_OPERATION")
    child = identity(after)["git_blob"]
    need(len(executed_plan["directories"]) == 3, "ACTUAL_EXPORT_PLAN_DIRECTORY_DOMAIN")
    for row in executed_plan["directories"]:
        need(tree_hash(row["before"]) == row["before_tree"]
             and tree_hash(row["after"]) == row["after_tree"], "ACTUAL_EXPORT_PLAN_RAW_TREE")
        expected_rows = [dict(x, sha=child) if x["path"] == row["changed_name"] else dict(x) for x in row["before"]]
        need(expected_rows == row["after"]
             and sum(x["path"] == row["changed_name"] for x in row["before"]) == 1,
             "ACTUAL_EXPORT_PLAN_EXACT_CHILD")
        child = row["after_tree"]
    need(child == executed_plan["tree"], "ACTUAL_EXPORT_PLAN_ROOT")
    need(executed_receipt["checkout"] == spec["source_base"]
         and executed_receipt["candidate_plan"] == binding["executed_candidate_plan"]
         and executed_receipt["export_complete"] is True
         and executed_receipt["status"] == "EXPORT_COMPLETE_CANONICAL_GATE_FAILURES_RETAINED",
         "ACTUAL_EXPORT_EXECUTION_JOIN")
    for name in ("tools/physical_migration.py", "tools/audit_preservation.py"):
        gate = executed_receipt["canonical_gates"][name]
        need(gate["status"] == "FAILED" and gate["exit_code"] == 1 and gate["stream_complete"] is True,
             "ORIGINAL_CANONICAL_FAILURE_PRESERVED")
    # The original complete export is retained even though its two canonical
    # gates and later publication failed. No candidate commit exists here.
    STATE["actual_export_authenticated"] = True
    return after

def run(args):
    repo = Path(args.repo).resolve(strict=True)
    out = Path(args.out)
    need(repo.is_dir() and out.parent.resolve(strict=True).is_dir() and not out.exists()
         and not out.is_symlink() and not out.resolve().is_relative_to(repo), "FRESH_EXTERNAL_OUTPUT")
    out.mkdir(mode=0o700)
    STATE["out"] = str(out)
    root = Path(args.inputs).resolve(strict=True)
    spec_raw = read_regular(root / "post14d-spec.json", 1024 * 1024)
    authenticate(spec_raw, SPEC_PIN, "specification")
    spec = parsed(spec_raw)
    E = literal_module(root / "repair_physical_ledger.py", EXPORTER_PIN, "reviewed_fixed14d_exporter")
    L = literal_module(root / "physical_migration.py", LOADER_PIN, "reviewed_physical_migration")
    binding_raw = read_regular(args.binding, 1024 * 1024)
    need(isinstance(args.binding_sha256, str) and len(args.binding_sha256) == 64
         and hashlib.sha256(binding_raw).hexdigest() == args.binding_sha256, "EXTERNAL_BINDING_PIN")
    binding = parsed(binding_raw)
    check_binding(binding, spec)
    adoption = read_regular(args.export_adoption, 4 * 1024 * 1024)
    authenticate(adoption, binding["Root_export_DATA_adoption"], "genuine selected Root export adoption")
    plan_raw = read_regular(args.export_plan, 1024 * 1024)
    receipt_raw = read_regular(args.export_execution, 1024 * 1024)
    authenticate(plan_raw, binding["executed_candidate_plan"], "actual computed candidate plan")
    authenticate(receipt_raw, binding["executed_source_receipt"], "actual fixed export execution")
    executed_plan, executed_receipt = parsed(plan_raw), parsed(receipt_raw)
    operation_raw = read_regular(root / "declared-operations.json", 8 * 1024 * 1024)
    modification_raw = read_regular(root / "complete-modifications.json", 8 * 1024 * 1024)
    authenticate(operation_raw, spec["operations"], "complete exact operation table")
    authenticate(modification_raw, spec["complete_modifications"], "complete seven source pairs")
    operations = parsed(operation_raw)["operations"]
    pairs = parsed(modification_raw)["pairs"]
    need(len(operations) == 5567 and len(pairs) == 7, "FIXED_DOMAINS")
    STATE["stage"] = "complete-fixed-trees"
    need(E.git_read(repo, ["rev-parse", "--verify", "HEAD"], 128).strip().decode("ascii") == TARGET, "TARGET_HEAD")
    need(not E.git_read(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=normal"]), "INPUT_CHECKOUT_DIRTY")
    base = E.git_tree(repo, BASE, BASE_TREE)
    target = E.git_tree(repo, TARGET, TARGET_TREE)
    baseline = E.git_tree(repo, BASELINE, spec["baseline"]["tree"])
    stages = stage_roots(spec, base, target, operations)
    need(exact_delta(base, target, operations) == {"added": 5560, "modified": 7, "deleted": 0}, "FIXED_DELTA_COUNTS")
    for path, key in ((spec["paths"]["loader"], "physical_loader"),
                      (spec["paths"]["preservation"], "preservation_receipt"),
                      (spec["paths"]["preservation_audit"], "preservation_audit")):
        expected = spec["literal_inputs"][key]
        E.exact_leaf(base, path, expected, "100644")
        E.exact_leaf(target, path, expected, "100644")
        authenticate(read_regular(E.repository_file(repo, path)), expected, path)
    preservation_raw = read_regular(E.repository_file(repo, spec["paths"]["preservation"]))
    need(len(parsed(preservation_raw)["changes"]) == 227, "HISTORICAL_APPROVAL_DOMAIN")
    authenticate(read_regular(E.repository_file(repo, MANIFEST)),
                 spec["fixed_export"]["manifest_before"], "unapplied target ledger")
    for row in operations:
        if row["action"] == "M":
            raw = read_regular(E.repository_file(repo, row["path"]))
            authenticate(raw, row["after"], "actual current modification/" + row["path"])
    STATE["stage"] = "genuine-fixed14d-output"
    before = verify_actual_export(E, L, repo, Path(args.fixed_export).resolve(strict=True),
                                  binding, spec, base, baseline, executed_plan, executed_receipt)
    emit(out, "fixed14d.manifest.json", before)
    context = {"specification": SPEC_PIN, "actual_export_binding": identity(binding_raw),
               "Root_export_DATA_adoption": binding["Root_export_DATA_adoption"],
               "executed_candidate_plan": binding["executed_candidate_plan"],
               "executed_source_receipt": binding["executed_source_receipt"],
               "actual_export_candidate": None, "prior_canonical_gates": "BOTH_FAILED_EXIT_1",
               "target": spec["target"], "declared_operations": spec["operations"],
               "complete_pairs": spec["complete_modifications"]}
    STATE["stage"] = "exact-later-composition"
    result = compose(E, L, repo, before, baseline, base, target, operations, pairs,
                     lambda sha: E.baseline_blob(repo, sha), context)
    after = result["raw"]
    after_pin = emit(out, "integrated.manifest.json", after)
    patches = {"schema": "p196.post14d.whole-manifest-correspondence.v1",
               "before": identity(before), "after": after_pin, "coordinate_unit": "original UTF-8 bytes",
               "forward": result["patches"], "inverse_rule": "literal physical_migration.restore_edits",
               "whole_inverse": True, "all_other_bytes_literal": True, "context": context}
    emit(out, "integration.patches.json", encoded(patches))
    body_lines = b"".join((json.dumps(p, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
                          for p in result["pairs"])
    emit(out, "source-pairs.jsonl", body_lines)
    emit(out, "operation-accounting.json", encoded({"schema": "p196.post14d.operation-accounting.v1",
         "operations": result["accounting"], "counts": result["counts"], "delta": result["delta"],
         "stage_roots": stages, "original_aliases": "Every pre-existing path outside the seven modifications remains literal."}))
    plan = candidate_plan(E, repo, after_pin, spec["fixed_export"]["manifest_before"])
    future = dict(target)
    future[MANIFEST] = {"mode": "100644", "git_blob": after_pin["git_blob"]}
    need(hierarchy_hash(future) == plan["tree"], "COMPLETE_PLANNED_ROOT")
    emit(out, "candidate-plan.json", encoded(plan))
    authenticate(read_regular(E.repository_file(repo, spec["paths"]["preservation"])),
                 spec["literal_inputs"]["preservation_receipt"], "final literal preservation receipt")
    need(not E.git_read(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=normal"]), "READ_ONLY_FINAL_CHECKOUT")
    report = {"schema": "p196.post14d.integration-report.v1", "status": "EXACT_INTEGRATED_SOURCE_EXPORT_ONLY",
              "context": context, "before": identity(before), "after": after_pin, "stage_roots": stages,
              "delta": result["delta"], "row_counts": result["counts"], "whole_source_pairs": 7,
              "whole_manifest_inverse": True, "unchanged_preservation_receipt": identity(preservation_raw),
              "historical_approval_records": 227, "candidate_plan": STATE["outputs"]["candidate-plan.json"],
              "output_identities_before_report": dict(STATE["outputs"]),
              "repository_mutated": False, "git_objects_created": False, "refs_changed": False,
              "native_commands": 0, "actual_candidate": None, "current_Python_tests": None,
              "physical_migration_validate": None, "audit_preservation": None, "canonical_generation": None,
              "qualification": spec["qualification"]}
    emit(out, "integration-report.json", encoded(report))
    STATE["stage"] = "complete"
    emit(out, "terminal.json", encoded({"schema": "p196.post14d.terminal.v1", "status": "SUCCESS",
         "outputs": dict(STATE["outputs"]), "actual_export_authenticated": True,
         "execution_scope": "read-only exact ledger preparation", "native_commands": 0, "refs_changed": False}))
    print(json.dumps({"status": report["status"], "manifest_after": after_pin,
                      "candidate_tree": plan["tree"], "output_files": len(STATE["outputs"])}, sort_keys=True))
    return 0

DIAGNOSTIC_MESSAGE_BYTES = 4096
DIAGNOSTIC_LABEL_PREFIXES = [
    "Migration destination bytes differ from the reviewed new blob: ",
    "Read-only export changed or observed changes in the checkout",
    "Migration destination is missing or is not a regular file: ",
    "Content edit forward replay does not recover current bytes",
    "No pre-migration payload exists in the baseline Git tree: ",
    "Declared content edits do not recover the original blob: ",
    "Migration old mode does not match the baseline Git tree: ",
    "Current bytes do not match declared replacement at edit ",
    "Logical current-tree correspondence remains incomplete: ",
    "Migration source does not match the baseline Git tree: ",
    "Physical migration manifest must not be a symbolic link",
    "Recovered bytes do not match declared original fragment",
    "Immutable archive or saved binary payload was edited: ",
    "UNEXPECTED_BASELINE_REVERSION_REQUIRES_SEPARATE_REVIEW",
    "Existing baseline metadata requires separate review: ",
    "Historical content_edits fail exact baseline replay: ",
    "Declared new-file bytes differ from its exact blob: ",
    "Physical migration may not change executable modes: ",
    "Migration destination has an unrecorded file mode: ",
    "Content edit offset is outside the current payload",
    "Content-changed move has no reviewed edit record: ",
    "Guard is not the exact reviewed 105-byte insertion",
    "Migration recovered blob has the wrong identity: ",
    "Migration path is or traverses a symbolic link: ",
    "Multiple migration sources share a destination: ",
    "Physical migration requires an exact base_commit",
    "Selected complete bodies exceed fixed output cap",
    "Complete repaired ledger exceeds fixed file cap",
    "Immutable source needs a separate disposition: ",
    "New current file collides with a baseline owner",
    "Current checkout has an unselected tree change",
    "Unsupported physical migration manifest schema",
    "Invalid or ineffective content edit at index ",
    "Migration baseline Git tree is unavailable: ",
    "Migration original Git blob is unavailable: ",
    "Output size changed during complete readback",
    "Top-level close does not bind whole document",
    "Immutable ledger schema or baseline changed",
    "Nonbaseline source masquerades as move/edit",
    "Physical migration new_files must be a list",
    "Supposed missing path exists at GenerationN",
    "Unsupported baseline entry type or mode: ",
    "900-second preparation deadline exceeded",
    "Baseline owner also declared as new file",
    "Physical migration manifest is missing: ",
    "DATA_BINDING_IS_NOT_EXECUTION_AUTHORITY",
    "Existing new-file destination collision",
    "Migration path escapes the repository: ",
    "Output aggregate or file bound exceeded",
    "Unselected top-level metadata changed: ",
    "Duplicate migration edit destination: ",
    "Old ledger does not bind true baseline",
    "Output must be a new bounded directory",
    "Overlapping or unordered content edits",
    "Trailing non-whitespace manifest bytes",
    "UNDECLARED_EXISTING_POST_BASELINE_FILE",
    "Invalid original byte offset at edit ",
    "Unsupported or duplicate fixed leaf: ",
    "content_edits must be a nonempty list",
    "Duplicate or nonstring top-level key",
    "ORIGINAL_CANONICAL_FAILURE_PRESERVED",
    "Undeclared edit of a baseline file: ",
    "ACTUAL_EXPORT_PLAN_DIRECTORY_DOMAIN",
    "NO_PUBLISHED_FIXED_EXPORT_CANDIDATE",
    "Output already exists; no overwrite",
    "Baseline executable mode changed: ",
    "EXISTING_COMPLETE_BASELINE_INVERSE",
    "Historical approval domain changed",
    "Stale or overlapping baseline hunk",
    "ACTUAL_COMPUTED_AFTERMAP_IDENTITY",
    "ACTUAL_EXECUTION_AND_PLAN_BINDING",
    "Historical metadata key collision",
    "Move/edit identity disagreement: ",
    "Old ledger baseline mode mismatch",
    "Unselected row or order changed: ",
    "Unsupported migration file mode: ",
    "Complete manifest inverse failed",
    "Declared new-file mode differs: ",
    "Input executable mode mismatch: ",
    "Old renamed current path remains",
    "Unpreserved baseline file mode: ",
    "Whole output readback mismatch: ",
    "ACTUAL_EXPORT_ONLY_ONE_MANIFEST",
    "After-domain count disagreement",
    "Continuation key already exists",
    "UNSELECTED_ROW_OR_ORDER_CHANGED",
    "Whole byte hunk forward failure",
    "ACTUAL_EXPORT_DATA_NOT_ADOPTED",
    "ACTUAL_EXPORT_PLAN_EXACT_CHILD",
    "Invalid content edit at index ",
    "Literal source before mismatch",
    "Physical migration requires a ",
    "Read-only Git command failed: ",
    "Repository directory is absent",
    "ACTUAL_EXPORT_COMPLETE_DOMAIN",
    "Duplicate declared new file: ",
    "Invalid migration edit record",
    "Invalid migration move record",
    "Literal source after mismatch",
    "Missing exact new-file blob: ",
    "Stale migration edit record: ",
    "TREE_FILE_DIRECTORY_COLLISION",
    "Unexpected or repeated output",
    "ACTUAL_EXPORT_EXECUTION_JOIN",
    "ACTUAL_EXPORT_PLAN_OPERATION",
    "Baseline Git object mismatch",
    "COMPLETE_MODIFICATION_DOMAIN",
    "Duplicate migration source: ",
    "EXACT_COMPLETE_POST14D_DELTA",
    "IMMUTABLE_POST_BASELINE_EDIT",
    "NEW_FILE_OWNERSHIP_COLLISION",
    "UNSELECTED_TOP_LEVEL_CHANGED",
    "Whole source inverse failure",
    "Wrong ledger baseline/schema",
    "ACTUAL_COMPUTED_EXPORT_TREE",
    "ACTUAL_EXPORT_425_SELECTION",
    "ACTUAL_EXPORT_PATCH_BINDING",
    "ACTUAL_EXPORT_PLAN_RAW_TREE",
    "ACTUAL_EXPORT_WHOLE_INVERSE",
    "Fixed leaf tuple mismatch: ",
    "Input changed while reading",
    "Input checkout is not clean",
    "MISSING_ACTUAL_EXPORT_FILES",
    "UTF-8 row boundary mismatch",
    "Unsupported new-file mode: ",
    "Array index outside domain",
    "HISTORICAL_APPROVAL_DOMAIN",
    "Missing migration reason: ",
    "NEW_FILE_PREIMAGE_METADATA",
    "Read-only Git output bound",
    "Repository symbolic link: ",
    "Wrong actual checkout HEAD",
    "ACTUAL_EXPORT_OUTPUT_JOIN",
    "COMPLETE_BASE_ROOT_REHASH",
    "Invalid declared new file",
    "Manifest is not an object",
    "Missing new-file reason: ",
    "Wrong finite target count",
    "BASELINE_OWNER_COLLISION",
    "EXACT_INTERMEDIATE_TREE:",
    "Ineffective exact rename",
    "Missing required array: ",
    "Non-object migration row",
    "Output overlaps checkout",
    "READ_ONLY_FINAL_CHECKOUT",
    "Trailing top-level comma",
    "Unsafe repository path: ",
    "ACTUAL_EXPORT_PLAN_ROOT",
    "FULL_TARGET_COMPOSITION",
    "IMMUTABLE_BASELINE_EDIT",
    "Invalid repository path",
    "Missing top-level comma",
    "Nonfinite JSON number: ",
    "Overlapping row splices",
    "Target domain collision",
    "Wrong exact later delta",
    "BASELINE_BODY_IDENTITY",
    "EXISTING_EDIT_IDENTITY",
    "ROW_ALREADY_INTEGRATED",
    "ROW_PREIMAGE_METADATA:",
    "Replace/delete overlap",
    "Repository path escape",
    "Required arrays absent",
    "AGGREGATE_900_SECONDS",
    "COMPLETE_PLANNED_ROOT",
    "FRESH_EXTERNAL_OUTPUT",
    "MISSING_BASELINE_EDIT",
    "MOVE_LOCATION_CHANGED",
    "Not a regular input: ",
    "Output count exceeded",
    "ROW_PREIMAGE_IDENTITY",
    "ACTUAL_EXPORT_FOLDER",
    "ACTUAL_EXPORT_REPORT",
    "Duplicate JSON key: ",
    "EXISTING_EDIT_BEFORE",
    "EXTERNAL_BINDING_PIN",
    "FIXED_14D_PROVENANCE",
    "INPUT_CHECKOUT_DIRTY",
    "Missing object colon",
    "NEW_BASELINE_INVERSE",
    "Trailing array comma",
    "WHOLE_LEDGER_INVERSE",
    "ACTUAL_EXPORT_GUARD",
    "ACTUAL_EXPORT_SCOPE",
    "BINDING_SOURCE_JOIN",
    "COMPLETE_PIN_DIGEST",
    "INPUT_TYPE_OR_BOUND",
    "Identity mismatch: ",
    "Input bound or type",
    "Missing array comma",
    "Output file bound: ",
    "PAIR_OPERATION_JOIN",
    "TREE_LEAF_COLLISION",
    "Wrong fixed commits",
    "COMPLETE_PIN_SHAPE",
    "DUPLICATE_JSON_KEY",
    "FIXED_DELTA_COUNTS",
    "LATER_PAIR_INVERSE",
    "OUTPUT_SHORT_WRITE",
    "Wrong fixed tree: ",
    "COMPLETE_PIN_SIZE",
    "NEW_FILE_PREIMAGE",
    "INPUT_READ_BOUND",
    "Invalid Git blob",
    "OPERATION_DOMAIN",
    "OPERATION_EFFECT",
    "TREE_CHILD_FIRST",
    "LEDGER_BASELINE",
    "Non-UTF8 target",
    "OLD_LEDGER_LEAF",
    "OUTPUT_READBACK",
    "TARGET_RAW_TREE",
    "TREE_ENTRY_TYPE",
    "Missing exact ",
    "NONFINITE_JSON",
    "OPERATION_KIND",
    "STAGE_PREIMAGE",
    "TREE_DUPLICATE",
    "FIXED_DOMAINS",
    "INPUT_CHANGED",
    "INPUT_SYMLINK",
    "OUTPUT_DOMAIN",
    "TREE_BASENAME",
    "OUTPUT_BOUND",
    "STAGE_DOMAIN",
    "TARGET_CHILD",
    "PATH_ESCAPE",
    "TARGET_HEAD",
    "TARGET_ROOT",
    "IDENTITY:",
    "PAIR_PATH",
    "PATH_TYPE",
    "TREE_SHA"
]

DIAGNOSTIC_LABEL_PREFIXES = DIAGNOSTIC_LABEL_PREFIXES + ["PREEXISTING_EXACT_LEDGER","PREEXISTING_OWNER_COLLISION","PREEXISTING_EXACT_OPERATION","PREEXISTING_WHOLE_PAIR","PREEXISTING_EXACT_TREES","PREEXISTING_COMPLETE_DOMAIN"]

def failure_diagnostic(exc):
    """Return only reviewed fixed labels and a bounded message identity."""
    result = {"code": None, "message_identity": None, "message_status": "non-string-arguments",
              "raw_message_published": False, "traceback_published": False}
    arguments = exc.args
    if len(arguments) != 1 or type(arguments[0]) is not str:
        return result
    message = arguments[0]
    if len(message) > DIAGNOSTIC_MESSAGE_BYTES:
        result["message_status"] = "message-over-bound"
        return result
    try:
        raw = message.encode("utf-8", errors="strict")
    except UnicodeError:
        result["message_status"] = "message-invalid-utf8"
        return result
    if len(raw) > DIAGNOSTIC_MESSAGE_BYTES:
        result["message_status"] = "message-over-bound"
        return result
    result["message_identity"] = identity(raw)
    result["message_status"] = "unrecognized-reviewed-label"
    if type(exc).__name__ in ("Refusal", "ValueError"):
        for prefix in DIAGNOSTIC_LABEL_PREFIXES:
            if message == prefix or (prefix.endswith((":", " ")) and message.startswith(prefix)):
                result["code"] = prefix
                result["message_status"] = "reviewed-label"
                break
    return result

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repo", required=True)
    p.add_argument("--inputs", required=True)
    p.add_argument("--fixed-export", required=True)
    p.add_argument("--binding", required=True)
    p.add_argument("--binding-sha256", required=True)
    p.add_argument("--export-adoption", required=True)
    p.add_argument("--export-plan", required=True)
    p.add_argument("--export-execution", required=True)
    p.add_argument("--out", required=True)
    args = p.parse_args()
    install_limits()
    try:
        return run(args)
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL, 0)
        safe = {"schema": "p196.post14d.failure.v1", "status": "FAILED",
                "stage": STATE["stage"], "exception_type": type(exc).__name__,
                "diagnostic": failure_diagnostic(exc),
                "outputs_completed": dict(STATE["outputs"]),
                "actual_export_authenticated": STATE["actual_export_authenticated"],
                "current_acceptance": None, "repository_mutated": False, "refs_changed": False,
                "native_commands": 0}
        if "out" in STATE:
            try:
                emit(Path(STATE["out"]), "failure.json", encoded(safe))
            except BaseException:
                pass
        print(json.dumps(safe, sort_keys=True))
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

if __name__ == "__main__":
    raise SystemExit(main())
