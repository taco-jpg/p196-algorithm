#!/usr/bin/env python3
"""Append one reviewed additions table to genuine successful ledger DATA.

This program is checkout-read-only. It does not fetch, create Git objects,
publish refs, execute archive members, run Lean, or grant acceptance.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import signal
import stat
import sys
import types

BASELINE = "517b895d18591aaa1fb7730d1e016de89cc23153"
BASELINE_TREE = "b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"
MANIFEST = "docs/history/physical_migration.json"
PRESERVATION = "docs/audit/preservation_changes.json"
PRESERVED_KEY = "accepted_post14d_integration"
FILE_CAP = 201326592
TOTAL_CAP = 805306368
TREE_CAP = 33554432
ROW_CAP = 131072
LIMITS = {"address_space_bytes":4294967296, "cpu_seconds":600,
          "wall_seconds":900, "file_bytes":201326592,
          "total_output_bytes":805306368, "output_files":9,
          "git_seconds":45, "git_tree_bytes":33554432}
LIBRARIES = {
    "integrate_post14d.py": {"bytes":39434, "sha256":"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590", "git_blob":"361213ef7e94d79133d5d69d871386477c1135b8"},
    "repair_physical_ledger.py": {"bytes":41370, "sha256":"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc", "git_blob":"0418c21fcee6b6d5909ae4c807c8e2c9819ea919"},
    "physical_migration.py": {"bytes":18001, "sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece", "git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"}
}
SPEC_PIN = {"bytes":9245, "sha256":"23a1a059a04f1194b470ac78becd3ed3242fdd03f9eff5422d641554304008de", "git_blob":"aaeae6a24c8d48a358fdf425ced23ec28569f884"}
RECEIPT_PIN = {"bytes":419209, "sha256":"bef322ddddc675c5d1d2f85be7c2830277e00b8b510d9512f9454cddba2b033f", "git_blob":"56a962810b4db7ed6c6a64365341741a304d6e25"}
AUDIT_PIN = {"bytes":9608, "sha256":"88504977eb4cfeb17a287501deccd853f98039317a4d1dea9bd6397ed3eddb51", "git_blob":"6e7109fdd5f3b81ced79e5abbd0b4921bdb479d5"}
POST14D_FILES = {"fixed14d.manifest.json", "integrated.manifest.json",
    "integration.patches.json", "source-pairs.jsonl", "operation-accounting.json",
    "candidate-plan.json", "integration-report.json", "terminal.json"}
APPEND_FILES = {"input.manifest.json", "appended.manifest.json", "append.patches.json",
    "row-accounting.json", "tree-proof.json", "candidate-plan.json",
    "append-report.json", "terminal.json"}
ALLOWED = APPEND_FILES | {"failure.json"}
STATE = {"stage":"start", "outputs":{}, "genuine_input_authenticated":False,
         "repository_mutated":False, "git_objects_created":False,
         "refs_changed":False, "native_commands":0}

class Refusal(ValueError):
    pass

def need(value, label):
    if not value:
        raise Refusal(label)

def identity(data):
    return {"bytes":len(data), "sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def digest(value, length):
    return isinstance(value, str) and len(value) == length and all(c in "0123456789abcdef" for c in value)

def pin(value):
    need(isinstance(value, dict) and set(value) == {"bytes","sha256","git_blob"}, "COMPLETE_PIN")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= FILE_CAP
         and digest(value["sha256"],64) and digest(value["git_blob"],40), "PIN_VALUES")
    return value

def read_file(path, cap=FILE_CAP):
    path = Path(path)
    need(not path.is_symlink(), "SYMLINK_INPUT")
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= cap, "REGULAR_INPUT_BOUND")
        blocks, size = [], 0
        while True:
            block = os.read(fd, min(1048576, cap + 1 - size))
            if not block:
                break
            blocks.append(block)
            size += len(block)
            need(size <= cap, "READ_BOUND")
        after = os.fstat(fd)
        need(size == before.st_size and
             (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns) ==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns), "INPUT_CHANGED")
        return b"".join(blocks)
    finally:
        os.close(fd)

def authenticate(raw, expected, label):
    need(identity(raw) == pin(expected), "IDENTITY:" + label)
    return expected

def load_libraries(root):
    modules = []
    for index, (name, expected) in enumerate(LIBRARIES.items()):
        raw = read_file(root / name, expected["bytes"] + 1)
        authenticate(raw, expected, name)
        mod = types.ModuleType("_p196_append_literal_" + str(index))
        mod.__file__ = str(root / name)
        sys.modules[mod.__name__] = mod
        exec(compile(raw, mod.__file__, "exec"), mod.__dict__)
        modules.append(mod)
    return tuple(modules)

def safe_path(name):
    need(isinstance(name,str) and name and "\0" not in name and "\\" not in name, "PATH_TYPE")
    p = PurePosixPath(name)
    need(not p.is_absolute() and str(p) == name and
         all(x not in {"",".",".."} and x.lower() != ".git" for x in name.split("/")),
         "PATH_ESCAPE")
    return name

def source_tuple(value):
    need(isinstance(value,dict) and digest(value.get("commit"),40)
         and digest(value.get("tree"),40), "SOURCE_TUPLE")
    return {"commit":value["commit"], "tree":value["tree"]}

def selected_table(I, profile, raw):
    need(profile.get("schema") == "p196.ledger-append.profile.v1", "PROFILE_SCHEMA")
    need(profile["limits"] == LIMITS and profile["maximum_tree_rows"] == ROW_CAP, "FIXED_BOUNDS")
    need(profile["baseline"] == {"commit":BASELINE,"tree":BASELINE_TREE}, "FIXED_BASELINE")
    need(all(profile.get(k) is None for k in ("current_successful_input","Root_DATA_admission",
         "execution_authority","native_acceptance","canonical_gate_result")), "INERT_SOURCE_PROFILE")
    authenticate(raw, profile["table"], "selected additions table")
    table = I.parsed(raw)
    need(table["schema"] == profile["table_schema"] and
         table["schema"] in {"p196.accepted-post09c8-new-files.v1",
                            "p196.declared-post09c8-new-files.v1"}, "TABLE_SCHEMA")
    for key in ("source_base","source_target","stages","counts"):
        need(table[key] == profile[key], "PROFILE_TABLE:" + key)
    source_tuple(table["source_base"]); source_tuple(table["source_target"])
    need(profile["input_kind"] in {"post14d","ledger-append"}, "INPUT_KIND")
    need(profile["continuation_key"] == "accepted_intake_append_" + profile["table"]["git_blob"],
         "TABLE_BOUND_KEY")
    if profile["input_kind"] == "post14d":
        need(profile["predecessor_table"] is None and
             table["source_base"] == {"commit":I.TARGET,"tree":I.TARGET_TREE}, "FIRST_STAGE_BASE")
    else:
        pin(profile["predecessor_table"])
    stages, rows, counts = table["stages"], table["new_files"], table["counts"]
    need(isinstance(stages,list) and 1 <= len(stages) <= 16 and
         isinstance(rows,list) and 1 <= len(rows) <= ROW_CAP, "TABLE_DOMAIN")
    need(len({s["name"] for s in stages}) == len(stages), "DUPLICATE_STAGE")
    allowed = profile["allowed_roots"]
    need(isinstance(allowed,list) and allowed and len(set(allowed)) == len(allowed)
         and all(x in {"docs","research","calculation","reports","results"} for x in allowed),
         "REVIEWED_ARCHIVAL_ROOTS")
    seen, offset, previous = set(), 0, table["source_base"]
    row_keys = {"path","blob","mode","bytes","reason","post09c8_stage",
                "sha256","original_path","original_commit"}
    for stage in stages:
        need(isinstance(stage["name"],str) and stage["name"] and
             type(stage["added"]) is int and stage["added"] > 0 and
             {"commit":stage["before_commit"],"tree":stage["before_tree"]} == previous, "STAGE_CHAIN")
        previous = source_tuple({"commit":stage["after_commit"],"tree":stage["after_tree"]})
        group = rows[offset:offset+stage["added"]]
        need(len(group) == stage["added"], "STAGE_ROW_COUNT")
        for row in group:
            need(isinstance(row,dict) and set(row) <= row_keys and
                 {"path","blob","mode","bytes","reason","post09c8_stage"} <= set(row), "ADDITION_ROW_SHAPE")
            path = safe_path(row["path"])
            need(path.split("/")[0] in allowed and path not in seen, "NEW_PATH_DOMAIN")
            seen.add(path)
            need(row["post09c8_stage"] == stage["name"] and digest(row["blob"],40)
                 and row["mode"] in {"100644","100755"} and type(row["bytes"]) is int
                 and 0 <= row["bytes"] <= FILE_CAP and isinstance(row["reason"],str)
                 and row["reason"].strip(), "ADDITION_ROW_VALUES")
            need("sha256" not in row or digest(row["sha256"],64), "OPTIONAL_SHA256")
            need(("original_path" in row) == ("original_commit" in row), "ORIGIN_PAIR")
            if "original_path" in row:
                safe_path(row["original_path"])
                need(digest(row["original_commit"],40), "ORIGINAL_COMMIT")
        offset += stage["added"]
    need(offset == len(rows) and previous == table["source_target"], "FINAL_STAGE_DOMAIN")
    need(all(type(counts[k]) is int for k in ("added","modified","deleted","base_files","target_files")),
         "INTEGER_COUNTS")
    need(counts["added"] == len(rows) and counts["modified"] == 0 and counts["deleted"] == 0
         and type(counts["base_files"]) is int and counts["base_files"] > 0
         and counts["target_files"] == counts["base_files"] + len(rows) <= ROW_CAP, "TABLE_COUNTS")
    for label in ("retained_predecessor_aliases","within_attachment_aliases","inline_originals","opaque_content_aliases"):
        need(label not in table or isinstance(table[label],list), "ALIAS_DOMAIN")
    arrays = {"stages","new_files","retained_predecessor_aliases","within_attachment_aliases",
              "inline_originals","opaque_content_aliases"}
    need(all(not isinstance(value,list) or key in arrays for key,value in table.items()),
         "UNRECOGNIZED_TABLE_ARRAY")
    return table

def size_tree(I, E, repo, selected):
    selected = source_tuple(selected)
    got = E.git_read(repo, ["rev-parse","--verify",selected["commit"]+"^{tree}"],128).strip().decode("ascii")
    need(got == selected["tree"], "FIXED_TREE")
    raw = E.git_read(repo, ["ls-tree","-r","-l","-z",selected["commit"]],TREE_CAP)
    leaves = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, path_raw = record.split(b"\t",1)
        mode, kind, blob, length = header.decode("ascii").split()
        path = safe_path(path_raw.decode("utf-8",errors="strict"))
        need(kind == "blob" and mode in {"100644","100755"} and digest(blob,40)
             and length.isdecimal() and path not in leaves, "TREE_LEAF")
        leaves[path] = {"mode":mode,"git_blob":blob,"bytes":int(length)}
        need(len(leaves) <= ROW_CAP, "TREE_ROW_BOUND")
    need(I.hierarchy_hash(leaves) == selected["tree"], "WHOLE_REHASHED_TREE")
    return leaves

def logical_tree(leaves):
    return {p:{"mode":r["mode"],"git_blob":r["git_blob"]} for p,r in leaves.items()}

def exact_additions(before, after, rows):
    expected = {r["path"]:{"mode":r["mode"],"git_blob":r["blob"],"bytes":r["bytes"]} for r in rows}
    need(len(expected) == len(rows) and not (set(before) & set(expected)), "ADDITION_COLLISION")
    need(set(after) - set(before) == set(expected) and not (set(before)-set(after)), "COMPLETE_ADDITION_DOMAIN")
    need(all(after[p] == row for p,row in before.items()), "EXISTING_LEAF_CHANGED")
    need(all(after[p] == row for p,row in expected.items()), "ADDITION_IDENTITY")
    return {"added":len(rows),"modified":0,"deleted":0,
            "base_files":len(before),"target_files":len(after)}

def alias_identity(row):
    value = row["identity"]
    mode = row.get("mode",value.get("mode"))
    need(mode in {"100644","100755"} and digest(value.get("git_blob"),40)
         and type(value.get("bytes")) is int and 0 <= value["bytes"] <= FILE_CAP, "ALIAS_IDENTITY")
    need(value.get("mode",mode) == mode and value.get("type","blob") == "blob" and
         (value.get("sha256") is None or digest(value["sha256"],64)), "ALIAS_TYPE")
    return mode, value

def verify_aliases(table, base, target, read_blob, stage_name):
    seen, checked = set(), []
    for kind in ("retained_predecessor_aliases","within_attachment_aliases","opaque_content_aliases"):
        for row in table.get(kind,[]):
            if row.get("stage", table["stages"][-1]["name"]) != stage_name:
                continue
            original, dest = safe_path(row["original_path"]), safe_path(row["canonical_path"])
            selector = (kind,row.get("stage"),original)
            need(selector not in seen, "DUPLICATE_ALIAS"); seen.add(selector)
            mode, value = alias_identity(row)
            expected = {"mode":mode,"git_blob":value["git_blob"],"bytes":value["bytes"]}
            need(target.get(dest) == expected, "ALIAS_TARGET")
            if kind in {"retained_predecessor_aliases","opaque_content_aliases"}:
                need(base.get(dest) == expected, "RETAINED_ALIAS_NOT_BASE")
            else:
                need(dest in {r["path"] for r in table["new_files"]}, "INTERNAL_ALIAS_NOT_ADDITION")
            if value.get("sha256") is not None:
                need(identity(read_blob(value["git_blob"],value["bytes"])) ==
                     {k:value[k] for k in ("bytes","sha256","git_blob")}, "ALIAS_WHOLE_SHA")
            record = {"kind":kind,"original_path":original,"canonical_path":dest,
                      "mode":mode,"identity":value}
            if kind == "opaque_content_aliases":
                record["logical_subject_path"] = safe_path(row["logical_subject_path"])
                need(digest(row["source_snapshot"],40) and isinstance(row["qualification"],str)
                     and row["qualification"].strip(), "OPAQUE_ALIAS_PROVENANCE")
                record["source_snapshot"] = row["source_snapshot"]
                record["qualification"] = row["qualification"]
            checked.append(record)
    for row in table.get("inline_originals",[]):
        if row.get("stage", table["stages"][-1]["name"]) != stage_name:
            continue
        original = safe_path(row["original_path"])
        need(("inline",original) not in seen, "DUPLICATE_INLINE"); seen.add(("inline",original))
        mode, value = alias_identity(row)
        need(isinstance(row["complete_utf8"],str), "INLINE_BODY")
        body = row["complete_utf8"].encode("utf-8")
        need(identity(body) == {k:value[k] for k in ("bytes","sha256","git_blob")}, "INLINE_WHOLE_IDENTITY")
        checked.append({"kind":"inline_original","original_path":original,"mode":mode,
                        "identity":value,"complete_utf8":row["complete_utf8"]})
    return checked

def verify_stages(I, E, repo, profile, table, base, read_blob):
    current, offset, proofs, aliases = base, 0, [], []
    need(len(base) == table["counts"]["base_files"], "ACTUAL_BASE_COUNT")
    for stage in table["stages"]:
        after = size_tree(I,E,repo,{"commit":stage["after_commit"],"tree":stage["after_tree"]})
        rows = table["new_files"][offset:offset+stage["added"]]
        delta = exact_additions(current,after,rows)
        for row in rows:
            if "sha256" in row:
                need(identity(read_blob(row["blob"],row["bytes"])) ==
                     {"bytes":row["bytes"],"sha256":row["sha256"],"git_blob":row["blob"]},
                     "KNOWN_ADDITION_WHOLE_SHA")
        aliases.extend(verify_aliases(table,current,after,read_blob,stage["name"]))
        proofs.append({"stage":stage,"delta":delta,"complete_tree_rehashed":True,
                       "unchanged_before_leaf_tuples":len(current)})
        current, offset = after, offset+stage["added"]
    need(len(current) == table["counts"]["target_files"], "ACTUAL_TARGET_COUNT")
    need(len(aliases) == sum(len(table.get(k,[])) for k in
         ("retained_predecessor_aliases","within_attachment_aliases","inline_originals","opaque_content_aliases")),
         "COMPLETE_ALIAS_STAGE_DOMAIN")
    return current, proofs, aliases


def physical_adoptions(I, root, profile):
    proofs = profile["stage_proofs"]
    need(len(proofs) == len(profile["stages"]), "PHYSICAL_ADOPTION_DOMAIN")
    out = []
    for stage, proof in zip(profile["stages"],proofs):
        need(proof["stage"] == stage["name"], "PHYSICAL_ADOPTION_ORDER")
        raw = read_file(root / safe_path(proof["adoption_file"]),4*1024*1024)
        authenticate(raw,proof["adoption"],"genuine physical adoption")
        doc = I.parsed(raw)
        need(source_tuple(doc["candidate"]) == {"commit":stage["after_commit"],"tree":stage["after_tree"]}
             and doc["source"] == proof["source"] and doc["actual"] == proof["actual"],
             "PHYSICAL_ADOPTION_EXACT_JOIN")
        out.append({"stage":stage["name"],"source":pin(proof["source"]),
                    "actual":pin(proof["actual"]),"Root_adoption":pin(proof["adoption"])})
    return out

def input_producer_adoption(I, root, profile):
    if profile["input_kind"] != "post14d":
        need(profile.get("input_producer") is None, "APPEND_PRODUCER_IS_CURRENT_SELF")
        return None
    selected = profile["input_producer"]
    need(selected["predicate_library"] == LIBRARIES["integrate_post14d.py"],
         "LITERAL_INPUT_PREDICATE_LIBRARY")
    raw = read_file(root / safe_path(selected["adoption_file"]),1048576)
    authenticate(raw,selected["Root_source_adoption"],"genuine exact-five producer source adoption")
    doc = I.parsed(raw)
    need(doc["schema"] == "p196.post14d-exact-five-preexisting-owners-source-adoption.v1"
         and doc["status"] == "ACCEPTED_EXACT_FIVE_PREEXISTING_OWNERS_SOURCE"
         and doc["source"] == selected["source"]
         and doc["independent_review"] == selected["independent_review"]
         and doc["current_operative"]["helper"] == pin(selected["program"])["git_blob"]
         and doc["current_operative"]["tests"] == pin(selected["tests"])["git_blob"]
         and type(selected["required_python_cases"]) is int
         and selected["required_python_cases"] == 18
         and doc["current_operative"]["required_python_cases"] == selected["required_python_cases"]
         and all(doc[k] is None for k in ("actual_python","actual_integration",
             "actual_canonical_gates","actual_native","actual_activation")),
         "EXACT_FIVE_PRODUCER_SOURCE_JOIN")
    return {"program":selected["program"],"tests":selected["tests"],
            "required_python_cases":selected["required_python_cases"],
            "source":selected["source"],"independent_review":selected["independent_review"],
            "Root_source_adoption":selected["Root_source_adoption"],
            "predicate_library":selected["predicate_library"],
            "qualification":"Exact adopted production source only; complete successful input and its separate genuine Root DATA admission remain required."}

def verify_input_plan(I, plan, selected, after_pin):
    need(plan["base_commit"] == selected["commit"] and plan["base_tree"] == selected["tree"]
         and plan["ordered_parents"] == [selected["commit"]]
         and plan["actual_commit"] is None and plan["actual_tree_created"] is False,
         "INPUT_PLAN_SOURCE_SCOPE")
    directories = plan["directories"]
    expected_domain = [("docs/history","physical_migration.json"),("docs","history"),("","docs")]
    need(len(directories) == 3, "INPUT_PLAN_DIRECTORY_DOMAIN")
    previous_before, child = None, after_pin["git_blob"]
    for row, (directory,name) in zip(directories,expected_domain):
        need(row["directory"] == directory and row["changed_name"] == name
             and I.tree_hash(row["before"]) == row["before_tree"]
             and I.tree_hash(row["after"]) == row["after_tree"], "INPUT_PLAN_TYPED_TREE")
        selected_rows = [r for r in row["before"] if r["path"] == name]
        need(len(selected_rows) == 1, "INPUT_PLAN_CHILD")
        selected_row = selected_rows[0]
        if previous_before is None:
            need(selected_row["mode"] == "100644" and selected_row["type"] == "blob"
                 and selected_row["sha"] == plan["operation"]["before"]["git_blob"], "INPUT_PLAN_OLD_MAP")
        else:
            need(selected_row["mode"] == "040000" and selected_row["type"] == "tree"
                 and selected_row["sha"] == previous_before, "INPUT_PLAN_BEFORE_CHAIN")
        need(row["after"] == [dict(r,sha=child) if r["path"] == name else dict(r) for r in row["before"]],
             "INPUT_PLAN_LITERAL_BOUNDARIES")
        previous_before, child = row["before_tree"], row["after_tree"]
    need(previous_before == selected["tree"] and child == plan["tree"], "INPUT_PLAN_ROOTS")
    return child

def input_custody(I, E, L, folder, profile, profile_pin, binding_raw, adoption_raw, self_pin):
    binding = I.parsed(binding_raw)
    need(binding.get("schema") == "p196.ledger-append.input-binding.v1"
         and binding.get("status") == "ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT",
         "MISSING_GENUINE_SUCCESSFUL_INPUT")
    need(binding["profile"] == profile_pin and binding["input_kind"] == profile["input_kind"]
         and binding["source_base"] == profile["source_base"]
         and binding["source_target"] == profile["source_target"]
         and binding["execution_authority"] is None, "INPUT_BINDING_SCOPE")
    files = binding["source_input_files"]
    expected = POST14D_FILES if profile["input_kind"] == "post14d" else APPEND_FILES
    need(isinstance(files,dict) and set(files) == expected, "COMPLETE_INPUT_OUTPUT_DOMAIN")
    for value in files.values():
        pin(value)
    authenticate(adoption_raw,binding["Root_DATA_adoption"],"genuine successful input DATA adoption")
    adoption = I.parsed(adoption_raw)
    need(adoption.get("schema") == "p196.Root-ledger-input-DATA.v1"
         and adoption.get("status") == "ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and adoption.get("author") == "/root", "ROOT_DATA_RECORD_SCOPE")
    need(adoption["input_kind"] == profile["input_kind"]
         and adoption["source_target"] == profile["source_base"]
         and adoption["source_input_files"] == files
         and type(adoption["actual_source_process_exit"]) is int
         and adoption["actual_source_process_exit"] == 0
         and adoption["actual_source_process_complete"] is True
         and adoption["native_acceptance"] is None, "ROOT_DATA_COMPLETE_INPUT_JOIN")
    need(folder.is_dir() and not folder.is_symlink()
         and not (folder/"failure.json").exists(), "SUCCESSFUL_INPUT_FOLDER")
    selected = {}
    map_name = "integrated.manifest.json" if profile["input_kind"] == "post14d" else "appended.manifest.json"
    before_name = "fixed14d.manifest.json" if profile["input_kind"] == "post14d" else "input.manifest.json"
    patch_name = "integration.patches.json" if profile["input_kind"] == "post14d" else "append.patches.json"
    report_name = "integration-report.json" if profile["input_kind"] == "post14d" else "append-report.json"
    for name in sorted(expected):
        raw = read_file(folder/name)
        authenticate(raw,files[name],"whole original output/"+name)
        if name in {map_name,before_name,patch_name,report_name,"terminal.json","candidate-plan.json"}:
            selected[name] = raw
    before, after = selected[before_name], selected[map_name]
    need(binding["current_successful_input"] == files[map_name]
         and adoption["current_successful_input"] == files[map_name], "ACTUAL_MAP_BINDING")
    terminal, report, patches, plan = (I.parsed(selected[n]) for n in
                                      ("terminal.json",report_name,patch_name,"candidate-plan.json"))
    need(terminal["status"] == "SUCCESS" and terminal["native_commands"] == 0
         and terminal["refs_changed"] is False, "ACTUAL_SUCCESS_TERMINAL")
    need(terminal["outputs"] == {n:p for n,p in files.items() if n != "terminal.json"},
         "ACTUAL_TERMINAL_COMPLETE_OUTPUTS")
    need(report["before"] == files[before_name] and report["after"] == files[map_name]
         and report["whole_manifest_inverse"] is True
         and report["historical_approval_records"] == 227
         and report["unchanged_preservation_receipt"] == RECEIPT_PIN
         and report["repository_mutated"] is False and report["git_objects_created"] is False
         and report["refs_changed"] is False and report["native_commands"] == 0
         and report["actual_candidate"] is None, "ACTUAL_SOURCE_REPORT_SCOPE")
    need(report["output_identities_before_report"] ==
         {n:p for n,p in files.items() if n not in {report_name,"terminal.json"}},
         "ACTUAL_REPORT_COMPLETE_OUTPUTS")
    need(report["candidate_plan"] == files["candidate-plan.json"]
         and plan["base_commit"] == profile["source_base"]["commit"]
         and plan["base_tree"] == profile["source_base"]["tree"]
         and plan["operation"]["path"] == MANIFEST
         and plan["operation"]["action"] == "M"
         and plan["operation"]["after"] == files[map_name], "INPUT_PLAN_JOIN")
    verify_input_plan(I,plan,profile["source_base"],files[map_name])
    need(patches["before"] == files[before_name] and patches["after"] == files[map_name]
         and patches["coordinate_unit"] == "original UTF-8 bytes"
         and patches["whole_inverse"] is True, "INPUT_PATCH_METADATA")
    need(E.forward(before,patches["forward"]) == after
         and L.restore_edits(after,patches["forward"]) == before, "INPUT_WHOLE_INVERSE")
    doc = I.parsed(after)
    need(doc.get("schema_version") == 1 and doc.get("base_commit") == BASELINE
         and isinstance(doc.get(PRESERVED_KEY),dict), "GENUINE_POST14D_CONTINUATION")
    if profile["input_kind"] == "post14d":
        need(adoption["source_program"] == profile["input_producer"]["program"]
             and terminal["schema"] == "p196.post14d.terminal.v1"
             and terminal["actual_export_authenticated"] is True
             and report["schema"] == "p196.post14d.integration-report.v1"
             and report["status"] == "EXACT_INTEGRATED_SOURCE_EXPORT_ONLY"
             and report["context"]["specification"] == SPEC_PIN
             and source_tuple(report["context"]["target"]) == profile["source_base"]
             and report["whole_source_pairs"] == 7
             and report["delta"] == {"added":5560,"modified":7,"deleted":0}
             and doc[PRESERVED_KEY]["source_context"] == report["context"], "FIXED_POST14D_INPUT")
    else:
        need(adoption["source_program"] == self_pin
             and terminal["schema"] == "p196.ledger-append.terminal.v1"
             and terminal["genuine_input_authenticated"] is True
             and report["schema"] == "p196.ledger-append.report.v1"
             and report["status"] == "EXACT_APPEND_EXPORT_ONLY"
             and report["helper"] == self_pin
             and report["table"] == profile["predecessor_table"]
             and report["source_target"] == profile["source_base"], "PREVIOUS_GENERIC_APPEND_INPUT")
        old_key = "accepted_intake_append_" + profile["predecessor_table"]["git_blob"]
        need(old_key in doc and doc[old_key]["table"] == profile["predecessor_table"]
             and doc[old_key]["source_target"] == profile["source_base"],
             "PREVIOUS_CONTINUATION_EXACT_JOIN")
        need(all(h["old"] == "" for h in patches["forward"]), "PREVIOUS_APPEND_ONLY")
    return after, {"binding":identity(binding_raw),"Root_DATA_adoption":identity(adoption_raw),
                   "input_kind":profile["input_kind"],"input_map":files[map_name],
                   "complete_input_files":files,"source_target":profile["source_base"],
                   "input_whole_inverse":True,"input_candidate_tree":plan["tree"],
                   "original_gate_or_native_credit_transferred":False}

def append_document(I, E, L, repo, original, baseline, base, target, profile, table, context, physical):
    text, doc, locations, arrays, close = E.parse_manifest(original)
    key = profile["continuation_key"]
    need(doc["schema_version"] == 1 and doc["base_commit"] == BASELINE
         and isinstance(doc.get(PRESERVED_KEY),dict) and key not in doc, "APPEND_BASE_OR_REPEATED_KEY")
    migration = L.PhysicalMigration(repo,doc)
    E.logical_current_check(migration,logical_tree(baseline),logical_tree(base))
    exact_additions(base,target,table["new_files"])
    baseline_destinations = {migration.resolve(p) for p in baseline}
    for row in table["new_files"]:
        path = row["path"]
        need(path not in baseline and path not in baseline_destinations
             and path not in migration.moves and path not in migration._old_for_new
             and path not in migration.edits and path not in migration.new_files,
             "NEW_LEDGER_OWNER_COLLISION")
    continuation = {"schema":"p196.ledger-append.accepted-table-continuation.v1",
        "status":"EXACT_SOURCE_EXPORT_CURRENT_GATES_PENDING",
        "input_map":identity(original),"table":profile["table"],
        "source_base":profile["source_base"],"source_target":profile["source_target"],
        "stages":table["stages"],"counts":table["counts"],
        "input_custody":context,"physical_adoptions":physical,
        "source_contract":profile["source_contract"],
        "baseline_commit":BASELINE,"whole_inverse_rule":"Delete the two recorded insertions; literal physical_migration.restore_edits.",
        "all_previous_bytes_and_227_approvals_literal":True,
        "opaque_body_qualification":"Git blob/mode/size only unless the selected table supplies a SHA256.",
        "native_acceptance":None,"canonical_gate_result":None}
    spans = E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],
                            {},set(),table["new_files"])
    need(len(spans) == 1, "ONE_ARRAY_APPEND")
    start, end, body, role = spans[0]
    need(not text[start:end].strip() and body.endswith("\n  "), "ONLY_ARRAY_WHITESPACE_TAIL")
    # Reuse the exact reviewed serializer while retaining every old whitespace byte.
    insertion = (start,start,body[:-3],role)
    top = ",\n  " + json.dumps(key) + ": " + \
          json.dumps(continuation,ensure_ascii=False,indent=2,allow_nan=False).replace("\n","\n  ") + "\n"
    patches = E.byte_patches(original,text,[insertion,(close,close,top,"top-level/"+key)])
    need(len(patches) == 2 and all(h["old"] == "" for h in patches), "ONLY_TWO_INSERTIONS")
    after = E.forward(original,patches)
    need(len(after) <= FILE_CAP and L.restore_edits(after,patches) == original, "WHOLE_APPEND_INVERSE")
    newer = I.parsed(after)
    need(set(newer) == set(doc) | {key}, "TOP_LEVEL_KEY_DOMAIN")
    for name, value in doc.items():
        if name != "new_files":
            need(newer[name] == value, "OLD_TOP_LEVEL_LITERAL")
    need(newer["new_files"] == doc["new_files"] + table["new_files"], "EXACT_ROW_APPEND_AND_ORDER")
    E.logical_current_check(L.PhysicalMigration(repo,newer),logical_tree(baseline),logical_tree(target))
    accounting = {"schema":"p196.ledger-append.row-accounting.v1","table":profile["table"],
        "source_base":profile["source_base"],"source_target":profile["source_target"],
        "previous_rows":{n:len(doc[n]) for n in ("moves","edits","new_files")},
        "current_rows":{n:len(newer[n]) for n in ("moves","edits","new_files")},
        "added_rows":table["new_files"],"unmodified_previous_rows":True,
        "whole_old_bytes_retained":True,"continuation_key":key}
    return after, patches, accounting

def candidate_plan(I, E, repo, selected, target, after_pin):
    original = E.git_read(repo,["cat-file","blob",target[MANIFEST]["git_blob"]],FILE_CAP)
    old_pin = identity(original)
    need(old_pin["git_blob"] == target[MANIFEST]["git_blob"]
         and old_pin["bytes"] == target[MANIFEST]["bytes"]
         and target[MANIFEST]["mode"] == "100644", "TARGET_ORIGINAL_LEDGER")
    child, directories = after_pin["git_blob"], []
    for directory, name in (("docs/history","physical_migration.json"),("docs","history"),("","docs")):
        ref = selected["commit"] + (":" + directory if directory else "")
        rows = I.tree_rows(E.git_read(repo,["ls-tree","-z",ref],TREE_CAP))
        before_tree = E.git_read(repo,["rev-parse",ref if directory else selected["commit"]+"^{tree}"],128).strip().decode("ascii")
        need(I.tree_hash(rows) == before_tree
             and sum(r["path"] == name for r in rows) == 1, "TARGET_DIRECTORY_EXACT")
        if directory == "docs/history":
            need(next(r for r in rows if r["path"] == name)["sha"] == old_pin["git_blob"], "TARGET_LEDGER_CHILD")
        newer = [dict(r,sha=child) if r["path"] == name else dict(r) for r in rows]
        child = I.tree_hash(newer)
        directories.append({"directory":directory,"changed_name":name,"before_tree":before_tree,
                            "after_tree":child,"before":rows,"after":newer})
    need(directories[-1]["before_tree"] == selected["tree"], "TARGET_ROOT")
    expected = dict(target)
    expected[MANIFEST] = {"mode":"100644","git_blob":after_pin["git_blob"],"bytes":after_pin["bytes"]}
    need(I.hierarchy_hash(expected) == child, "COMPLETE_PLANNED_TREE")
    return {"schema":"p196.ledger-append.candidate-plan.v1","base_commit":selected["commit"],
        "base_tree":selected["tree"],"ordered_parents":[selected["commit"]],
        "tree":child,"directories":directories,"operation":{"action":"M","path":MANIFEST,
        "mode":"100644","before":old_pin,"after":after_pin},"actual_commit":None,
        "actual_tree_created":False,"authority":None,"native_acceptance":None,
        "canonical_gate_result":None}

def emit(I, out, name, data):
    need(name in ALLOWED and name not in STATE["outputs"] and len(STATE["outputs"]) < 9, "OUTPUT_DOMAIN")
    need(len(data) <= FILE_CAP and sum(x["bytes"] for x in STATE["outputs"].values()) + len(data) <= TOTAL_CAP,
         "OUTPUT_BYTES")
    path = out/name
    with path.open("xb") as f:
        need(f.write(data) == len(data), "SHORT_OUTPUT")
        f.flush()
        os.fsync(f.fileno())
    expected = identity(data)
    need(identity(read_file(path)) == expected, "OUTPUT_READBACK")
    STATE["outputs"][name] = expected
    return expected

def run(args):
    sys.dont_write_bytecode = True
    root = Path(args.inputs).resolve(strict=True)
    I, E, L = load_libraries(root)
    I.install_limits()
    repo = Path(args.repo).resolve(strict=True)
    out = Path(args.out)
    need(repo.is_dir() and out.parent.resolve(strict=True).is_dir()
         and not out.exists() and not out.is_symlink()
         and not out.resolve().is_relative_to(repo), "FRESH_EXTERNAL_OUTPUT")
    out.mkdir(mode=0o700); STATE["out"] = str(out)
    self_pin = identity(read_file(Path(__file__)))
    profile_raw, binding_raw = read_file(args.profile,1048576), read_file(args.binding,1048576)
    need(digest(args.profile_sha256,64) and hashlib.sha256(profile_raw).hexdigest() == args.profile_sha256,
         "SELECTED_PROFILE_WHOLE_SHA")
    need(digest(args.binding_sha256,64) and hashlib.sha256(binding_raw).hexdigest() == args.binding_sha256,
         "SELECTED_BINDING_WHOLE_SHA")
    profile, profile_pin = I.parsed(profile_raw), identity(profile_raw)
    table = selected_table(I,profile,read_file(args.table,32*1024*1024))
    need(profile["literal_inputs"]["helper"] == LIBRARIES["integrate_post14d.py"]
         and profile["literal_inputs"]["exporter"] == LIBRARIES["repair_physical_ledger.py"]
         and profile["literal_inputs"]["loader"] == LIBRARIES["physical_migration.py"]
         and profile["literal_inputs"]["spec"] == SPEC_PIN
         and profile["literal_inputs"]["preservation_receipt"] == RECEIPT_PIN
         and profile["literal_inputs"]["preservation_audit"] == AUDIT_PIN, "LITERAL_PREDECESSOR_PROGRAMS")
    contract_raw = read_file(root/"source-contract.json",1048576)
    authenticate(contract_raw,profile["source_contract"],"literal append contract")
    need(I.parsed(contract_raw)["current_bounds"] == LIMITS, "LITERAL_CONTRACT_BOUNDS")
    physical = physical_adoptions(I,root,profile)
    producer = input_producer_adoption(I,root,profile)
    STATE["stage"] = "authenticate-successful-input"
    before, context = input_custody(I,E,L,Path(args.data).resolve(strict=True),profile,profile_pin,
                                   binding_raw,read_file(args.input_adoption,4*1024*1024),self_pin)
    context["input_producer_source_adoption"] = producer
    STATE["genuine_input_authenticated"] = True
    STATE["stage"] = "complete-fixed-trees"
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii") ==
         profile["source_target"]["commit"], "FIXED_TARGET_CHECKOUT")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]), "DIRTY_CHECKOUT")
    baseline = size_tree(I,E,repo,profile["baseline"])
    base = size_tree(I,E,repo,profile["source_base"])
    def read_blob(sha, length):
        need(digest(sha,40) and type(length) is int and 0 <= length <= FILE_CAP, "BLOB_BOUND")
        raw = E.git_read(repo,["cat-file","blob",sha],length)
        need(len(raw) == length and identity(raw)["git_blob"] == sha, "GIT_OBJECT_BYTES")
        return raw
    input_future = dict(base)
    input_future[MANIFEST] = {"mode":"100644","git_blob":identity(before)["git_blob"],"bytes":len(before)}
    need(I.hierarchy_hash(input_future) == context["input_candidate_tree"], "WHOLE_INPUT_PLANNED_TREE")
    target, proofs, aliases = verify_stages(I,E,repo,profile,table,base,read_blob)
    for path, expected in ((PRESERVATION,RECEIPT_PIN),("tools/physical_migration.py",LIBRARIES["physical_migration.py"]),
                           ("tools/audit_preservation.py",AUDIT_PIN)):
        tuple_expected = {"mode":"100644","git_blob":expected["git_blob"],"bytes":expected["bytes"]}
        need(base.get(path) == tuple_expected and target.get(path) == tuple_expected, "LITERAL_ACTIVE_SUPPORT")
        authenticate(read_file(E.repository_file(repo,path)),expected,path)
    need(len(I.parsed(read_file(E.repository_file(repo,PRESERVATION)))["changes"]) == 227,
         "EXACT_227_APPROVAL_RECORDS")
    STATE["stage"] = "insertion-only-ledger-append"
    after, patches, accounting = append_document(I,E,L,repo,before,baseline,base,target,
                                                 profile,table,context,physical)
    emit(I,out,"input.manifest.json",before)
    after_pin = emit(I,out,"appended.manifest.json",after)
    emit(I,out,"append.patches.json",I.encoded({"schema":"p196.ledger-append.whole-correspondence.v1",
         "before":identity(before),"after":after_pin,"coordinate_unit":"original UTF-8 bytes",
         "forward":patches,"whole_inverse":True,"all_other_bytes_literal":True,
         "profile":profile_pin,"table":profile["table"]}))
    emit(I,out,"row-accounting.json",I.encoded(accounting))
    emit(I,out,"tree-proof.json",I.encoded({"schema":"p196.ledger-append.complete-tree-proof.v1",
         "baseline":profile["baseline"],"source_base":profile["source_base"],
         "source_target":profile["source_target"],"stages":proofs,"aliases":aliases,
         "all_before_and_after_leaf_domains_checked":True,"whole_trees_rehashed":True,
         "actual_target_files":len(target),"native_acceptance":None}))
    plan = candidate_plan(I,E,repo,profile["source_target"],target,after_pin)
    plan_pin = emit(I,out,"candidate-plan.json",I.encoded(plan))
    authenticate(read_file(E.repository_file(repo,PRESERVATION)),RECEIPT_PIN,"final whole227 receipt")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]), "CHECKOUT_CHANGED")
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii") ==
         profile["source_target"]["commit"], "HEAD_CHANGED")
    report = {"schema":"p196.ledger-append.report.v1","status":"EXACT_APPEND_EXPORT_ONLY",
        "helper":self_pin,"profile":profile_pin,"table":profile["table"],"source_base":profile["source_base"],
        "source_target":profile["source_target"],"input_custody":context,"physical_adoptions":physical,
        "before":identity(before),"after":after_pin,"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":True,"historical_approval_records":227,
        "unchanged_preservation_receipt":RECEIPT_PIN,"append_counts":table["counts"],
        "continuation_key":profile["continuation_key"],"candidate_plan":plan_pin,
        "output_identities_before_report":dict(STATE["outputs"]),"repository_mutated":False,
        "git_objects_created":False,"refs_changed":False,"native_commands":0,"actual_candidate":None,
        "current_Python_tests":None,"physical_migration_validate":None,"audit_preservation":None,
        "canonical_generation":None,"native_acceptance":None}
    emit(I,out,"append-report.json",I.encoded(report))
    STATE["stage"] = "complete"
    emit(I,out,"terminal.json",I.encoded({"schema":"p196.ledger-append.terminal.v1","status":"SUCCESS",
         "outputs":dict(STATE["outputs"]),"genuine_input_authenticated":True,
         "execution_scope":"read-only exact ledger append preparation","native_commands":0,"refs_changed":False}))
    print(json.dumps({"status":report["status"],"manifest_after":after_pin,"candidate_tree":plan["tree"],
                      "current_native":None},sort_keys=True))
    return 0

def main():
    parser = argparse.ArgumentParser()
    for name in ("repo","inputs","table","profile","profile-sha256","binding","binding-sha256",
                 "data","input-adoption","out"):
        parser.add_argument("--"+name,required=True)
    args = parser.parse_args()
    try:
        return run(args)
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL,0)
        failure = {"schema":"p196.ledger-append.failure.v1","status":"FAILED",
            "stage":STATE["stage"],"exception_type":type(exc).__name__,
            "message":str(exc)[:1024],"outputs_completed":dict(STATE["outputs"]),
            "genuine_input_authenticated":STATE["genuine_input_authenticated"],
            "repository_mutated":False,"git_objects_created":False,"refs_changed":False,
            "native_commands":0,"current_acceptance":None}
        if "out" in STATE:
            try:
                class JSON:
                    @staticmethod
                    def encoded(value):
                        return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
                emit(JSON,Path(STATE["out"]),"failure.json",JSON.encoded(failure))
            except BaseException:
                pass
        print(json.dumps(failure,sort_keys=True))
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)

if __name__ == "__main__":
    raise SystemExit(main())
