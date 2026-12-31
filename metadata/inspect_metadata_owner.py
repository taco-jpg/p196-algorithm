#!/usr/bin/env python3
"""Inspect one exact metadata owner in authenticated successful ledger DATA.

Read-only Git objects and input files only. No fetch, archive acquisition,
repository write, native verification, owner admission, or ref update.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import sys
import types

APPEND_PIN = {"bytes":43045,"sha256":"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321","git_blob":"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949"}
DATA_PIN = {"bytes":8329,"sha256":"aae18198702014563c4ccae686384f5229dc45118b54cbecf61a3ce9de5be352","git_blob":"5842688cdf279514f3e40929baadfb396b16adce"}
LEDGER_PIN = {"bytes":83442843,"sha256":"b96787c1f3977f193afb3ea77900497e58a519b445aee24bb09a58762427fd36","git_blob":"0cfd54f7fedabf4a2523cf001217f17bcd602a20"}
BEFORE_PIN = {"bytes":117096,"sha256":"02d8e16916bbe5fc761dd7e0a81c1be67bd8436ba3c1a262a969c6049e6dddcc","git_blob":"d52e7ac7e72ec2556f977a9b32e7c9e819d1a163"}
SOURCE = {"commit":"09c8a77d746ae3e26f4dce9f037e76930324c4af","tree":"64de60d1218e6994aba295a499e03fdf796904b0"}
BASELINE = {"commit":"517b895d18591aaa1fb7730d1e016de89cc23153","tree":"b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"}
SUBJECT = "docs/audit/documentation_language_exceptions.json"
OUTPUT_CAP = 16777216

PATH_SCHEMA = "p196.metadata-owner.path-witnesses.v1"
PATH_PACKET_CAP = 4194304
PATH_PROVIDER_CAP = 1048576
PATH_DEPTH_CAP = 64
PATH_ENTRY_CAP = 32768
PATH_NAME_CAP = 4096
STATE = {"stage":"start","owner_admission":None,"native_acceptance":None,
         "repository_mutated":False,"git_objects_created":False,"refs_changed":False}

def need(value, label):
    if not value:
        raise ValueError(label)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def encode(value):
    return (json.dumps(value,ensure_ascii=True,indent=2,allow_nan=False)+"\n").encode("ascii")

def load_append(root):
    path = root / "append_accepted_ledger.py"
    need(path.is_file() and not path.is_symlink() and path.stat().st_size == APPEND_PIN["bytes"]
         and path.stat().st_nlink == 1, "EXACT_APPEND_LIBRARY_FILE")
    raw = path.read_bytes()
    need(pin(raw) == APPEND_PIN, "EXACT_APPEND_LIBRARY_IDENTITY")
    module = types.ModuleType("_p196_metadata_owner_append")
    module.__file__ = str(path)
    sys.modules[module.__name__] = module
    exec(compile(raw,str(path),"exec"),module.__dict__)
    return module

def path_json(raw, cap, label):
    """Decode a complete bounded provider without duplicate keys or nonfinite numbers."""
    need(isinstance(raw,str), label+"_UTF8")
    need(len(raw.encode("utf-8",errors="strict")) <= cap, label+"_BOUND")
    def unique(pairs):
        result = {}
        for key,value in pairs:
            need(key not in result,label+"_DUPLICATE_KEY")
            result[key] = value
        return result
    def finite(value):
        raise ValueError(label+"_NONFINITE_NUMBER")
    value = json.loads(raw,object_pairs_hook=unique,parse_constant=finite)
    need(isinstance(value,dict),label+"_OBJECT")
    return value

def path_parts(path):
    need(isinstance(path,str) and 0 < len(path.encode("utf-8",errors="strict")) <= PATH_NAME_CAP,
         "PATH_WITNESS_PATH_BOUND")
    parts = path.split("/")
    need(len(parts) <= PATH_DEPTH_CAP and all(x not in {"",".",".."} and "\0" not in x for x in parts),
         "PATH_WITNESS_SAFE_PATH")
    return parts

def path_digest(value):
    return isinstance(value,str) and len(value) == 40 and all(c in "0123456789abcdef" for c in value)

def immediate_tree(raw, expected):
    """Authenticate every immediate entry against the fixed raw Git tree identity.

    Git tree hashes bind mode/name/object, not API size metadata. Selected blob
    sizes are additionally checked against whole current/baseline bytes below.
    """
    provider = path_json(raw,PATH_PROVIDER_CAP,"PATH_TREE_PROVIDER")
    need(provider.get("sha") == expected and path_digest(expected),"PATH_TREE_IDENTITY")
    need(provider.get("truncated") is False and isinstance(provider.get("tree"),list),
         "PATH_TREE_COMPLETE_PROVIDER")
    rows = provider["tree"]
    need(len(rows) <= PATH_ENTRY_CAP,"PATH_TREE_ENTRY_BOUND")
    entries = {}
    modes = {"040000":"tree","100644":"blob","100755":"blob","120000":"blob","160000":"commit"}
    for row in rows:
        need(isinstance(row,dict),"PATH_TREE_ENTRY_OBJECT")
        name = row.get("path")
        need(isinstance(name,str) and name not in {"",".",".."} and "/" not in name and "\0" not in name
             and len(name.encode("utf-8",errors="strict")) <= PATH_NAME_CAP
             and name not in entries,"PATH_TREE_IMMEDIATE_NAME")
        mode,kind,sha = row.get("mode"),row.get("type"),row.get("sha")
        need(mode in modes and kind == modes[mode] and path_digest(sha),"PATH_TREE_ENTRY_IDENTITY")
        if kind == "blob":
            need(type(row.get("size")) is int and 0 <= row["size"] <= 9223372036854775807,
                 "PATH_TREE_BLOB_SIZE")
        entries[name] = row
    ordered = sorted(entries.values(),key=lambda r:(r["path"]+("/" if r["type"]=="tree" else "")).encode("utf-8"))
    raw_tree = b"".join((("40000" if r["mode"]=="040000" else r["mode"])+" ").encode("ascii")
                        +r["path"].encode("utf-8")+b"\0"+bytes.fromhex(r["sha"]) for r in ordered)
    actual = hashlib.sha1(b"tree "+str(len(raw_tree)).encode("ascii")+b"\0"+raw_tree).hexdigest()
    need(actual == expected,"PATH_TREE_RAW_REHASH")
    return entries,{"git_tree":actual,"raw_tree_bytes":len(raw_tree),"entries":len(rows),
                    "complete_provider":pin(raw.encode("utf-8"))}

def path_membership(witness, binding, path, expected_leaf=None):
    """Return only one proven membership/absence, never an inferred missing witness."""
    need(isinstance(witness,dict) and set(witness) ==
         {"binding","path","commit_provider_utf8","directories"},"PATH_WITNESS_FIELDS")
    need(witness["binding"] == binding and witness["path"] == path,"PATH_WITNESS_BINDING")
    parts = path_parts(path)
    commit = path_json(witness["commit_provider_utf8"],PATH_PROVIDER_CAP,"PATH_COMMIT_PROVIDER")
    need(commit.get("sha") == binding["commit"] and isinstance(commit.get("tree"),dict)
         and commit["tree"].get("sha") == binding["tree"]
         and path_digest(binding["commit"]) and path_digest(binding["tree"]),
         "PATH_FIXED_COMMIT_ROOT")
    directories = witness["directories"]
    need(isinstance(directories,list) and 1 <= len(directories) <= len(parts),
         "PATH_WITNESS_DIRECTORY_COUNT")
    expected_tree, prefix, observed = binding["tree"], "", []
    for depth,component in enumerate(parts):
        need(depth < len(directories),"PATH_WITNESS_MISSING_STEP")
        step = directories[depth]
        need(isinstance(step,dict) and set(step) == {"path","provider_utf8"}
             and step["path"] == prefix,"PATH_WITNESS_ORDERED_STEP")
        entries,receipt = immediate_tree(step["provider_utf8"],expected_tree)
        observed.append({"path":prefix,**receipt})
        row = entries.get(component)
        at_leaf = depth == len(parts)-1
        if row is None or (not at_leaf and row["type"] != "tree"):
            need(depth+1 == len(directories),"PATH_WITNESS_EXTRANEOUS_AFTER_ABSENCE")
            need(expected_leaf is None,"PATH_REQUIRED_LEAF_ABSENT")
            return {},{"binding":binding,"path":path,"present":False,
                       "absence_at":"/".join(parts[:depth+1]),
                       "absence_reason":"missing-entry" if row is None else "non-directory-prefix",
                       "blocking_entry":row,
                       "commit_provider":pin(witness["commit_provider_utf8"].encode("utf-8")),
                       "directories":observed,"scope":"one exact path, not a whole-tree inventory"}
        if at_leaf:
            need(depth+1 == len(directories),"PATH_WITNESS_EXTRANEOUS_AFTER_LEAF")
            need(row["type"] == "blob" and row["mode"] == "100644","PATH_METADATA_REGULAR_MODE")
            leaf = {"mode":row["mode"],"git_blob":row["sha"],"bytes":row["size"]}
            if expected_leaf is not None:
                need(leaf == expected_leaf,"PATH_REQUIRED_LEAF_IDENTITY")
            return {path:leaf},{"binding":binding,"path":path,"present":True,"leaf":leaf,
                                "commit_provider":pin(witness["commit_provider_utf8"].encode("utf-8")),
                                "directories":observed,
                                "size_authentication":"requires the literal whole-body owner check",
                                "scope":"one exact path, not a whole-tree inventory"}
        expected_tree = row["sha"]
        prefix = "/".join(parts[:depth+1])
    raise ValueError("PATH_WITNESS_UNREACHABLE")

def requested_paths(E, L, repo, original):
    """Resolve the baseline path with the unchanged whole-ledger migration parser.

    The caller must first authenticate original against LEDGER_PIN, as run()
    does. This function does not establish an owner or admit a composition.
    """
    text,document,locations,arrays,close = E.parse_manifest(original)
    need(document.get("schema_version") == 1 and document.get("base_commit") == BASELINE["commit"],
         "EXACT_BASELINE_LEDGER")
    need(isinstance(document.get("accepted_post14d_integration"),dict),"SUCCESSFUL_LEDGER_CONTEXT")
    migration = L.PhysicalMigration(repo,document)
    old = migration.original_path(SUBJECT)
    path_parts(old)
    return {"current":SUBJECT,"baseline":old}

def membership_maps(A, E, L, repo, original, proof_raw):
    """Validate the exact two-path packet before the literal owner_record consumes it."""
    need(isinstance(proof_raw,bytes) and len(proof_raw) <= PATH_PACKET_CAP,"PATH_PACKET_BOUND")
    A.authenticate(original,LEDGER_PIN,"whole ledger before path resolution")
    packet = path_json(proof_raw.decode("utf-8",errors="strict"),PATH_PACKET_CAP,"PATH_PACKET")
    need(set(packet) == {"schema","subject","ledger","Root_DATA_adoption","current","baseline"},
         "PATH_PACKET_FIELDS")
    need(packet["schema"] == PATH_SCHEMA and packet["subject"] == SUBJECT
         and packet["ledger"] == LEDGER_PIN and packet["Root_DATA_adoption"] == DATA_PIN,
         "PATH_PACKET_FIXED_INPUTS")
    paths = requested_paths(E,L,repo,original)
    current, current_proof = path_membership(packet["current"],SOURCE,paths["current"],
        {"mode":"100644","git_blob":BEFORE_PIN["git_blob"],"bytes":BEFORE_PIN["bytes"]})
    baseline, baseline_proof = path_membership(packet["baseline"],BASELINE,paths["baseline"])
    need(all(0 <= leaf["bytes"] <= A.FILE_CAP for leaf in baseline.values()),"PATH_BASELINE_BLOB_BOUND")
    return baseline,current,{"schema":PATH_SCHEMA,"packet":pin(proof_raw),
                             "current":current_proof,"baseline":baseline_proof,
                             "global_inventory_or_native_acceptance":None}

def owner_record(A, I, E, L, repo, original, before, baseline, current, subject=SUBJECT):
    """Return complete observed owner rows; an unowned path remains unadmitted."""
    text, document, locations, arrays, close = E.parse_manifest(original)
    need(document.get("schema_version") == 1 and document.get("base_commit") == BASELINE["commit"],
         "EXACT_BASELINE_LEDGER")
    need(isinstance(document.get("accepted_post14d_integration"),dict),
         "PRESERVED_POST14D_CONTEXT_PRESENT")
    migration = L.PhysicalMigration(repo,document)
    need(subject in current and current[subject] == {
        "mode":"100644","git_blob":pin(before)["git_blob"],"bytes":len(before)},
         "EXACT_CURRENT_SUBJECT")
    old = migration.original_path(subject)
    selected = {"moves":[],"edits":[],"new_files":[]}
    for collection in selected:
        for index,row in enumerate(document[collection]):
            target = row.get("new_path") if collection == "moves" else row.get("path")
            if collection == "edits":
                target = migration.resolve(target)
            if target != subject:
                continue
            start,end = locations[collection][index]
            complete = text[start:end].encode("utf-8")
            selected[collection].append({
                "pointer":[collection,index],"row":row,"canonical_row_identity":pin(encode(row)),
                "raw_row_identity":pin(complete),"complete_raw_row_utf8":complete.decode("utf-8"),
                "utf8_start":len(text[:start].encode("utf-8")),
                "utf8_end":len(text[:end].encode("utf-8"))})
    need(all(len(rows) <= 1 for rows in selected.values()), "UNIQUE_OWNER_COLLECTIONS")
    move = selected["moves"][0]["row"] if selected["moves"] else None
    edit = selected["edits"][0]["row"] if selected["edits"] else None
    new = selected["new_files"][0]["row"] if selected["new_files"] else None
    original_leaf = baseline.get(old)
    before_pin = pin(before)
    base_pin = None
    restored = None
    if original_leaf is not None:
        need(new is None, "BASELINE_NEW_OWNER_COLLISION")
        if move:
            need(move["old_path"] == old and move["new_path"] == subject, "EXACT_MOVE_OWNER")
        for row in (move,edit):
            if row is not None:
                need(row["old_blob"] == original_leaf["git_blob"] and
                     row["new_blob"] == before_pin["git_blob"], "OWNER_CURRENT_AND_BASELINE_BLOBS")
                for key,value in (("old_mode","100644"),("new_mode","100644"),
                                  ("new_bytes",before_pin["bytes"]),("new_sha256",before_pin["sha256"])):
                    need(key not in row or row[key] == value, "OWNER_PREIMAGE_METADATA:"+key)
        need(original_leaf["mode"] == "100644", "BASELINE_MODE_LITERAL")
        base = E.git_read(repo,["cat-file","blob",original_leaf["git_blob"]],A.FILE_CAP)
        base_pin = pin(base)
        need(base_pin["git_blob"] == original_leaf["git_blob"] and
             base_pin["bytes"] == original_leaf["bytes"], "WHOLE_BASELINE_SUBJECT_IDENTITY")
        if edit:
            restored = L.restore_edits(before,edit["content_edits"]) if "content_edits" in edit else base
            need(restored == base, "EXACT_OWNER_CONTENT_INVERSE")
        else:
            need(before == base, "UNCHANGED_BASELINE_WITHOUT_EDIT")
            restored = before
        category = "baseline"
        known = True
    elif new is not None:
        need(move is None and edit is None, "NEW_OWNER_BASELINE_COLLECTION_COLLISION")
        need(new["path"] == subject and new["blob"] == before_pin["git_blob"]
             and new["mode"] == "100644", "EXACT_NEW_OWNER_TUPLE")
        for name,value in (("bytes",before_pin["bytes"]),("sha256",before_pin["sha256"])):
            need(name not in new or new[name] == value, "NEW_OWNER_METADATA:"+name)
        category = "new_files"
        known = True
    else:
        need(move is None and edit is None, "UNOWNED_BASELINE_ROWS")
        category = "undeclared"
        known = False
    result = {
        "schema":"p196.exact-metadata-owner-inspection.v1","status":"READ_ONLY_OWNER_OBSERVATION",
        "subject":subject,"input_ledger":pin(original),"current_subject":before_pin,
        "original_path":old,"baseline_leaf":original_leaf,"baseline_payload":base_pin,
        "source":SOURCE,"baseline":BASELINE,"owner_category":category,
        "owner_established":known,"owners":selected,
        "whole_current_document_authenticated":True,
        "baseline_reconstruction_verified":restored is not None,
        "content_edits_inverse_verified":bool(edit is not None and "content_edits" in edit),
        "preserved_post14d_context":pin(encode(document["accepted_post14d_integration"])),
        "collection_lengths":{k:len(document[k]) for k in selected},
        "owner_admission":None,"metadata_composition":None,"native_acceptance":None,
        "qualification":"Observed complete source rows only. A genuine subsequent Root owner admission and exact metadata transition remain mandatory; no undeclared path is admitted."
    }
    need(len(encode(result)) <= OUTPUT_CAP, "OWNER_REPORT_BOUND")
    return result

def write_new(path, raw):
    need(len(raw) <= OUTPUT_CAP, "OUTPUT_BOUND")
    with path.open("xb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())

def run(args):
    root, repo, out = Path(args.inputs).resolve(), Path(args.repo).resolve(), Path(args.out).resolve()
    need(out != repo and repo not in out.parents, "OUTPUT_OUTSIDE_CHECKOUT")
    out.mkdir(mode=0o700,parents=False,exist_ok=False)
    try:
        STATE["stage"] = "literal-libraries"
        A = load_append(root)
        I,E,L = A.load_libraries(root)
        STATE["stage"] = "actual-DATA-and-whole-ledger"
        data_raw = A.read_file(Path(args.input_adoption),1048576)
        A.authenticate(data_raw,DATA_PIN,"genuine DATA584")
        data = I.parsed(data_raw)
        need(data.get("schema") == "p196.Root-ledger-input-DATA.v1" and
             data.get("status") == "ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
             and data.get("input_kind") == "post14d" and data.get("source_target") == SOURCE
             and data.get("actual_source_process_exit") == 0
             and data.get("actual_source_process_complete") is True
             and data.get("current_successful_input") == LEDGER_PIN
             and data["source_input_files"]["integrated.manifest.json"] == LEDGER_PIN,
             "EXACT_SUCCESSFUL_ORIGINAL_DATA")
        original = A.read_file(Path(args.ledger),A.FILE_CAP)
        A.authenticate(original,LEDGER_PIN,"complete integrated source")
        STATE["stage"] = "fixed-Git-objects"
        proof_raw = A.read_file(Path(args.path_witnesses),PATH_PACKET_CAP)
        baseline,current,path_evidence = membership_maps(A,E,L,repo,original,proof_raw)
        before = E.git_read(repo,["cat-file","blob",BEFORE_PIN["git_blob"]],BEFORE_PIN["bytes"]+1)
        A.authenticate(before,BEFORE_PIN,"whole current language manifest")
        STATE["stage"] = "complete-owner-query"
        result = owner_record(A,I,E,L,repo,original,before,baseline,current)
        result["path_membership_witnesses"] = path_evidence
        result["Root_DATA_adoption"] = DATA_PIN
        result["literal_append_helper"] = APPEND_PIN
        result["current_helper"] = pin(Path(__file__).read_bytes())
        raw = encode(result)
        write_new(out/"owner-report.json",raw)
        write_new(out/"terminal.json",encode({
            "schema":"p196.exact-metadata-owner-inspection.terminal.v1",
            "status":"SUCCESS","report":pin(raw),"owner_established":result["owner_established"],
            "owner_category":result["owner_category"],"input_ledger":LEDGER_PIN,
            "repository_mutated":False,"git_objects_created":False,
            "refs_changed":False,"owner_admission":None,"native_acceptance":None}))
        print(json.dumps({"status":"SUCCESS","report":pin(raw),
              "owner_established":result["owner_established"],"owner_admission":None},sort_keys=True))
        return 0
    except BaseException as exc:
        write_new(out/"failure.json",encode({
            "schema":"p196.exact-metadata-owner-inspection.failure.v1",
            "status":"FAILURE","stage":STATE["stage"],"exception":type(exc).__name__,
            "message":str(exc)[:8192],"repository_mutated":False,
            "refs_changed":False,"owner_admission":None,"native_acceptance":None}))
        raise

def limits():
    import resource
    for kind,value in ((resource.RLIMIT_AS,4294967296),(resource.RLIMIT_CPU,600),
                       (resource.RLIMIT_FSIZE,OUTPUT_CAP),(resource.RLIMIT_NOFILE,128)):
        resource.setrlimit(kind,(value,value))
    def expired(signum,frame):
        raise TimeoutError("OWNER_QUERY_WALL_BOUND")
    signal.signal(signal.SIGALRM,expired); signal.alarm(900)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs",required=True)
    parser.add_argument("--repo",required=True)
    parser.add_argument("--input-adoption",required=True)
    parser.add_argument("--ledger",required=True)
    parser.add_argument("--path-witnesses",required=True)
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    limits()
    return run(args)

if __name__ == "__main__":
    raise SystemExit(main())
