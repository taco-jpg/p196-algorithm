#!/usr/bin/env python3
"""Inert metadata-only five-raw completion candidate builder.

This source has not been executed. It never imports a subject or invokes a
provider, decoder, compiler, proof, runtime, old validator, or activation.
The candidate remains preparation_complete=False and execution_authorized=False.
"""
from pathlib import Path
import hashlib
import json
import os
import stat
import sys

SPEC_SHA = "684daadc2ff824237874150fcb779f651d3ca43fe8133e1bdbb8ac0e591c7cd5"
SPEC_BYTES = 5008
SOURCE_ONLY = True
SUBJECT_EXECUTION_ALLOWED = False
PROVIDER_OPERATIONS_ALLOWED = False
SPEC_NAME = "completion_specification.json"

def need(value, message):
    if not value:
        raise ValueError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def safe_relative(name):
    p = Path(name)
    need(not p.is_absolute() and p.parts and ".." not in p.parts,
         "Unsafe relative metadata path")
    return p

def regular_bytes(path, expected):
    path = Path(path).absolute()
    need(all(not p.is_symlink() for p in [path, *path.parents]),
         "Symlink input refused")
    s = path.stat()
    need(stat.S_ISREG(s.st_mode) and s.st_size == expected["bytes"],
         "Missing, nonregular, or wrong-size input: " + str(path))
    with path.open("rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
    q = pin(raw)
    need(all(q[k] == expected[k] for k in ("bytes", "sha256") if k in expected),
         "Raw identity mismatch: " + str(path))
    if "git_blob" in expected:
        need(q["git_blob"] == expected["git_blob"], "Git identity mismatch")
    return raw

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")

def parse(raw):
    return json.loads(raw.decode("utf-8"))

def write_exact(directory, name, raw):
    p = directory / safe_relative(name)
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("xb") as stream:
        stream.write(raw)

def prepare(author_directory, raw_directory, output_directory):
    spec_path = Path(__file__).absolute().with_name(SPEC_NAME)
    spec = parse(regular_bytes(spec_path, {"bytes": SPEC_BYTES, "sha256": SPEC_SHA}))
    author = Path(author_directory).absolute()
    supplied = Path(raw_directory).absolute()
    output = Path(output_directory).absolute()
    need(author != supplied and not output.exists() and not output.is_symlink(),
         "Distinct inputs and a never-existing output directory required")
    need(not output.is_relative_to(author) and not output.is_relative_to(supplied),
         "Output cannot modify either input tree")
    need(all(not p.is_symlink() for p in [author, supplied, output.parent,
                                         *author.parents, *supplied.parents, *output.parent.parents]),
         "Symlink roots refused")
    manifest_raw = regular_bytes(author / "local_delivery_manifest.json",
                                 spec["baseline_delivery_manifest"])
    delivery = parse(manifest_raw)
    rows = delivery["files"]
    names = [r["path"] for r in rows] + ["local_delivery_manifest.json"]
    need(len(names) == 287 and len(set(names)) == 287, "Exact baseline delivery")
    observed = sorted(p.relative_to(author).as_posix() for p in author.rglob("*") if p.is_file())
    need(observed == sorted(names), "Unlisted or missing baseline file")
    baseline = {"local_delivery_manifest.json": manifest_raw}
    for row in rows:
        name = safe_relative(row["path"]).as_posix()
        baseline[name] = regular_bytes(author / name, row)
    required = spec["required_raws"]
    raw_names = sorted(p.relative_to(supplied).as_posix() for p in supplied.rglob("*") if p.is_file())
    need(raw_names == sorted(r["key"] for r in required), "Exactly five supplied raw files required")
    imported = {}
    for row in required:
        name = safe_relative(row["key"]).as_posix()
        imported[name] = regular_bytes(supplied / name, row)
        imported[name].decode("utf-8")
    need(sum(map(len, imported.values())) == 21124, "Exact five raw byte total")
    old = {k[len("packet/"):]: v for k, v in baseline.items() if k.startswith("packet/")}
    need(len(old) == 102, "Exact 102-file incomplete packet")
    candidate = dict(old)
    need(all(k not in candidate for k in imported), "Never replace a retained input body")
    candidate.update(imported)
    def get(name):
        return parse(candidate[name])
    def put(name, value):
        candidate[name] = json_bytes(value)
    readiness = get("readiness_contract.json")
    need(readiness["preparation_complete"] is False and
         len(readiness["missing_required_raw_inputs"]) == 5,
         "Expected incomplete baseline readiness")
    expected_missing = {r["key"]: r for r in readiness["missing_required_raw_inputs"]}
    need(set(expected_missing) == set(imported), "Exactly the existing five gaps")
    for key, body in imported.items():
        q = pin(body)
        need(all(q[k] == expected_missing[key]["expected_pin"][k]
                 for k in ("bytes", "sha256", "git_blob")), "Original readiness pin differs")
    readiness["resolved_required_raw_inputs"] = [
        {**r, "original_missing_status": r["status"],
         "status": "EXACT_PINNED_RAW_SUPPLIED", "installed_path": r["key"],
         "supplied_pin": pin(imported[r["key"]])}
        for r in readiness["missing_required_raw_inputs"]]
    readiness["missing_required_raw_inputs"] = []
    readiness["status"] = "FIVE_EXACT_INPUTS_PRESENT_CHECKOUT_AND_REVIEW_PENDING"
    readiness["remaining_preparation_gates"] = spec["external_gates"]
    put("readiness_contract.json", readiness)

    plan = get("plan.json")
    need(plan["preparation_complete"] is False and plan["first_timeout_seconds"] == 60
         and plan["address_space_limit_bytes"] == 8589934592
         and plan["lean_threads"] == 1 and plan["stack_kib"] == 262144
         and plan["warnings_fatal"] is True, "Unchanged resource and inert scope")
    plan["missing_required_raw_inputs"] = []
    plan["readiness_contract_sha256"] = pin(candidate["readiness_contract.json"])["sha256"]
    put("plan.json", plan)
    old_plan_pin, new_plan_pin = pin(old["plan.json"]), pin(candidate["plan.json"])
    before = old["run_first_compile.py"].decode("utf-8")
    from_text = "PLAN_SHA = '" + old_plan_pin["sha256"] + "'"
    to_text = "PLAN_SHA = '" + new_plan_pin["sha256"] + "'"
    need(before.count(from_text) == 1 and to_text not in before, "Single exact plan literal")
    after = before.replace(from_text, to_text, 1)
    need(after.count(to_text) == 1 and after.replace(to_text, from_text, 1) == before,
         "Exact single-operation inverse")
    candidate["run_first_compile.py"] = after.encode("utf-8")
    need(len(candidate["run_first_compile.py"]) == 30239, "Coordinator length unchanged")
    offset = len(before[:before.index(from_text)].encode("utf-16-le")) // 2
    edit = {"kind": "literal_replace_with_recorded_offsets", "from": from_text, "to": to_text,
            "count": 1, "before_offsets": [offset], "after_offsets": [offset],
            "before": pin(old["run_first_compile.py"]), "after": pin(candidate["run_first_compile.py"]),
            "exact_inverse": True}
    derivation_path = "derivations/run_first_compile.py.json"
    derivation = get(derivation_path)
    need(derivation["derived"] == edit["before"] and derivation["operations"] == 29
         and derivation["substitutions"] == 38, "Exact prior coordinator derivation")
    derivation["edits"].append(edit)
    derivation["derived"] = edit["after"]
    derivation["operations"] = 30
    derivation["substitutions"] = 39
    derivation["completion_delta"] = {
        "prior_derivation": pin(old[derivation_path]), "new_operations": 1,
        "prior_accepted_validator_replays": 0, "independent_completion_review": None}
    put(derivation_path, derivation)
    index = get("derivation.json")
    targets = [r for r in index["programs"] if r["path"] == "run_first_compile.py"]
    need(len(targets) == 1 and index["operations"] == 88 and index["substitutions"] == 168,
         "Exact derivative index")
    targets[0].update(derivation=pin(candidate[derivation_path]), derived=edit["after"],
                      operations=30, substitutions=39)
    index["operations"], index["substitutions"] = 89, 169
    put("derivation.json", index)

    contract = get("owned_decoder/binding_contract.json")
    need(contract["hosted_plan"] == old_plan_pin and contract["execution_authorized"] is False,
         "Exact inert decoder-plan binding")
    contract["hosted_plan"] = new_plan_pin
    put("owned_decoder/binding_contract.json", contract)
    contract_pin = pin(candidate["owned_decoder/binding_contract.json"])
    decoder_request = get("owned_decoder/review_request.json")
    decoder_request["contract"] = contract_pin
    decoder_request["required_review_fields"]["contract_sha256"] = contract_pin["sha256"]
    put("owned_decoder/review_request.json", decoder_request)
    dispatch = get("activation_dispatch_contract.json")
    need(dispatch["digests"]["source_manifest_sha256"] is None and
         dispatch["execution_authorized"] is False and dispatch["required_digest_count"] == 20,
         "No manifest self-hash or dispatch authorization")
    digest_updates = {
        "plan_sha256": new_plan_pin["sha256"],
        "coordinator_sha256": pin(candidate["run_first_compile.py"])["sha256"],
        "readiness_contract_sha256": pin(candidate["readiness_contract.json"])["sha256"]}
    dispatch["digests"].update(digest_updates)
    put("activation_dispatch_contract.json", dispatch)

    manifest = get("source_manifest.json")
    need(len(manifest["files"]) == 141 and manifest["local_exact_raw_count"] == 100
         and len(manifest["alias_only_paths"]) == 41 and manifest["preparation_complete"] is False,
         "Exact incomplete source manifest")
    changes_so_far = {k: pin(v) for k, v in candidate.items() if old.get(k) != v}
    manifest_rows = {r["path"]: dict(r) for r in manifest["files"]}
    for name, q in changes_so_far.items():
        if name in manifest_rows:
            manifest_rows[name].update(q)
        else:
            need(name in imported, "Only three raw-history rows may be newly declared")
            manifest_rows[name] = {"path": name, **q}
    manifest["files"] = [manifest_rows[k] for k in sorted(manifest_rows)]
    helpers = {r["key"] for r in required if r["key"].startswith("helpers/")}
    manifest["alias_only_paths"] = [p for p in manifest["alias_only_paths"] if p not in helpers]
    manifest["local_exact_raw_count"] = sum(r["path"] in candidate for r in manifest["files"])
    need(len(manifest["files"]) == 144 and manifest["local_exact_raw_count"] == 105
         and len(manifest["alias_only_paths"]) == 39, "Expected narrow completion counts")
    put("source_manifest.json", manifest)
    request = get("review_request.json")
    request["source_manifest"] = pin(candidate["source_manifest.json"])
    request["plan"] = new_plan_pin
    request["coordinator"] = pin(candidate["run_first_compile.py"])
    request["decoder_contract"] = contract_pin
    request["required_review_fields"].update(digest_updates)
    request["required_review_fields"]["source_manifest_sha256"] = request["source_manifest"]["sha256"]
    request["readiness"]["missing_required_raw_inputs"] = []
    request["readiness"]["alias_only_paths"] = manifest["alias_only_paths"]
    put("review_request.json", request)
    need(len(candidate) == 107, "Only five new packet bodies")
    expected_changed = {row[0] for row in spec["changed_existing_files"]}
    actual_changed = {k for k in old if candidate[k] != old[k]}
    need(actual_changed == expected_changed and len(actual_changed) == 10,
         "Exactly ten dependent existing files changed")
    for name in ("readiness_contract.json", "plan.json", "source_manifest.json"):
        need(get(name)["preparation_complete"] is False and get(name)["execution_authorized"] is False,
             "Candidate must remain non-authorizing")
    need(get("review_request.json")["readiness"]["complete"] is False and
         get("review_request.json")["source_commit"] is None, "No readiness or publication claim")
    need(pin(candidate["compile_source/NativeAcceptanceCacheTrace.lean.txt"])["sha256"] ==
         "35e9399274ab95483a8a33df8c74724a486367ebbd6e3a6cd7a471785c1b471a",
         "Source mathematics unchanged")
    delta = {
        "schema": "p196.CacheTrace.five_raw_metadata_completion_delta.v1",
        "status": "FIVE_RAWS_BOUND_METADATA_CANDIDATE_REMAINS_INCOMPLETE",
        "source_only": True, "execution_authorized": False, "preparation_complete": False,
        "P196": "UNRESOLVED", "new_raws": [{"path": k, **pin(v)} for k,v in imported.items()],
        "changed_existing_files": [{"path": k, "before": pin(old[k]), "after": pin(candidate[k])}
                                   for k in sorted(actual_changed)],
        "unchanged_existing_files": len(old) - len(actual_changed),
        "alias_only_paths": manifest["alias_only_paths"],
        "unimplemented_external_gates": spec["external_gates"],
        "independent_operations_review": None, "independent_decoder_review": None,
        "Root_adoption": None, "remote_publication": None, "actual_execution": None,
        "provider_calls": 0, "subject_calls": 0, "old_validator_replays": 0,
        "compiler_calls": 0, "proof_calls": 0, "original_calls": 0, "decoder_calls": 0}
    # No output path is created until all five raws and the complete delta pass.
    output.mkdir()
    for name, body in baseline.items():
        write_exact(output / "retained_incomplete_operations", name, body)
    for name, body in candidate.items():
        write_exact(output / "candidate_packet", name, body)
    write_exact(output, "completion_delta.json", json_bytes(delta))
    finish = {"status": "LOCAL_METADATA_TRANSFORM_ONLY_NOT_ACTIVATION",
              "completion_delta": pin(json_bytes(delta)),
              "preparation_complete": False, "execution_authorized": False,
              "source_only": True, "actual_execution": None, "remote_publication": None}
    write_exact(output, "METADATA_CANDIDATE_COMPLETE.json", json_bytes(finish))
    return finish

if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: completion_transformer.py AUTHOR_DIRECTORY FIVE_RAW_DIRECTORY NEW_OUTPUT_DIRECTORY")
    print(json.dumps(prepare(*sys.argv[1:]), indent=2))
