#!/usr/bin/env python3
"""Build an inactive Generic3 R1 retry from the exact original controller.
No native, network, binary-body reads, or repository/ref mutations occur here.
"""
import argparse
import ast
from copy import deepcopy
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True
from retry_common import dump, entry, inverse_recipe, pin, require, shape, tree
from preparation_model import make_model

ROOT = Path(__file__).resolve().parent
BRANCH = "research/serotine91-mirrored-paired-terminal-r1-verify-20261224"
DIRECTORY = "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224"
WORKFLOW = ".github/workflows/serotine91-mirrored-paired-terminal-r1.yml"
PRIMARY = "4ed1cab7714d45afd5f2557396f05ce4595de724"
ORIGINAL_CANDIDATE = "3511b6e1ec08306836960ef01bde0dc96c5aabc0"
FAILURE_PREFIX = "reports/research/Direct196Nongrowth/MirroredPairedTerminalThree/51982290859_1"
OLD_PREFIX = "history/generic3-v0/"
FIRST = "P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit"
SHORT = FIRST.rsplit(".", 1)[-1]


def replace_assignment(raw, name, value):
    text = raw.decode(); lines = text.splitlines(keepends=True)
    nodes = [n for n in ast.parse(text).body if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    require(len(nodes) == 1 and nodes[0].lineno == nodes[0].end_lineno,
            "One single-line original assignment: " + name)
    index = nodes[0].lineno - 1
    lines[index] = name + " = " + json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n"
    return "".join(lines).encode()


def build(out):
    base_raw = (ROOT / "baseline/CONTROLLER_PROPOSAL.json").read_bytes()
    require(pin(base_raw)["sha256"] == "a4e39ecf6e27a43a64e055b87c92ddce2a299ee6dca90e46e488ed0e17f20033",
            "Exact original controller proposal")
    base = json.loads(base_raw)
    require(len(base["files"]) == 434 and tree(base["files"])["sha"] == base["payload_tree"]
            == "b815d9ba05fa8c4d6806717d083d3701f3a58f30", "Original 434-file tree")
    remote_tree = json.loads((ROOT / "inputs/BASELINE_GIT_TREE.json").read_bytes())
    remote_leaves = {r["path"]: r for r in remote_tree["tree"] if r["type"] == "blob"}
    require(remote_tree["sha"] == base["payload_tree"] and not remote_tree["truncated"]
            and set(remote_leaves) == set(base["files"]), "Complete actual original Git payload")
    for path, item in base["files"].items():
        r = remote_leaves[path]
        require(r["sha"] == item["git_blob"] and r["size"] == item["bytes"] and r["mode"] == item["mode"],
                "Actual original leaf differs: " + path)
        if "content" in item:
            require(pin(item["content"].encode()) == shape(item), "Inline baseline differs: " + path)
    repair_raw = (ROOT / "inputs/PAIRED_FIRST_EXIT_R1_SOURCE_PACKET.json").read_bytes()
    review_raw = (ROOT / "inputs/INDEPENDENT_SOURCE_DELTA_REVIEW.json").read_bytes()
    require(pin(repair_raw) == {"bytes": 757048, "sha256": "e8a424760e03ba47d5368e140736ae9a0a7b6540925d2346d7eea971fb0f9555",
            "git_blob": "3599425065f6e3dd800906564569e9830c2bf404"}, "Final genuine repair packet")
    require(pin(review_raw) == {"bytes": 43246, "sha256": "a40a94d667fbf4123ceeb77c636c9a75325352c6519636d35e75abde167ce648",
            "git_blob": "8c04dd1545a4f5128a5dddc78e027f67a2081fed"}, "Actual independent delta review")
    repair, review = json.loads(repair_raw), json.loads(review_raw)
    require(review["status"] == "PASS_SOURCE_API_DELTA_ONLY_NATIVE_PENDING"
            and review["checks"] == 184 and review["findings_count"] == 12
            and all(r["passed"] is True for r in review["results"]), "Actual 184+12 independent verdict")
    repair_files = {p: r["content"].encode() for p, r in repair["files"].items()}
    for path, raw in repair_files.items():
        require(pin(raw) == shape(repair["files"][path]), "Exact repair corpus: " + path)
    new_source = repair_files[SHORT + ".lean.txt"]
    new_audit = repair_files["ImportedAudit.lean.txt"]
    metadata_raw = repair_files["ENDPOINTS.json"]
    require(pin(new_source) == review["source"] and pin(new_audit) == review["audit"], "Current source/audit reviewed")
    files = deepcopy(base["files"])
    changed = set()
    def put(path, raw):
        item = entry(raw)
        if path in base["files"] and shape(item) != shape(base["files"][path]):
            files[OLD_PREFIX + path] = deepcopy(base["files"][path]); changed.add(path)
        files[path] = item
    def raw_files():
        return {p: d["content"].encode() for p, d in files.items() if "content" in d}
    old_files = {p: d["content"].encode() for p, d in base["files"].items() if "content" in d}
    source_spec = json.loads(old_files["SOURCE_AUTHORITIES.json"])
    input_spec = json.loads(old_files["input.json"])
    original_item = deepcopy(source_spec["modules"][0])
    item = source_spec["modules"][0]
    origin = deepcopy(input_spec["source_origins"][FIRST])
    origin.update(packet_blob=pin(repair_raw)["git_blob"], packet_bytes=len(repair_raw), packet_sha256=pin(repair_raw)["sha256"],
                  source_blob=pin(new_source)["git_blob"], review_blob=pin(review_raw)["git_blob"],
                  review_blobs=[original_item["reviews"][0]["pin"]["git_blob"], pin(review_raw)["git_blob"]],
                  review_bytes=len(review_raw), review_sha256=pin(review_raw)["sha256"])
    # The optional old label was a raw full-source verdict. The exact repaired
    # verdict remains in SOURCE_AUTHORITIES and its raw report, not relabeled here.
    origin.pop("review_status")
    row = input_spec["modules"][0]
    row.update(source_bytes=len(new_source), source_sha256=pin(new_source)["sha256"], source_origin=origin)
    input_spec["source_origins"][FIRST] = origin
    input_spec["expected_branch"] = BRANCH
    item.update(canonical_row=deepcopy(row), packet=pin(repair_raw), source=pin(new_source), metadata=pin(metadata_raw))
    require(pin(new_audit) == item["audit"], "Original full2 audit unchanged")
    item["reviews"][0]["source_pin_pointers"] = []
    # Retain the original independent full-source review, then bind the new
    # delta report to the current bytes and to that exact prior review identity.
    delta_path = "targets/" + SHORT + "/independent_source_delta_review.json"
    item["reviews"].append({
        "file": delta_path, "pin": pin(review_raw), "status_pointer": ["status"],
        "expected_status": review["status"],
        "identity_fields": {"reviewer": "/root/verification_route", "author": "/root/direct196_frontier", "module": FIRST,
                            "prior_independent_source_review": original_item["reviews"][0]["pin"],
                            "exact_two_replacements": review["exact_two_replacements"]},
        "checks_pointer": ["results"], "findings_pointer": ["findings"],
        "declared_check_count": 184, "declared_finding_count": 12,
        "checks_format": {"kind": "result_field", "field": "passed", "value": True},
        "source_pin_pointers": [["source", "sha256"]], "audit_pin_pointers": [["audit", "sha256"]]})
    put(item["packet_file"], repair_raw)
    put(item["source_file"], new_source)
    put(item["metadata_file"], metadata_raw)
    put(delta_path, review_raw)
    put("SOURCE_AUTHORITIES.json", dump(source_spec))
    input_spec["source_authorities"]["spec"] = shape(files["SOURCE_AUTHORITIES.json"])
    put("input.json", dump(input_spec))
    binding = old_files["source_authority_binding.py"].decode()
    for before, after in [
        ("len(distinct_reviews) == 3", "len(distinct_reviews) == 4"),
        ("Exact four distinct full endpoints and three review records required", "Exact four distinct full endpoints and four review records required"),
        ("ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_3_REVIEWS_VALIDATED_NO_NATIVE", "ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_4_REVIEWS_VALIDATED_NO_NATIVE"),
        ('"independent_review_record_count": 3', '"independent_review_record_count": 4')]:
        require(binding.count(before) == 1, "Exact review-count literal")
        binding = binding.replace(before, after)
    put("source_authority_binding.py", binding.encode())
    prep = replace_assignment(old_files["prepare_paired_terminal.py"], "DIRECTORY", DIRECTORY)
    prep = replace_assignment(prep, "BRANCH", BRANCH)
    put("prepare_paired_terminal.py", prep)
    driver = replace_assignment(old_files["paired_terminal_gate.py"], "BRANCH", BRANCH)
    origins = {n: {k: v[k] for k in ("packet_blob", "review_blob", "review_blobs")}
               for n, v in input_spec["source_origins"].items()}
    driver = replace_assignment(driver, "SOURCE_AUTHORITIES", origins)
    driver = replace_assignment(driver, "BINDING_PINS", {"accepted_imports": shape(files["ACCEPTED_IMPORTS.json"]),
                                                        "source_authorities": shape(files["SOURCE_AUTHORITIES.json"])})
    put("paired_terminal_gate.py", driver)
    template = old_files["workflow.template.yml"].decode()
    for before, after in [("name: Serotine91 Mirrored Paired Terminal Three Full4", "name: Serotine91 Mirrored Paired Terminal Three R1 Full4"),
                          (base["branch"], BRANCH), (base["directory"], DIRECTORY), (base["workflow"]["path"], WORKFLOW)]:
        require(before in template, "Original workflow binding exists")
        template = template.replace(before, after)
    put("workflow.template.yml", template.encode())
    old_sources = json.loads((ROOT / "inputs/OLD_SOURCE_TEXTS.json").read_bytes())
    original_model = make_model(old_files, old_sources)
    require(original_model["control_raw"].encode() == old_files["PREPARED_CONTROL.json"], "Reproduce complete original prepared bytes")
    original = json.loads((ROOT / "inputs/ORIGINAL_DECODED.json").read_bytes())
    original_control = original["files"]["r91-mirrored-paired-terminal-prepare/packet/control.json"]["content"].encode()
    require(original_control == original_model["control_raw"].encode(), "Original installed prepared control exactly reproduced")
    for key, path in [("accepted_context_validation", "ACCEPTED_CONTEXT_VALIDATION.json"),
                      ("expected_copy_receipt", "ACCEPTED_IMPORT_COPY_RECEIPT.json"),
                      ("source_validation", "SOURCE_VALIDATION.json")]:
        require(dump(original_model[key]) == original["files"]["r91-mirrored-paired-terminal-prepare/packet/provenance/" + path]["content"].encode(),
                "Original actual validation/copy receipt reproduced: " + path)
    model = make_model(raw_files(), old_sources)
    require(model["accepted_context_validation"] == original_model["accepted_context_validation"]
            and model["expected_copy_receipt"] == original_model["expected_copy_receipt"], "Old context and descriptor copy projection unchanged")
    put("PREPARED_CONTROL.json", model["control_raw"].encode())
    expected = json.loads(old_files["EXPECTED_ACCEPTANCE_CONTEXT.json"])
    expected.update(branch=BRANCH, modules=deepcopy(input_spec["modules"]), prepared_control=model["control_pin"])
    expected["original_failed_context"] = {"candidate": ORIGINAL_CANDIDATE, "custody_commit": PRIMARY,
        "run_id": 51982290859, "attempt": 1, "job_id": 160721305892, "native_processes": 1, "accepted_modules": 0}
    put("EXPECTED_ACCEPTANCE_CONTEXT.json", dump(expected))
    # Preserve the complete actual immutable failure directory. No object is
    # present and no historical ABSENT member is invented as a body.
    custody = json.loads((ROOT / "inputs/FAILURE_CUSTODY_MANIFEST.json").read_bytes())
    originals = original["files"]
    external = {"ORIGINAL_JOB.log": "ORIGINAL_JOB.log", "INTAKE_RESERVATION.json": "INTAKE_RESERVATION.json",
                "LOG1_SPENT_JOURNAL.json": "LOG1_SPENT_JOURNAL.json", "decode_original_console.js": "decode_original_console.js"}
    for full, expected_pin in custody["files"].items():
        rel = full.removeprefix(FAILURE_PREFIX + "/")
        require(rel != full, "Frozen failure prefix")
        if rel.startswith("original/"):
            raw = originals[rel[len("original/"):]]["content"].encode()
        elif rel == "ROOT_FAILURE_REPORT.json":
            raw = repair_files["failure/ROOT_FAILURE_REPORT.json"]
        else:
            raw = (ROOT / "inputs" / external[rel]).read_bytes()
        require(pin(raw) == expected_pin, "Original failure member exact: " + rel)
        put("history/generic3-original-failure/" + rel, raw)
    put("history/generic3-original-failure/CUSTODY_MANIFEST.json", (ROOT / "inputs/FAILURE_CUSTODY_MANIFEST.json").read_bytes())
    failure_binding = {"schema": "p196-generic3-r1-original-failure-binding-v1", "custody_commit": PRIMARY,
        "prefix": FAILURE_PREFIX, "candidate": ORIGINAL_CANDIDATE, "identity": custody["identity"],
        "root_report": pin(repair_files["failure/ROOT_FAILURE_REPORT.json"]), "manifest": pin((ROOT / "inputs/FAILURE_CUSTODY_MANIFEST.json").read_bytes()),
        "decoder_checks_reproduced": original["decoder_checks"], "exact_original_files": len(originals),
        "absent_members": original["statuses"], "footer": original["footer"],
        "preserved_custody_directory_file_count": len(custody["files"]) + 1,
        "original_native_processes": 1, "original_accepted_modules": 0,
        "original_provider_allowance": {"LOG": "SPENT_AND_CLOSED_BY_ROOT", "ZIP": 0},
        "controller_author_provider_original_requests": 0}
    put("r1/ORIGINAL_FAILURE_BINDING.json", dump(failure_binding))
    put("r1/ACTUAL_BASELINE_BINDING.json", dump({"schema": "p196-generic3-r1-actual-baseline-binding-v1",
        "candidate": ORIGINAL_CANDIDATE, "directory": base["directory"], "payload_tree": base["payload_tree"],
        "files": 434, "actual_tree_response": pin((ROOT / "inputs/BASELINE_GIT_TREE.json").read_bytes()),
        "prepared_control": pin(original_control), "original_source_validation": pin(dump(original_model["source_validation"])),
        "original_accepted_context_validation": pin(dump(original_model["accepted_context_validation"])),
        "original_actual_copy_receipt": pin(dump(original_model["expected_copy_receipt"])),
        "author_actions": {"native": 0, "old_binary_reads": 0, "provider_original": 0, "refs": 0}}))
    put("r1/PREPARATION_MODEL.json", dump({k: v for k, v in model.items() if k not in ("control_raw", "prepared_text", "control")}))
    # Explicitly retain the prior manifest before calculating the new manifest.
    files[OLD_PREFIX + "payload_manifest.json"] = deepcopy(base["files"]["payload_manifest.json"])
    changed.add("payload_manifest.json")
    del files["payload_manifest.json"]
    recipes = []
    for name in sorted(changed - {"payload_manifest.json"}):
        before, after = old_files[name], files[name]["content"].encode()
        if max(len(before), len(after)) > 120000:
            recipe = {"kind": "complete_pinned_body_replacement", "original": pin(before), "current": pin(after)}
        else:
            recipe = dict(kind="exact_forward_inverse_spans", **inverse_recipe(before, after))
        recipes.append(dict(path=name, original_path=OLD_PREFIX + name, **recipe))
    protected = [p for p in old_files if p.endswith(".py") and not p.startswith(("history/", "construction/"))
                 and p not in ("prepare_paired_terminal.py", "paired_terminal_gate.py", "source_authority_binding.py")]
    put("r1/CONTROLLER_DELTA.json", dump({"schema": "p196-generic3-r1-controller-delta-v1", "recipes": recipes,
        "protected_whole_python_files": protected,
        "python_scope": {"prepare_paired_terminal.py": "Only DIRECTORY and BRANCH top-level literals",
                         "paired_terminal_gate.py": "Only BRANCH, SOURCE_AUTHORITIES and BINDING_PINS top-level literals",
                         "source_authority_binding.py": "Only four literal changes for four exact review records; old full review plus current delta"},
        "source_scope": "Only the independently reviewed two Core induction API/case-label replacements in the first target; all full4 audits and other two sources exact",
        "review_status_projection": "The old optional raw full-source verdict label is omitted from the current source origin. Both unchanged raw reviews and the exact current native-pending delta verdict are explicitly checked by SOURCE_AUTHORITIES; no native acceptance is asserted.",
        "manifest_recipe": "Rebuild the strict manifest from all current complete file pins, excluding itself; inverse is the preserved original manifest",
        "native_scope": base["scope"]}))
    retention = {p: {"retained_path": OLD_PREFIX + p if p in changed else p, "pin": shape(d),
                     "original_commit": ORIGINAL_CANDIDATE, "original_directory": base["directory"]}
                 for p, d in base["files"].items()}
    for p, r in retention.items():
        require(shape(files[r["retained_path"]]) == r["pin"], "Original body retained: " + p)
    put("r1/BASELINE_RETENTION.json", dump({"schema": "p196-generic3-r1-all-original-body-retention-v1",
        "original_tree": base["payload_tree"], "original_count": 434, "files": retention}))
    put("r1/REPRODUCTION.md", ("# Generic3 R1 data-only reconstruction\n\n"
        "Use the exact original proposal, final359 source packet, actual8c04 delta report, cached4ed custody text, and five actual old source bodies.\n"
        "Run build_retry.py and check_retry.py in an isolated directory. The original installed prepared control is reproduced first.\n"
        "Binary/trace descriptors model serialization only; hosted actual-byte validation is unchanged and mandatory. No old binary, native process, provider-original acquisition or ref action occurs in this reproduction.\n"
        "Root creates the candidate, checks the fresh R1 branch, activates once and owns the original intake. Review/publication artifacts stay outside the strict payload.\n").encode())
    manifest = deepcopy(json.loads(old_files["payload_manifest.json"]))
    manifest.update(branch=BRANCH, prepared_control=model["control_pin"], source_authority=shape(files["SOURCE_AUTHORITIES.json"]),
                    files={p: shape(d) for p, d in sorted(files.items())})
    manifest_raw = dump(manifest); files["payload_manifest.json"] = entry(manifest_raw)
    payload_tree = tree(files)
    workflow_raw = template.replace("__PAYLOAD_MANIFEST_SHA256__", pin(manifest_raw)["sha256"]).replace(
        "__PREPARED_CONTROL_SHA256__", model["control_pin"]["sha256"]).encode()
    proposal = {"schema": "p196-generic-three-paired-terminal-r1-controller-ready-v1",
        "status": "FROZEN_FOR_INDEPENDENT_CONTROLLER_REVIEW_NOT_ACTIVATED", "scope": base["scope"],
        "branch": BRANCH, "directory": DIRECTORY, "required_primary_parent": PRIMARY,
        "baseline": {"candidate": ORIGINAL_CANDIDATE, "directory": base["directory"], "tree": base["payload_tree"],
                     "file_count": 434, "original_proposal": pin(base_raw), "retention_file": "r1/BASELINE_RETENTION.json"},
        "source_authorities": input_spec["source_origins"], "accepted_imports": base["accepted_imports"],
        "original_failure": failure_binding, "files": dict(sorted(files.items())),
        "payload_tree": payload_tree["sha"], "payload_tree_count": payload_tree["tree_count"],
        "payload_file_count": payload_tree["leaf_count"], "trees": payload_tree["trees"],
        "manifest": pin(manifest_raw), "prepared_control": model["control_pin"],
        "workflow": dict(path=WORKFLOW, **pin(workflow_raw), content=workflow_raw.decode()),
        "expected_acceptance_context": shape(files["EXPECTED_ACCEPTANCE_CONTEXT.json"]),
        "reproduction": {"builder": pin(Path(__file__).read_bytes()),
                         "common": pin((ROOT / "retry_common.py").read_bytes()),
                         "model": pin((ROOT / "preparation_model.py").read_bytes()),
                         "baseline_control_reproduced": pin(original_control),
                         "descriptor_only_binary_fixture": True},
        "publication": {"candidate": None, "activated": False, "root_only": True,
                        "review_metadata_outside_payload": True, "native_execution_by_author": 0,
                        "provider_original_acquisition_by_author": 0, "ref_mutations_by_author": 0},
        "primary_commit_evidence": json.loads((ROOT / "inputs/PRIMARY_COMMIT.json").read_bytes())}
    require(proposal["primary_commit_evidence"]["sha"] == PRIMARY, "Genuine required primary")
    out.mkdir(parents=True, exist_ok=True)
    (out / "CONTROLLER_PROPOSAL.json").write_bytes(dump(proposal))
    (out / "PREPARATION_MODEL_COMPLETE.json").write_bytes(dump(model))
    (out / "WORKFLOW.yml").write_bytes(workflow_raw)
    (out / "WORKFLOW_INVERSE_RECIPE.json").write_bytes(dump(inverse_recipe(base["workflow"]["content"].encode(), workflow_raw)))
    payload = out / "payload-text"
    for path, item in files.items():
        if "content" in item:
            dest = payload / path; dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(item["content"].encode())
    result = {"proposal": pin(dump(proposal)), "payload_tree": payload_tree["sha"], "files": len(files),
              "changed_original_paths": len(changed), "current_prepared_control": model["control_pin"],
              "prepared_files": len(model["prepared_files"]), "workflow": pin(workflow_raw),
              "binary_reads": 0, "native": 0, "provider_original": 0, "refs": 0}
    (out / "BUILD_RESULT.json").write_bytes(dump(result))
    print(json.dumps(result))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "frozen")
    build(parser.parse_args().output)
