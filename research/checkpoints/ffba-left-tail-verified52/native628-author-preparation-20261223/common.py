"""Data-only native628 preparation helpers; no subject imports or execution."""
from pathlib import Path
import copy
import hashlib
import json
import re

BASE = Path(__file__).resolve().parents[2]
ROOT = BASE / "native628"
OLD = BASE / "native627"
INTAKE = BASE / "native627_original_intake"
PREFIX = "research/checkpoints/ffba-left-tail-verified52/"
PROVIDER_PREFIX = "original627-selected292-byte-provider-20261223"
CONTROL_PREFIX = "native628-target-pairs-runtime-controls-20261223"
PREP_PREFIX = "native628-author-preparation-20261223"
BRANCH = "ci/ffba-target-pairs-repair628-20261223"
ARTIFACT_ID = 17931748875
ARTIFACT_BYTES = 4794640486
ARTIFACT_SHA = "3a38b6b211b7a5e87d724cb895c703a0cec59622d2b148f441ff38f96f7e22c8"
ORIGINAL_RUN = 52000184635
ORIGINAL_JOB = 160778344100
ORIGINAL_HEAD = "2d43c20a4df3cec55ac5c0718f47bcb8999dabb9"
MAIN_ROOT = "p196_native627_trailing_pairs_remaining/lean"
RUNTIME_SUFFIX = "p196_native627_original624_copy291/runtime/P196_Completion36_Runtime_51818078399.zip"
NEW_PROVIDER_WORK = "p196_native628_original627_copy292"
NEW_TARGET_WORK = "p196_native628_target_pairs_remaining"
DOWNLOAD_NAME = "P196_Original627_52000184635.zip"
PAIR_BYTES = 181483281
RUNTIME_BYTES = 560416578
TOTAL_BYTES = 741899859
CORE_SHA = "acec0d9ccfe133b9ed33e03aaf939a7deb3dc392b9c9379c54d4ee656e572e3f"
AUTHORITY_COMMIT = "992193b939f3ed9b1b66b27c00dddc0e6444b77b"


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def identity(value):
    raw = value.encode("utf-8") if isinstance(value, str) else value
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def text(path):
    return path.read_text(encoding="utf-8")


def js(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"


def put(relative, value):
    path = ROOT / relative
    require(ROOT in path.parents, "Preparation destination")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(value if isinstance(value, str) else js(value), encoding="utf-8")
    return path


def read_json(path):
    return json.loads(text(path))


def literal_map(value, mapping):
    keys = sorted(mapping, key=len, reverse=True)
    pattern = "|".join(re.escape(k) for k in keys)
    return re.sub(pattern, lambda m: mapping[m.group(0)], value)


def integer_map(value, mapping):
    return re.sub(r"\b[0-9]+\b", lambda m: str(mapping[int(m.group())]) if int(m.group()) in mapping else m.group(), value)


def line_inverse(before, after):
    a, b = before.splitlines(keepends=True), after.splitlines(keepends=True)
    require(len(a) == len(b), "Line inverse requires unchanged line count")
    edits = [{"line": i + 1, "before": x, "after": y}
             for i, (x, y) in enumerate(zip(a, b)) if x != y]
    forward, reverse = a[:], b[:]
    for e in edits:
        require(forward[e["line"]-1] == e["before"] and reverse[e["line"]-1] == e["after"],
                "Inverse line authority")
        forward[e["line"]-1] = e["after"]
        reverse[e["line"]-1] = e["before"]
    require("".join(forward) == after and "".join(reverse) == before, "Whole inverse")
    return {"before": identity(before), "after": identity(after), "edits": edits,
            "forward_exact": True, "inverse_exact": True}


RECOVERED = read_json(ROOT / "preparation/cloud_recovered_inputs.json")
CORE_TEXT = text(INTAKE / "core627.json")
require(identity(CORE_TEXT)["sha256"] == CORE_SHA, "Current627 core")
CORE = json.loads(CORE_TEXT)
ACCEPTANCE_TEXT = text(INTAKE / "acceptance627.json")
require(identity(ACCEPTANCE_TEXT)["sha256"] ==
        "1f179333add2a58560ea86f8c8bf71001e96db3474ad49425c1426211e49d9c1",
        "Current627 acceptance")
ACCEPTANCE = json.loads(ACCEPTANCE_TEXT)
OLD_PLAN_TEXT = text(OLD / "controls/target_plan.json")
require(identity(OLD_PLAN_TEXT)["sha256"] ==
        "c7b07df97725c35138afe31d3b370a0118a328e4658e40fa50ed05a564cfc99a",
        "Executed627 plan")
OLD_PLAN = json.loads(OLD_PLAN_TEXT)
OLD_SELECTED_TEXT = text(OLD / "provider/selected291_pairs.json")
require(identity(OLD_SELECTED_TEXT)["sha256"] ==
        "54aea6cfd065c5eb8051d0904a8139cc211cbaeda712b9e8909891eb85e0d744",
        "Prior291 selection")
OLD_SELECTED = json.loads(OLD_SELECTED_TEXT)
TARGETS = copy.deepcopy(OLD_PLAN["targets"][1:])
REPAIR = RECOVERED["files"]["source/RootEightPhaseFortyThreeThreeTargetPairs.lean"]
require(identity(REPAIR)["sha256"] ==
        "567c25f926138a4eb689d61c98c3c5d0ff290ecc8dbb04ec9bd866e3f2ed651c",
        "Fixed567c repair")
TARGETS[0].update(source_sha256=identity(REPAIR)["sha256"],
                  source_git_blob=identity(REPAIR)["git_blob"],
                  source_bytes=identity(REPAIR)["bytes"])
TARGETS[0]["source_review"] = {
    "path": "adopted_peers/target_01_repair_cap_peer.json",
    **identity(RECOVERED["files"]["adopted_peers/target_01_repair_cap_peer.json"]),
    "commit": "0d0920ce924c14bebdc72e55d3613bdc1944ac48",
    "status": "COMPLETE_CAP140_PROOF_DELTA_REVIEW_ADOPTED_SOURCE_ONLY",
    "new_gate_native_status": "PENDING_FIRST_EXECUTION_OF_REPAIRED_567C",
    "checks": 140, "complete_report_read": True,
    "prior_full_source_review": copy.deepcopy(OLD_PLAN["targets"][1]["source_review"]),
    "prior_failed_source": {
        "source_sha256": OLD_PLAN["targets"][1]["source_sha256"],
        "source_git_blob": OLD_PLAN["targets"][1]["source_git_blob"],
        "original_run": ORIGINAL_RUN, "position": 2,
        "compile_status": "EXIT_1_SIX_OMEGA_FAILURES_AND_UNKNOWN_APPEND_RIGHT_CANCEL",
        "checker_status": "UNSTARTED", "accepted": False,
        "original_log": "PERMANENTLY_CLOSED_NO_REACQUISITION"}}
AUTHORITY = {r["module"]: {"ordinal": i+1, **r} for i, r in enumerate(CORE["pairs"])}
needed = set()
prior = set()


def visit(module):
    if not module.startswith("P196.") or module in needed:
        return
    require(module in AUTHORITY, "Missing accepted dependency: " + module)
    needed.add(module)
    for child in AUTHORITY[module]["imports"]:
        visit(child)


for target in TARGETS:
    require(target["module"] not in AUTHORITY and target["module"] not in prior,
            "Accepted or duplicate target")
    for dependency in target["direct_imports"]:
        if dependency not in prior:
            visit(dependency)
    prior.add(target["module"])
PAIRS = [r for r in AUTHORITY.values() if r["module"] in needed]
require(len(TARGETS) == 26 and len(PAIRS) == 292, "Fixed target/input counts")
require(sum(len(t["expected_audits"]) for t in TARGETS) == 107, "Audit count")
require(TARGETS[1:] == OLD_PLAN["targets"][2:], "Old3-27 literal target records")
old_closure = read_json(OLD / "controls/accepted291_closure.json")
require(PAIRS[:-1] == old_closure["pairs"] and PAIRS[-1]["ordinal"] == 627,
        "Only accepted627 is added")
CLOSURE = {
    "schema": "p196-exact-native628-accepted-closure/v1",
    "accepted_count": 627, "count": 292, "maximum_ordinal": 627,
    "core_sha256": CORE_SHA, "core_git_blob": identity(CORE_TEXT)["git_blob"],
    "targets": [t["module"] for t in TARGETS], "pairs": PAIRS,
    "scope": "Exact accepted transitive closure of repaired old627 target2 followed by unchanged old3-27.",
    "recovery_note": "All old291 tuples are literal; accepted627 is the only addition and is never a new compiler/checker target."}
SELECTED = copy.deepcopy(OLD_SELECTED)
for row in SELECTED:
    row["original_location"] = MAIN_ROOT
    row["provenance"] = "ORIGINAL627_SELECTED291_INPUT"
    for kind in ("source", "object"):
        row[kind]["archive_suffix"] = MAIN_ROOT + "/" + row[kind]["relative"]
        row[kind]["original_absolute_path"] = "/home/runner/work/_temp/" + row[kind]["archive_suffix"]
        row[kind]["full_archive_member"] = None
success = ACCEPTANCE["successful_targets"][0]
new_pair = {**PAIRS[-1], "original_location": MAIN_ROOT,
            "provenance": "ORIGINAL627_ACCEPTED_PREFIX_TARGET"}
for kind, extension, size in [
        ("source", ".lean", OLD_PLAN["targets"][0]["source_bytes"]),
        ("object", ".olean", success["object_bytes"])]:
    relative = new_pair["module"].replace(".", "/") + extension
    suffix = MAIN_ROOT + "/" + relative
    new_pair[kind] = {"relative": relative,
        "original_absolute_path": "/home/runner/work/_temp/" + suffix,
        "archive_suffix": suffix, "full_archive_member": None,
        "bytes": size, "sha256": new_pair[kind + "_sha256"], "mode": "0444"}
require(new_pair["source"]["original_absolute_path"] == success["original_builder_result"]["source"]
        and new_pair["object"]["original_absolute_path"] == success["object_path"],
        "Original accepted627 byte paths")
SELECTED.append(new_pair)
require(sum(r["source"]["bytes"] + r["object"]["bytes"] for r in SELECTED) == PAIR_BYTES,
        "Selected pair bytes")

