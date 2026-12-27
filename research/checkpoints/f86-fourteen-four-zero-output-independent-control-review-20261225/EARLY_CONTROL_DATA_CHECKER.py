#!/usr/bin/env python3
"""Reviewer-owned DATA inspection; never imports or executes project code."""
import hashlib
import json
import sys
from pathlib import Path


def fingerprint(raw):
    return {"mode": "100644", "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def inspect(snapshot, packet):
    records = []
    def check(name, ok, evidence=None):
        records.append({"name": name, "passed": bool(ok), "evidence": evidence})
    def raw(base, name):
        path = base / name
        if path.is_symlink() or not path.is_file():
            raise ValueError("Not a regular saved body: " + name)
        return path.read_bytes()
    def obj(base, name):
        return json.loads(raw(base, name))
    for label, filename, count in (("controller", "ZERO_OUTPUT_CONTROLLER_DELTA.json", 9),
                                   ("workflow", "ZERO_OUTPUT_WORKFLOW_DELTA.json", 5)):
        delta = obj(snapshot, filename)
        before = raw(packet, delta["baseline_file"])
        after = raw(snapshot, delta["current_file"])
        check(label + "/baseline_commit", delta["baseline_commit"] == "2f99f2d5389a26610820f7a2e81eee37399c4bb8")
        check(label + "/group_count", len(delta["groups"]) == count, len(delta["groups"]))
        check(label + "/whole_before_identity", fingerprint(before) == delta["before"], fingerprint(before))
        check(label + "/whole_after_identity", fingerprint(after) == delta["after"], fingerprint(after))
        forward = before.decode()
        for n, group in enumerate(delta["groups"]):
            check(label + f"/forward_occurrence/{n}", forward.count(group["before"]) == group["occurrences"], group["label"])
            forward = forward.replace(group["before"], group["after"])
        check(label + "/whole_forward", forward.encode() == after)
        inverse = after.decode()
        for n, group in reversed(list(enumerate(delta["groups"]))):
            check(label + f"/inverse_occurrence/{n}", inverse.count(group["after"]) == group["occurrences"], group["label"])
            inverse = inverse.replace(group["after"], group["before"])
        check(label + "/whole_inverse", inverse.encode() == before)
    config = obj(snapshot, "ZERO_OUTPUT_CONFIG_DELTA.json")
    before = obj(packet, config["before_file"])
    after = obj(packet, config["after_file"])
    check("config/ten_groups", len(config["groups"]) == 10)
    before.pop(config["excluded_map_key"], None)
    after.pop(config["excluded_map_key"], None)
    forward = dict(before)
    for group in config["groups"]:
        key = group["key"]
        check("config/before/" + key, (key in before) == group["had_before"] and (not group["had_before"] or before[key] == group["before"]))
        check("config/after/" + key, (key in after) == group["had_after"] and (not group["had_after"] or after[key] == group["after"]))
        if group["had_after"]:
            forward[key] = group["after"]
        else:
            forward.pop(key, None)
    check("config/whole_forward", forward == after)
    inverse = dict(after)
    for group in reversed(config["groups"]):
        if group["had_before"]:
            inverse[group["key"]] = group["before"]
        else:
            inverse.pop(group["key"], None)
    check("config/whole_inverse", inverse == before)
    current = raw(snapshot, "run_gate.py").decode()
    prior = raw(packet, "prior_paired54/run_gate.py").decode()
    native = obj(snapshot, "ZERO_OUTPUT_NATIVE_BINDINGS.json")
    for label, start, end, pin in (
        ("native", native["start"], native["end"], native["native_unit"]),
        ("restoration_main", native["restoration_main_prefix_start"], native["restoration_main_prefix_end"], native["restoration_main_prefix"])):
        a = current[current.index(start):current.index(end)]
        b = prior[prior.index(start):prior.index(end)]
        check(label + "/entire_span_unchanged", a == b)
        check(label + "/entire_span_identity", fingerprint(a.encode()) == pin, fingerprint(a.encode()))
    check("restoration_bind/entire_function_unchanged", current[current.index("def bind_restored("):current.index("def main():")] == prior[prior.index("def bind_restored("):prior.index("def main():")])
    for token in ("memory_bytes", "cpu_seconds", "wall_seconds", "cpus", "stack_bytes"):
        check("limits/" + token, after["limits"][token] == before["limits"][token] == native["limits"][token])
    check("runtime/whole_descriptor_unchanged", after["runtime"] == before["runtime"] == native["runtime"])
    check("current_scope", after["new_scope"] == {"accepted_inputs":54,"new_modules":1,"new_endpoints":1,"native_stages":3})
    check("current_disabled", after["enabled"] is False and len(after["activation_blockers"]) > 0)
    check("current_review_descriptor", set(after["control_review"]) == {"file", "sha256"})
    claim_record = obj(snapshot, "ACTUAL_NATIVE_CLAIM.json")
    claim = claim_record["task"]
    check("claim/historical_issuance_qualification", claim_record["snapshot_is_historical_issuance_not_live_lookup"] is True and claim_record["root_checks_live_ownership_before_activation"] is True)
    check("claim/same_fence", claim["fence"] == after["native_task_fence"] == 1)
    check("claim/exact_task", claim["taskId"] == "p196-r64-zero-exclusion-output-native-54-1-1")
    check("claim/actual_issuance", claim["agentNumber"] == 64 and claim["owner"] == "bowen" and claim["status"] == "active" and claim["resultEventId"] is None and claim["updatedAt"] == 1798338783668 and claim["expiresAt"] == 1798339683668)
    check("source/one_target", len(after["targets"]) == 1)
    target = after["targets"][0]
    check("source/current_digest", target["source_bytes"] == 63833 and target["source_sha256"] == "595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158")
    check("source/audit_unchanged", target["audit_bytes"] == 8429 and target["audit_sha256"] == "f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a")
    workflow = raw(snapshot, "WORKFLOW.yml").decode()
    check("workflow/read_only_permissions", "permissions:\n  contents: read\n  actions: read\n" in workflow)
    check("workflow/no_persisted_credentials", "persist-credentials: false" in workflow)
    check("workflow/single_attempt", "github.run_attempt == 1" in workflow and "GITHUB_RUN_ATTEMPT')!='1'" in workflow)
    check("workflow/outer_150_minutes", "timeout-minutes: 150" in workflow)
    check("workflow/whole_projection_after_zip_close", workflow.index("# Read-only byte projection after the original archive has been sealed.") > workflow.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)"))
    check("workflow/new_source_projection_identity", '"bytes":63833,"sha256":"595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158"' in workflow)
    check("workflow/first_departure_absent", "OuterElevenTenEightSeventeenFourteenNineFirstDeparture" not in workflow)
    check("workflow/preserved_raw_on_projection_failure", "Projection failure never changes the sealed artifact or native acceptance." in workflow)
    return {"schema": 1, "status": "PASS_EARLY_CODE_DATA_ONLY" if all(r["passed"] for r in records) else "FAIL", "candidate_approval": False, "snapshot_only": True, "check_count": len(records), "failed": [r for r in records if not r["passed"]], "checks": records, "project_execution": False, "native_execution": False}


if __name__ == "__main__":
    result = inspect(Path(sys.argv[1]), Path(sys.argv[2]))
    Path(sys.argv[3]).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("status", "check_count", "failed", "candidate_approval")}))
    raise SystemExit(0 if not result["failed"] else 1)
