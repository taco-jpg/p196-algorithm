import base64
import datetime
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CFG = json.loads((HERE / "CUSTODY_JOIN_INPUT.json").read_text())
ROOT = Path(CFG["root_local_directory"])
checks = []
whole = []

def fp(b):
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}

def same_pin(a, b):
    return all(a[k] == b[k] for k in ("bytes", "sha256", "git_blob_sha1"))

def check(name, good, detail=None):
    r = {"check": name, "passed": bool(good)}
    if detail is not None:
        r["detail"] = detail
    checks.append(r)

def moment(s):
    return int(datetime.datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp() * 1000)

def put(name, obj):
    with (HERE / name).open("x") as f:
        f.write(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")

core_bytes = (HERE / "ARTIFACT_CORE_REVIEW.json").read_bytes()
core = json.loads(core_bytes)
check("core.exact_saved_report", same_pin(fp(core_bytes), CFG["core_pin"]))
check("core.single_successful_archive_review",
      core["status"] == "PASS_TRUE_ARTIFACT_CORE_PENDING_RAW_TERMINAL_METADATA_AND_IMMUTABLE_CUSTODY"
      and core["check_count"] == 218 and core["failed"] == []
      and core["reviewer_execution"] == {"artifact_review": 1, "provider_requests": 0,
          "compact_decoder": 0, "log_verifier": 0, "Lean": 0, "native": 0, "old_suites": 0})
check("core.all_actual_inner_members_read", core["inner_member_count"] == 5125
      and core["all_inner_crc_reads_complete"] is True
      and core["all_manifest_physical_hashes_checked"] == 5124
      and core["archive_full_inner_inflation_claimed"] is True)
check("core.exact_current_head", core["actual"] == CFG["actual"])
check("git.custody_exact_parent_tree", CFG["custody_raw"]["sha"] == CFG["custody_commit"]
      and CFG["custody_raw"]["tree"] == CFG["custody_tree"]
      and CFG["custody_raw"]["parents"] == [CFG["actual"]["head"]])
normal = CFG["custody_normal"]
check("git.normal_matches_raw", normal["sha"] == CFG["custody_commit"]
      and normal["tree"] == CFG["custody_tree"] and normal["parents"] == [CFG["actual"]["head"]])
prefix = CFG["custody_root"] + "/"
files = normal["files"]
check("git.exact_32_additions_only", len(files) == 32
      and len({x["path"] for x in files}) == 32
      and all(x["status"] == "added" and x["path"].startswith(prefix) for x in files))
published = {x["path"][len(prefix):]: x["sha"] for x in files}
metadata = {}
for name, v in CFG["metadata"].items():
    b = v["content"].encode()
    p = fp(b)
    check("whole_metadata:" + name, same_pin(p, v["pin"]) and p["git_blob_sha1"] == published.get(name))
    metadata[name] = json.loads(v["content"]) if name.endswith(".json") else v["content"]
    whole.append({"path": name, **p, "coverage": "complete saved Git text"})
readback = CFG["root_readback"]
check("git.readback_exact_parent", CFG["readback_raw"]["sha"] == CFG["readback_commit"]
      and CFG["readback_raw"]["parents"] == [CFG["custody_commit"]])
check("git.readback_one_addition", CFG["readback_normal"]["sha"] == CFG["readback_commit"]
      and CFG["readback_normal"]["parents"] == [CFG["custody_commit"]]
      and CFG["readback_normal"]["files"] == [{"path": CFG["readback_path"],
          "sha": CFG["root_readback_pin"]["git_blob_sha1"], "status": "added"}])
check("root.readback_status_and_publication", readback["status"] == "PASS_ROOT_WHOLE_PUBLICATION_READBACK"
      and readback["publication"]["commit"] == CFG["custody_commit"]
      and readback["publication"]["tree"] == CFG["custody_tree"]
      and readback["publication"]["parent"] == CFG["actual"]["head"]
      and readback["publication"]["additional_parents"] == []
      and readback["publication"]["blobs"] == published
      and readback["ref_mutations"] == 0)
check("root.readback_all_32", len(readback["readbacks"]) == 32
      and {x["path"]: x["git_blob_sha1"] for x in readback["readbacks"]} == published
      and all(x["whole_exact"] is True for x in readback["readbacks"]))
check("root.readback_exact_addition_domain", readback["exact_delta"]["base"] == CFG["actual"]["head"]
      and readback["exact_delta"]["head"] == CFG["custody_commit"]
      and len(readback["exact_delta"]["files"]) == 32
      and {x["filename"] for x in readback["exact_delta"]["files"]} == {x["path"] for x in files}
      and all(x["status"] == "added" for x in readback["exact_delta"]["files"]))

run = metadata["PROVIDER_TERMINAL_RUN_METADATA.json"]
jobs = metadata["PROVIDER_TERMINAL_JOBS_METADATA.json"]
check("provider.run_identity", run["id"] == CFG["actual"]["run_id"]
      and run["head_sha"] == CFG["actual"]["head"] and run["run_attempt"] == 1
      and run["head_branch"] == CFG["branch"] and run["path"] == CFG["workflow"]
      and run["repository"]["full_name"] == CFG["repository"] and run["event"] == "push")
check("provider.run_completed_success", run["status"] == "completed" and run["conclusion"] == "success")
check("provider.sole_job", jobs["total_count"] == 1 and len(jobs["jobs"]) == 1)
job = jobs["jobs"][0]
check("provider.job_identity", job["id"] == CFG["actual"]["job_id"]
      and job["run_id"] == run["id"] and job["run_attempt"] == 1
      and job["head_sha"] == run["head_sha"] and job["head_branch"] == CFG["branch"])
check("provider.job_completed_success", job["status"] == "completed" and job["conclusion"] == "success")
check("provider.all_steps_success", all(x["status"] == "completed" and x["conclusion"] == "success"
      for x in job["steps"]))
step_by_number = {x["number"]: x for x in job["steps"]}
check("provider.bootstrap_runtime_native_preservation_upload", all(i in step_by_number for i in (3, 4, 5, 6, 7))
      and "sixty-two-input bootstrap" in step_by_number[3]["name"]
      and "previously exported runtime" in step_by_number[4]["name"]
      and "one complete original17/14/five endpoint" in step_by_number[5]["name"]
      and "Preserve every actual input" in step_by_number[6]["name"]
      and "upload-artifact" in step_by_number[7]["name"])
check("provider.timeline", moment(job["started_at"]) <= moment(step_by_number[5]["started_at"])
      < moment(step_by_number[5]["completed_at"]) <= moment(job["completed_at"])
      <= moment(run["updated_at"]))
custody = metadata["TRANSPORT_AND_ORIGINAL_CUSTODY.json"]
check("custody.actual_execution_identity", all(custody["actual"][k] == v for k, v in CFG["actual"].items())
      and custody["actual"]["branch"] == CFG["branch"]
      and custody["actual"]["workflow_path"] == CFG["workflow"]
      and custody["actual"]["status"] == "completed" and custody["actual"]["conclusion"] == "success")
claim = custody["actual"]["execution_claim"]
check("custody.actual_live_execution_claim", claim["taskId"] == "p196-r64-fourteen62-incoming21-normalization-native-62-1-1"
      and claim["agentNumber"] == 64 and claim["owner"] == "bowen" and claim["fence"] == 2
      and claim["status"] == "active" and claim["resultEventId"] is None
      and claim["updatedAt"] <= moment(job["started_at"])
      and moment(job["completed_at"]) < claim["expiresAt"])
check("custody.execution_claim_same_fence_as_preactivation",
      all(claim[k] == CFG["preexecution_claim"][k] for k in ("taskId", "agentNumber", "owner", "fence")))
check("custody.honest_original_counts", all(custody["counts"][k] == v
      for k, v in {"LOG": 1, "ART": 2, "decoder": 0, "verifier": 0}.items())
      and custody["actual"]["original_counts"] == {"LOG": 1, "ART": 2, "decoder": 0, "verifier": 0})
check("custody.log_unavailable_not_reconstructed", custody["log"]["request_dispatched"] is True
      and "unknown" in custody["log"]["body_custody"] and custody["log"]["repeat_forbidden"] is True
      and custody["synthetic_joblog_forbidden"] is True and custody["synthetic_job_log"] is False
      and custody["compact_log_decoder_used"] is False)
err = metadata["PROVIDER_ARTIFACT_FIRST_ERROR.json"]
check("custody.first_artifact_explicit_timeout", err["isError"] is True
      and len(err["content"]) == 1 and err["content"][0]["type"] == "text"
      and "MCP request timed out" in err["content"][0]["text"]
      and custody["artifact"]["first_request"] == {"dispatched": True,
          "result": "MCP request timed out", "file_reference_received": False, "bytes_received": False})
check("custody.second_artifact_bounded_recovery", custody["artifact"]["retry"]["reserved"] is True
      and custody["artifact"]["retry"]["dispatched"] is True
      and custody["artifact"]["retry"]["maximum_provider_calls"] == 2
      and custody["artifact"]["retry"]["result"] == "success; reusable reference returned; exact outer bytes downloaded once"
      and custody["native_reexecution"] is False and custody["accepted_count"] == 62
      and custody["P196"] == "UNDECIDED")
arts = metadata["PROVIDER_ARTIFACT_METADATA.json"]["artifacts"]
check("provider.sole_named_artifact", len(arts) == 1 and arts[0]["id"] == 18007066040)
art = arts[0]
check("provider.artifact_identity", art["name"] == "f86-fourteen-three-nine-seven-twentieth-fourteen-52185905900-1"
      and art["size_in_bytes"] == CFG["outer"]["bytes"]
      and art["digest"] == "sha256:" + CFG["outer"]["sha256"]
      and art["workflow_run"]["id"] == run["id"]
      and art["workflow_run"]["head_sha"] == run["head_sha"]
      and art["workflow_run"]["head_branch"] == CFG["branch"])
check("custody.received_full_archive", custody["artifact"]["received"]["bytes"] == CFG["outer"]["bytes"]
      and custody["artifact"]["received"]["sha256"] == CFG["outer"]["sha256"]
      and custody["artifact"]["received"]["inner_bytes"] == CFG["inner"]["bytes"]
      and custody["artifact"]["received"]["inner_sha256"] == CFG["inner"]["sha256"]
      and custody["artifact"]["received"]["members"] == 5125
      and custody["artifact"]["received"]["uncompressed_bytes"] == 449026482)

own_bytes = (HERE / "COMPLETE_ORIGINAL_MEMBER_INVENTORY.json").read_bytes()
root_bytes = (ROOT / "ORIGINAL_ARCHIVE_INVENTORY.json").read_bytes()
check("inventory.independent_saved_bytes", same_pin(fp(own_bytes), CFG["own_inventory_pin"]))
check("inventory.immutable_root_whole_bytes", same_pin(fp(root_bytes), CFG["root_inventory_pin"])
      and fp(root_bytes)["git_blob_sha1"] == published["ORIGINAL_ARCHIVE_INVENTORY.json"])
own = json.loads(own_bytes)
root = json.loads(root_bytes)
def own_row(x):
    return (x["path"], x["bytes"], x["sha256"], x["git_blob_sha1"], x["crc32"],
            x["original_zip_mode_raw"], x["original_permission_mode"])
def root_row(x):
    return (x["path"], x["bytes"], x["sha256"], x["git_blob_sha1"], x["crc32"],
            x["mode_raw"], int(x["mode"], 8))
check("inventory.all_5125_exact_rows", len(own) == len(root["members"]) == root["member_count"] == 5125
      and sorted(map(own_row, own)) == sorted(map(root_row, root["members"]))
      and sum(x["bytes"] for x in own) == root["total_uncompressed_bytes"] == 449026482)
whole.append({"path": "ORIGINAL_ARCHIVE_INVENTORY.json", **fp(root_bytes),
              "coverage": "complete local bytes match complete saved Git body; all independent member rows joined"})
selected = json.loads((HERE / "SELECTED_ORIGINAL_MEMBERS.json").read_text())
of = metadata["ORIGINAL_FILES.json"]
check("selected.exact_nine_physical_members", len(selected) == len(of["files"]) == 9
      and sorted(map(own_row, selected)) == sorted(map(root_row, of["files"])))
check("selected.origin_and_complete_archive", of["origin_artifact"] == art["id"]
      and of["outer_sha256"] == CFG["outer"]["sha256"] and of["inner"] == CFG["inner"]
      and of["synthetic_job_log"] is False and of["native_acceptance_claimed"] is False
      and of["all_archive_members_checked"] == 5125)
texts = [x for x in selected if not x["path"].endswith(".olean")]
check("selected.exact_eight_text_carriers", len(texts) == 8
      and all(published.get(x["path"]) == x["git_blob_sha1"] for x in texts))
whole.extend({**{k: x[k] for k in ("path", "bytes", "sha256", "git_blob_sha1")},
              "coverage": "complete true original member read in the single archive pass; immutable Git blob equality"}
             for x in texts)
encoding = metadata["NEW_OBJECT_ENCODING.json"]
check("object.encoding_original_identity", encoding["encoding"] == "gzip+base64-split-text"
      and encoding["original_bytes"] == CFG["object"]["bytes"]
      and encoding["original_sha256"] == CFG["object"]["sha256"]
      and encoding["original_git_blob_sha1"] == CFG["object"]["git_blob_sha1"]
      and encoding["original_mode"] == "100644"
      and encoding["original_path"] == [x["path"] for x in selected if x["path"].endswith(".olean")][0])
check("object.encoding_manifest_local_exact", same_pin(fp((ROOT / "NEW_OBJECT_ENCODING.json").read_bytes()),
      CFG["metadata"]["NEW_OBJECT_ENCODING.json"]["pin"]))
check("object.exact_15_part_paths", len(encoding["parts"]) == 15
      and [x["path"] for x in encoding["parts"]] == ["object_segments/part-%04d.txt" % i for i in range(15)])
chunks = []
for row in encoding["parts"]:
    b = (ROOT / row["path"]).read_bytes()
    p = fp(b)
    check("object.whole_segment:" + row["path"], same_pin(p, row)
          and p["git_blob_sha1"] == published.get(row["path"]) and row["mode"] == "100644"
          and b.endswith(b"\n") and b.count(b"\n") == 1 and b.count(b"\r") == 0)
    chunks.append(b[:-1])
    whole.append({"path": row["path"], **p,
                  "coverage": "complete saved local segment, joined to immutable Git blob; not a provider acquisition"})
b64 = b"".join(chunks)
compressed = base64.b64decode(b64, validate=True)
check("object.strict_base64_compressed_identity", len(b64) == encoding["base64_characters"]
      and len(compressed) == encoding["compressed_bytes"]
      and hashlib.sha256(compressed).hexdigest() == encoding["compressed_sha256"])
if not checks[-1]["passed"]:
    raise RuntimeError("Compressed object identity failed before gzip")
obj = gzip.decompress(compressed)
check("object.reconstructed_exact_original", same_pin(fp(obj), CFG["object"])
      and fp(obj)["git_blob_sha1"] == encoding["original_git_blob_sha1"])
check("whole.custody_all32_covered", len(whole) == 32 and len({x["path"] for x in whole}) == 32
      and {x["path"]: x["git_blob_sha1"] for x in whole} == published)
graph = CFG["expected_graph"]
edges = [d for deps in graph.values() for d in deps]
check("graph.exact_63_100_5", len(graph) == 63
      and sum(x.startswith("P196.") for x in edges) == 100
      and sum(x.startswith("Std") for x in edges) == 5
      and len(edges) == 105)
check("scope.full_original_boundary", core["scope"] == {"accepted_inputs": 62, "new_modules": 1,
      "new_endpoints": 1, "native_stages": 3}
      and core["original_binders"] == 17 and core["original_premises"] == 14
      and core["original_conclusion_implications"] == 5
      and core["limits"] == {"memory_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864})
failed = [x for x in checks if not x["passed"]]
report = {"schema": 1, "status": "PASS_IMMUTABLE_ARTIFACT_CUSTODY_AND_TERMINAL_JOINS" if not failed else "REJECTED_CUSTODY_JOIN",
          "check_count": len(checks), "failed": failed, "checks": checks,
          "custody_commit": CFG["custody_commit"], "custody_root": CFG["custody_root"],
          "custody_readback": CFG["readback_commit"], "actual": CFG["actual"],
          "all32_complete_bodies": whole, "independent_inventory_pin": fp(own_bytes),
          "root_inventory_pin": fp(root_bytes), "all5125_inventory_rows_exact": not any(
              x["check"] == "inventory.all_5125_exact_rows" and not x["passed"] for x in checks),
          "reconstructed_object": fp(obj), "compressed_object": fp(compressed),
          "graph": {"nodes": 63, "project_edges": 100, "Std_edges": 5},
          "original_counts": {"LOG": 1, "ART": 2, "compact_decoder": 0, "log_verifier": 0},
          "reviewer_counts": {"artifact_core_review": 1, "bounded_custody_join": 1,
              "saved_object_carrier_decompression": 1, "provider_requests": 0,
              "compact_decoder": 0, "log_verifier": 0, "Lean": 0, "native": 0, "historical_suites": 0},
          "log_body_custody": "unknown; original slot consumed; no synthetic stdout",
          "accepted_pool_before": 62, "root_admission": "PENDING_ROOT_ACTION",
          "qualification": "All 62 old objects are bound by original snapshot/postcheck receipts and preserved encoded/bootstrap records, not by 62 direct .olean archive members. The single new .olean is physically present and independently reconstructed from immutable Git segments."}
put("CUSTODY_JOIN_REPORT.json", report)
print(json.dumps({"status": report["status"], "check_count": len(checks), "failed": failed,
                  "complete_custody_bodies": len(whole), "object": fp(obj)}))
