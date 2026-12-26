"""Authenticate and attach the complete static f72e peer; no subject execution."""
from common import *

peer_root = BASE / "prefix_ports_repair_f72e_cap_peer"
expected = {
    "review.json": (8311, "21c7de077160b97cc533872f2c8dcc6063a207be8cc79b481872760add23697b"),
    "LOCAL_BINDING.json": (3391, "6e88416ab3fa4105c5d632a7960c1b51a5dbdf5d7da06c4bbdd35ab37bb99ec0"),
    "COMPLETE_PEER_MAP.json": (137400, "5b6acde9dc5ba8f56384e441c05dfffd5464365cad4e1846a1572aa0546434b8"),
}
for name, (size, digest) in expected.items():
    current = identity((peer_root / name).read_bytes())
    require(current["bytes"] == size and current["sha256"] == digest, "Exact Cap peer:" + name)

packet = read_json(peer_root / "COMPLETE_PEER_MAP.json")
require(set(packet["files"]) == {r["path"] for r in packet["manifest"]}, "Complete peer file set")
require(len(packet["files"]) == 15, "All fifteen peer texts")
for row in packet["manifest"]:
    value = packet["files"][row["path"]]
    pin = identity(value)
    require(value.encode() == (peer_root / row["path"]).read_bytes(), "Fresh peer path:" + row["path"])
    require(pin == {"bytes": row["bytes"], "sha256": row["sha256"], "git_blob": row["computed_git_blob"]}, "Peer manifest:" + row["path"])
binding = read_json(peer_root / "LOCAL_BINDING.json")
for row in binding["files"]:
    pin = identity(packet["files"][row["path"]])
    require(pin == {"bytes": row["bytes"], "sha256": row["sha256"], "git_blob": row["computed_git_blob"]}, "Full peer binding:" + row["path"])
report = read_json(peer_root / "review.json")
require(report["status"] == "PASS_INDEPENDENT_REPAIR_DELTA_WITH_ADOPTED_FULL_TAIL530", "Full peer PASS")
require(report["subject"]["sha256"] == identity(REPAIR)["sha256"], "Same exact repaired source")
require(report["validation"]["independent_static_checks"] == 225, "Independent225")
require(not report["open_objections"] and report["subject"]["source_corrections_requested"] == 0, "No source correction")
require(report["accepted_authority"]["count"] == 629 and report["accepted_authority"]["core_sha256"] == CORE_SHA, "Current629 source authority")
require(packet["files"]["adopted_tail530_review.json"] == text(BASE / "prefix_ports_repair54d/adopted_peers/original_prefix_ports_tail530.json"), "Complete Tail530 adopted unchanged")
require(report["independence"]["original_source_author"] == "left_cap_formalization", "Original authorship disclosed")
require(report["subject"]["native_status"] == "UNCOMPILED_SOURCE_ONLY" and not report["limits"]["resource_improvement_measured"], "Source-only boundary")

config = {
    "schema": "p196-native630-f72e-peer-attachment/v1",
    "report_relative": "prefix_ports_repair_f72e_cap_peer/review.json",
    "binding_relative": "prefix_ports_repair_f72e_cap_peer/LOCAL_BINDING.json",
    "report": identity((peer_root / "review.json").read_bytes()),
    "binding": identity((peer_root / "LOCAL_BINDING.json").read_bytes()),
    "complete_map_relative": "prefix_ports_repair_f72e_cap_peer/COMPLETE_PEER_MAP.json",
    "complete_map": identity((peer_root / "COMPLETE_PEER_MAP.json").read_bytes()),
    "portable_map_in_packet": "preparation/adopted_peers/f72e_complete_peer_map.json",
    "checks": 225,
    "complete_findings": len(report["complete_repair_findings"]),
    "complete_report_read": True,
    "all_15_peer_texts_freshly_bound": True,
    "original_Cap_authorship_disclosed": True,
    "full_independent_Tail530_adopted": True,
    "overlong_author_API_excerpt_clarified_without_author_or_source_change": True,
    "native_status": "UNCOMPILED_NO_MEASURED_RESOURCE_IMPROVEMENT",
    "no_subject_or_reviewer_validator_execution": True,
}
put("preparation/repair_peer_binding.json", config)
put("preparation/adopted_peers/f72e_complete_peer_map.json", text(peer_root / "COMPLETE_PEER_MAP.json"))
print(js({"attachment": config, "provider_source_unchanged": identity((ROOT / "provider/copy_original629_selected294.py").read_bytes())}))
