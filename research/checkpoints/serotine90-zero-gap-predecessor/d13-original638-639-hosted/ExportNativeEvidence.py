#!/usr/bin/env python3
"""Copy original D13 receipts and accepted new objects; never invoke proof tools."""
import base64
import gzip
import hashlib
import json
import pathlib
import sys

def ident(data):
    return {"bytes": len(data), "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(), "sha256": hashlib.sha256(data).hexdigest()}

root = pathlib.Path(sys.argv[1]).resolve()
manifest_bytes = pathlib.Path(sys.argv[2]).read_bytes()
manifest = json.loads(manifest_bytes)
copied = []
def read_member(relative, maximum=33554432):
    value = pathlib.PurePosixPath(relative)
    if value.is_absolute() or ".." in value.parts or "\\" in relative:
        raise RuntimeError("Invalid original relative evidence path")
    path = root / pathlib.Path(*value.parts)
    if path.is_symlink() or not path.resolve(strict=True).is_relative_to(root) or not path.is_file():
        raise RuntimeError("Invalid evidence member: " + relative)
    if path.stat().st_size > maximum:
        raise RuntimeError("Original evidence exceeds bounded data-copy size")
    return path.read_bytes()

def emit_text(relative):
    data = read_member(relative)
    text = data.decode("utf-8", errors="strict")
    if text.encode("utf-8") != data:
        raise RuntimeError("Original evidence is not roundtrip UTF8")
    row = {"path": relative, "identity": ident(data), "text": text}
    copied.append({"path": relative, "identity": row["identity"]})
    print("P196_NATIVE_TEXT " + json.dumps(row, sort_keys=True), flush=True)
    return data

if not root.is_dir() or not (root / "RESULT.json").is_file():
    print("P196_NATIVE_CUSTODY " + json.dumps({
        "schema": "p196.d13-original-hosted-log-custody.v1",
        "status": "NO_CONTROL_RECEIPT_OUTCOME_UNCONFIRMED",
        "exporter_native_calls": 0, "original_files_modified": 0}), flush=True)
    raise SystemExit(0)

control = json.loads(read_member("RESULT.json"))
if control["manifest"] != ident(manifest_bytes):
    raise RuntimeError("Control manifest identity differs")
for relative in ("Manifest.json", "RESULT.json", "SETUP_STAGES.json",
                 "EXECUTION_PLAN_BINDING.json", "RESTORED_PROVIDERS.json",
                 "RESTORATION_SELECTION.json", "originals/PLAN638.json",
                 "originals/PLAN639.json", "originals/CLOSURE461.json",
                 "originals/CLOSURE465.json", "originals/Main64RESULT.json",
                 "native/PLAN.json", "native/CLOSURE.json",
                 "logs/original-d13-driver.log"):
    if (root / relative).is_file():
        emit_text(relative)
state_path = root / "native" / "STATE.json"
if not state_path.is_file():
    print("P196_NATIVE_CUSTODY " + json.dumps({
        "schema": "p196.d13-original-hosted-log-custody.v1",
        "status": "NO_ORIGINAL_STATE_RECEIPT_OUTCOME_UNCONFIRMED",
        "exporter_native_calls": 0, "original_files_modified": 0,
        "source_commit": control.get("source_commit"), "members": copied}), flush=True)
    raise SystemExit(0)

state_bytes = emit_text("native/STATE.json")
state = json.loads(state_bytes)
original_plan_bytes = read_member("originals/PLAN639.json")
if ident(original_plan_bytes)["git_blob"] != manifest["original_plan"]["git_blob"]:
    raise RuntimeError("Original PLAN639 identity differs")
original_plan = json.loads(original_plan_bytes)
plan_bytes = read_member("native/PLAN.json")
plan = json.loads(plan_bytes)
if {k: v for k, v in plan.items() if k not in ("compiler", "checker")} != original_plan:
    raise RuntimeError("Derived execution plan changed an original field")
for key, relative in (("plan", "native/PLAN.json"), ("closure", "native/CLOSURE.json")):
    observed = ident(read_member(relative))
    if state[key] != {"bytes": observed["bytes"], "sha256": observed["sha256"]}:
        raise RuntimeError("Original STATE input binding differs")
if state["schema"] != "p196.d13.independent-native-result.v2" or len(state["records"]) > 4:
    raise RuntimeError("Unexpected original native record schema or count")
accepted_by_index = {row["index"]: row for row in control["accepted_new_modules"]}
objects = []
stage_names = ["strict_compile", "official_same_object_replay", "imported_types_and_axioms"]
for index, record in enumerate(state["records"]):
    target = manifest["records"][index]
    if record["index"] != target["index"] or record["module"] != target["module"] or record["source_blob"] != target["source"]["blob"]:
        raise RuntimeError("Original target order or source locator differs")
    if record["source"] != {"bytes": target["source"]["bytes"], "sha256": target["source"]["sha256"]}:
        raise RuntimeError("Original source identity differs")
    if [s["stage"] for s in record["stages"]] != stage_names[:len(record["stages"])]:
        raise RuntimeError("Original native stage order differs")
    for stage in record["stages"]:
        if "log_path" in stage:
            relative = "native/" + stage["log_path"]
            raw = read_member(relative)
            observed = ident(raw)
            if stage["log"] != {"bytes": observed["bytes"], "sha256": observed["sha256"]}:
                raise RuntimeError("Original stage log does not match its receipt")
            emit_text(relative)
    if record["status"] != "STRICT_REPLAY_IMPORTED_AUDIT_PASSED":
        continue
    if control.get("protected_inputs_unchanged") is not True or index not in accepted_by_index:
        raise RuntimeError("No completed wrapper custody check for this passed original record")
    if len(record["stages"]) != 3 or any(s["status"] != "PASSED" or s["exit_code"] != 0 or s["wall_timeout"] is not False for s in record["stages"]):
        raise RuntimeError("Incomplete original three-gate acceptance")
    if record["endpoints"] != target["endpoints"] or set(record["axioms"]) != set(target["endpoints"]):
        raise RuntimeError("Original complete endpoint set differs")
    if any(set(a) - set(manifest["accepted_axioms"]) for a in record["axioms"].values()):
        raise RuntimeError("Unexpected original axiom")
    relative = "native/lib/" + target["module"].replace(".", "/") + ".olean"
    raw = read_member(relative, 67108864)
    observed = ident(raw)
    pair = {"bytes": observed["bytes"], "sha256": observed["sha256"]}
    if record["object"] != pair or accepted_by_index[index]["object"] != observed or record["same_object"] is not True:
        raise RuntimeError("Original accepted object differs")
    if record["stages"][0]["object_before"] is not None or any(s["object_after"] != pair for s in record["stages"]) or any(s["object_before"] != pair for s in record["stages"][1:]):
        raise RuntimeError("Original object stage identities differ")
    transport = base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii") + "\n"
    transport_bytes = transport.encode("ascii")
    if len(transport_bytes) > 33554432:
        raise RuntimeError("Original object transport exceeds bounded data-copy size")
    row = {"index": index, "module": target["module"], "path": relative,
           "identity": observed, "encoding": "gzip+base64",
           "transport_identity": ident(transport_bytes),
           "source": target["source"], "audit": target["audit"],
           "original_state": ident(state_bytes)}
    objects.append(row)
    print("P196_NATIVE_OBJECT " + json.dumps(dict(row, text=transport), sort_keys=True), flush=True)
print("P196_NATIVE_CUSTODY " + json.dumps({
    "schema": "p196.d13-original-hosted-log-custody.v1",
    "original_state_status": state["status"],
    "exporter_native_calls": 0, "original_files_modified": 0,
    "accepted_dependencies_reexported": 0, "source_commit": control["source_commit"],
    "original_state": ident(state_bytes), "members": copied, "new_objects": objects,
    "observed_original_stages": sum(len(r["stages"]) for r in state["records"])},
    sort_keys=True), flush=True)
