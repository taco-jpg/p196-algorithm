#!/usr/bin/env python3
"""Copy original native evidence to the existing job log; never invoke proof tools."""
import base64
import gzip
import hashlib
import json
import pathlib
import sys

def ident(data):
    return {"bytes": len(data), "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(), "sha256": hashlib.sha256(data).hexdigest()}

root = pathlib.Path(sys.argv[1]).resolve(strict=True)
manifest = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
def read_member(relative, maximum):
    path = root / relative
    if path.is_symlink() or not path.resolve(strict=True).is_relative_to(root) or not path.is_file():
        raise RuntimeError("Invalid evidence member: " + str(relative))
    if path.stat().st_size > maximum:
        raise RuntimeError("Evidence member exceeds bounded copy size")
    return path.read_bytes()


def export_target(ordinal, target):
    receipt_path = root / ("native/" + str(ordinal) + "/RESULT.json")
    if not receipt_path.is_file():
        print("P196_NATIVE_CUSTODY " + json.dumps({"status": "NO_NATIVE_RECEIPT", "native_calls": 0}), flush=True)
        return
    raw_receipt = read_member(("native/" + str(ordinal) + "/RESULT.json"), 2097152)
    receipt = json.loads(raw_receipt)
    if receipt["module"] != target["module"]:
        raise RuntimeError("Wrong original module")
    for name in ("source", "audit"):
        actual = receipt[name]["identity"]
        expected = target[name]
        if any(actual[k] != expected[k] for k in ("bytes", "git_blob", "sha256")):
            raise RuntimeError("Original " + name + " identity differs")
    members = [("native/" + str(ordinal) + "/RESULT.json"), ("logs/existing-three-gate-driver-" + str(ordinal) + ".log")]
    for stage in receipt["stages"]:
        name = stage["stage"]
        if name not in ("compile", "official-replay", "imported-full-audit"):
            raise RuntimeError("Unknown original stage")
        members.extend(["native/" + str(ordinal) + "/" + name + ".json", "native/" + str(ordinal) + "/" + name + ".log"])
        raw_log = read_member("native/" + str(ordinal) + "/" + name + ".log", 2097152)
        if ident(raw_log) != stage["log"]["identity"]:
            raise RuntimeError("Original log does not match receipt")
    copied = []
    for relative in members:
        data = read_member(relative, 2097152)
        text = data.decode("utf-8", errors="strict")
        if text.encode("utf-8") != data:
            raise RuntimeError("Non-roundtrip UTF8")
        row = {"path": relative, "identity": ident(data), "text": text}
        copied.append({"path": relative, "identity": row["identity"]})
        print("P196_NATIVE_TEXT " + json.dumps(row, sort_keys=True), flush=True)
    object_pin = None
    if receipt["status"] == "PASS":
        object_path = pathlib.Path(receipt["object"]["path"])
        if not object_path.resolve(strict=True).is_relative_to(root):
            raise RuntimeError("Object outside original evidence")
        relative = str(object_path.relative_to(root))
        data = read_member(relative, 33554432)
        if ident(data) != receipt["object"]["identity"]:
            raise RuntimeError("Original accepted object changed")
        transport = base64.b64encode(gzip.compress(data, mtime=0)).decode("ascii") + "\n"
        transport_bytes = transport.encode("ascii")
        if len(transport_bytes) > 4194304:
            raise RuntimeError("Object transport exceeds bounded copy size")
        object_pin = {"path": relative, "identity": ident(data), "encoding": "gzip+base64", "transport_identity": ident(transport_bytes)}
        print("P196_NATIVE_OBJECT " + json.dumps(dict(object_pin, text=transport), sort_keys=True), flush=True)
    print("P196_NATIVE_CUSTODY " + json.dumps({"schema": "p196.native-original-log-custody.v1", "module": target["module"], "ordinal": ordinal, "native_calls": 0, "original_files_modified": 0, "source_commit": receipt["source_commit"], "members": copied, "object": object_pin}, sort_keys=True), flush=True)

for ordinal, target in enumerate(manifest["targets"]):
    export_target(ordinal, target)
