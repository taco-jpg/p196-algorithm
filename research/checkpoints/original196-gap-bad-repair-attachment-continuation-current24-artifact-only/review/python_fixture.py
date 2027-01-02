"""Inert metadata fixture; not executed by the author.
Executes only the two selected controller metadata functions with an in-memory
commit map. It never invokes Python controller main, Lean, subprocess, HTTP,
a connector, an archive, or a source/ref mutation.
"""
import ast
import json
import re
import sys
from pathlib import Path

controller = Path(sys.argv[1]).read_text()
fixture = json.loads(Path(sys.argv[2]).read_text())
tree = ast.parse(controller)
selected = [node for node in tree.body
            if isinstance(node, ast.FunctionDef)
            and node.name in ("current_entry_path", "root_file_creation_authority")]
assert len(selected) == 2
body = ast.Module(body=selected, type_ignores=[])
manifest_bytes = fixture["manifest_utf8"].encode("utf-8")
manifest_identity = fixture["manifest_identity"]
output = fixture["rendered"]
commits = {s["full_creation_commit"]["sha"]: s["full_creation_commit"]
           for s in fixture["original_successes"]}

class ManifestBytes:
    def read_bytes(self):
        return manifest_bytes

def identity(raw):
    assert raw == manifest_bytes
    return manifest_identity

def exact_commit_stub(path, timeout=120):
    assert path.startswith("/commits/")
    return commits[path.removeprefix("/commits/")]

cfg = fixture["configuration"]
ns = {"json": json, "re": re, "REPO": "taco-jpg/p196-algorithm",
      "BRANCH": "main", "RUN": str(fixture["run"]["id"]),
      "HEAD": fixture["run"]["head_sha"], "api": exact_commit_stub,
      "ident": identity, "MANIFEST_PATH": ManifestBytes(),
      "TARGET_SOURCES": tuple(cfg["sources"]),
      "CONTINUED_SOURCES": tuple(cfg["continued"]),
      "GLOBAL_ENTRY_PREFIX": cfg["global_prefix"],
      "CONTINUATION_PREFIX": cfg["continuation_prefix"],
      "ROOT_ADMISSION_BEGIN": cfg["admission_begin"],
      "ROOT_ADMISSION_END": cfg["admission_end"],
      "ZERO_ENTRY_POLICY": fixture["policy"],
      "LIVE_ANCHOR_BODY": output["raw_admission"]}
exec(compile(body, "<exact-two-metadata-functions>", "exec"), ns)
assert len(cfg["sources"]) == 4 and len(cfg["continued"]) == 1
assert [len(f["binding"]) for f in output["files"]] == [31, 31, 36, 31]
assert len(output["admission"]) == 8
for f in output["files"]:
    target = {"source": f["binding"]["source"]}
    assert ns["current_entry_path"](target) == f["path"]
    actual = ns["root_file_creation_authority"](target, f["content_identity"])
    assert actual["commit"] == commits[actual["commit"]]["sha"]
    assert actual["single_added_file_commit_verified"] is True

original = json.loads(json.dumps(output["admission"]))
def rejected(change):
    value = json.loads(json.dumps(original))
    change(value)
    ns["LIVE_ANCHOR_BODY"] = (cfg["admission_begin"] + "\n"
        + json.dumps(value) + "\n" + cfg["admission_end"])
    f = output["files"][0]
    try:
        ns["root_file_creation_authority"]({"source": f["binding"]["source"]},
                                          f["content_identity"])
    except (RuntimeError, ValueError, KeyError, TypeError):
        return
    raise AssertionError("Malformed actual metadata admission was accepted")

rejected(lambda v: v["entries"].append(v["entries"][0]))
rejected(lambda v: v["entries"][0].update(source_git_blob="0" * 40))
rejected(lambda v: v.update(run_id=int(v["run_id"])))
rejected(lambda v: v.pop("zero_entry_adoption"))
rejected(lambda v: v["entries"][0]["request"].update(sha_argument_supplied=True))
rejected(lambda v: v["entries"][0]["response"].update(extra=True))
print(json.dumps({"status": "METADATA_FIXTURE_PASS", "bindings": 4,
                  "field_counts": [31, 31, 36, 31],
                  "admission_fields": 8, "negative_cases": 6,
                  "native_processes": 0, "network_requests": 0}))
