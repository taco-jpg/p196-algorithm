"""Freeze operations sources only after one separately reviewed actual context.
This inert template writes no workflow under .github, no ref, no proof receipt,
and no constructor output. It invokes no encoder, control, solver or Lean code.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat

ACTUAL_CONTEXT_SHA256 = "1e25cad12e01964d508f978bf7e99212e86c80645ab45161f87a7e33c57d4103"
ACTUAL_CONTEXT_REVIEW_SHA256 = "0cd4e20c466f44e754077a5e4d3957825ce143053b6597fe8c0249dc26b5072b"
TEMPLATE_PINS = json.loads(r'''[
  {
    "path": "prepare.py.template",
    "sha256": "365c3feac159df8ff6a824c44dbe0e8b36446d9c97bbbcf2ae2afc3fe5457d86",
    "bytes": 13438
  },
  {
    "path": "launch.py.template",
    "sha256": "b4da53583b2b3abcce8863b22bc21d1c0b14c685491f69ccc4f99d2edf467f3f",
    "bytes": 23635
  },
  {
    "path": "intake_preparation.py.template",
    "sha256": "d6585b109930964f38256f82339c6b55ace095cd6bdd29fb961e575e230324e0",
    "bytes": 40580
  },
  {
    "path": "operations_support.py.template",
    "sha256": "d77145a41e4af0733eaed1d431f39722b782e68bdcca93e473e58ed588404276",
    "bytes": 26318
  },
  {
    "path": "manifest.unbound.json",
    "sha256": "c5495777a795a4f07c3ecdb99472c108023fc08adab9f5019d2f147ee5403b22",
    "bytes": 7422
  },
  {
    "path": "workflow_drafts/research-41ada-direct36-strengthened-profile-construct.yml.template",
    "sha256": "22e625dbd0ecab19ec0368ffe278a6b2dd1273a9d1559495d55a3dd9096f2b43",
    "bytes": 4236
  },
  {
    "path": "workflow_drafts/research-41ada-direct36-strengthened-profile-prepare.yml.template",
    "sha256": "e2b063696d17d16fd5a5a4a06add854af77fd4f6be03e4b48f1567bed9165802",
    "bytes": 3760
  }
]''')
TEMPLATE_SUPPORT_SHA256 = "d77145a41e4af0733eaed1d431f39722b782e68bdcca93e473e58ed588404276"
CORE_MANIFEST_SHA256 = "d0bf33c11b33642a9bfab877e27bad775e29c832be00e1a55c35878771bfe460"
OLD_GUARD = "b2574665749b31ec02996c939cf4f27957a778f359d28385f42d403b16b9dff6"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def is_sha(value):
    return type(value) is str and len(value) == 64 and all(c in "0123456789abcdef" for c in value)

def enc(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()

def read_json(raw):
    def pairs(rows):
        out = {}
        for key, value in rows:
            need(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    def reject(value):
        raise ValueError("Nonfinite JSON: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)

def safe(root, name):
    need(type(name) is str and name and "\\" not in name and "\x00" not in name, "Literal path required")
    p = Path(name)
    need(not p.is_absolute() and p.as_posix() == name and ".." not in p.parts, "Unsafe path")
    root = Path(root).resolve(); target = root / p
    for item in [target, *target.parents]:
        if item == root:
            break
        need(not item.is_symlink(), "Symlink in exact metadata/source path")
    need(target.resolve().is_relative_to(root), "Escaping path")
    return target

def exact(root, row):
    need(type(row) is dict and set(row) == {"path", "bytes", "sha256"} and
         type(row["bytes"]) is int and row["bytes"] >= 0 and is_sha(row["sha256"]),
         "Exact literal file row required")
    p = safe(root, row["path"])
    need(p.is_file() and stat.S_ISREG(p.stat().st_mode) and p.stat().st_size == row["bytes"],
         "Missing exact regular input")
    data = p.read_bytes()
    need(len(data) == row["bytes"] and sha(data) == row["sha256"], "Input bytes changed")
    return data

def put(root, name, data):
    p = safe(root, name)
    need(not p.exists(), "Refuse output overwrite")
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("xb") as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()

def replace_one(raw, before, after):
    need(raw.count(before) == 1 and before != after, "Unique source literal required")
    changed = raw.replace(before, after, 1)
    need(changed.count(after) == 1 and changed.replace(after, before, 1) == raw, "Exact inverse failed")
    return changed

def main():
    # Both actual literals must be filled and source-reviewed before even input reads.
    need(is_sha(ACTUAL_CONTEXT_SHA256) and is_sha(ACTUAL_CONTEXT_REVIEW_SHA256),
         "UNBOUND: actual context and independent context review are absent")
    parser = argparse.ArgumentParser()
    parser.add_argument("--templates", required=True, type=Path)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--context", required=True, type=Path)
    parser.add_argument("--context-review", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    need(not args.output.exists() and not args.output.is_symlink(), "Use a new bounded metadata directory")
    context_raw = args.context.read_bytes(); review_raw = args.context_review.read_bytes()
    need(sha(context_raw) == ACTUAL_CONTEXT_SHA256 and sha(review_raw) == ACTUAL_CONTEXT_REVIEW_SHA256,
         "Actual binding/context-review bytes differ")
    ctx, review = read_json(context_raw), read_json(review_raw)
    need(ctx.get("schema") == "p196-strengthened-native-operations-context-v1" and
         ctx.get("status") == "BOUND_ACTUAL_FIVE_PROOFS_CONTROLS_AND_COPY" and
         ctx.get("native_dispatch_requires_original_preparation") is True and
         is_sha(ctx.get("primary_sha256", {}).get("joint_witness")) and
         type(ctx.get("source_files")) is int and ctx["source_files"] >= 268 and
         type(ctx.get("source_groups")) is int and ctx["source_groups"] == 50,
         "Only an actual complete same-witness binding may be frozen")
    need(review.get("schema") == "p196-strengthened-native-operations-context-review-v1" and
         review.get("status") == "PASS_ACTUAL_STRENGTHENED_NATIVE_OPERATIONS_CONTEXT" and
         review.get("context_sha256") == ACTUAL_CONTEXT_SHA256 and
         review.get("all_five_actual_proofs_accepted") is True and
         review.get("original_controls_reused_without_repetition") is True and
         review.get("metadata_copy_readback_accepted") is True and
         review.get("source_only_review") is True and
         enc(review.get("primary_sha256")) == enc(ctx["primary_sha256"]),
         "Independent actual context review is required")
    for key in ("Lean_calls", "checker_calls", "control_calls", "solver_calls", "native_queries"):
        need(type(review.get(key)) is int and review[key] == 0, "Context review must be metadata-only")
    templates = {row["path"]:exact(args.templates, row) for row in TEMPLATE_PINS}
    core_raw = safe(args.package, "operations_references/core_source_manifest.json").read_bytes()
    need(sha(core_raw) == CORE_MANIFEST_SHA256, "Canonical prospective source inventory differs")
    core = read_json(core_raw)
    expected = {row["path"]:{key:row[key] for key in ("path", "bytes", "sha256")} for row in core["files"]}
    need(len(expected) == len(core["files"]) == 268, "Wrong canonical source scope")
    need(set(ctx["enabled_sources"]) == {
        "dfa196_search/profile_strengthened_gate.py",
        "dfa196_search/direct36_strengthened_profile_binding.json",
        "dfa196_search/run_actual196_direct36_strengthened_profile.py"}, "Wrong enabled source roles")
    for name, row in ctx["enabled_sources"].items():
        need(row["path"] == name and is_sha(row["sha256"]) and row["sha256"] != OLD_GUARD,
             "Unbound enabled source")
        expected[name] = row
    for row in ctx["evidence_files"]:
        need(row["path"] not in expected and row["path"].startswith("dfa196_search/profile_strengthened_proof/"),
             "Evidence path overlaps the unchanged constructor")
        expected[row["path"]] = row
    need(len(expected) == ctx["source_files"], "Actual complete inventory count differs")
    source_rows = [expected[name] for name in sorted(expected)]
    for row in source_rows:
        exact(args.package / "source", row)
    identity_raw = exact(args.package, ctx["gate_identity"])
    identity = read_json(identity_raw)
    need(identity.get("status") == "PASS_BOUND_PROFILE_STRENGTHENED_FOUR_FAMILIES" and
         identity.get("modules") == 5 and identity.get("endpoints") == 29 and
         identity.get("logical_module_union") == 83 and
         enc(identity.get("primary_sha256")) == enc(ctx["primary_sha256"]),
         "Actual metadata identity differs")
    exact(args.package, ctx["copy_readback"])
    exact(args.package, ctx["integration_review"])
    bound_support = replace_one(templates["operations_support.py.template"],
        b"CONTEXT_SHA256 = None", ('CONTEXT_SHA256 = "' + ACTUAL_CONTEXT_SHA256 + '"').encode())
    outputs = {"operations_support.py":bound_support, "operations_context.json":context_raw,
               "operations_context_review.json":review_raw}
    literal_deltas = [{"path":"operations_support.py", "before":"CONTEXT_SHA256 = None",
                       "after":'CONTEXT_SHA256 = "' + ACTUAL_CONTEXT_SHA256 + '"'}]
    for name in ("prepare.py", "launch.py", "intake_preparation.py"):
        before = templates[name + ".template"]
        after = replace_one(before, TEMPLATE_SUPPORT_SHA256.encode(), sha(bound_support).encode())
        outputs[name] = after
        literal_deltas.append({"path":name, "before":TEMPLATE_SUPPORT_SHA256, "after":sha(bound_support)})
    manifest = read_json(templates["manifest.unbound.json"])
    manifest.update(status="SOURCE_READY_FOR_RUNTIME_PREPARATION",
        prepare_source_sha256=sha(outputs["prepare.py"]), operations_context_sha256=ACTUAL_CONTEXT_SHA256,
        profile_strengthened_lean_status="FULL_PASS_5_SOURCE_29_ENDPOINTS",
        profile_strengthened_copy_readback_sha256=ctx["copy_readback"]["sha256"],
        strengthened_gate_identity=identity, files=source_rows)
    outputs["manifest.json"] = json_bytes(manifest)
    for name, data in templates.items():
        if name.startswith("workflow_drafts/"):
            outputs[name.removesuffix(".template")] = data
    args.output.mkdir(parents=True, exist_ok=False)
    put(args.output, "started.json", json_bytes({
        "status":"BINDING_OPERATIONS_SOURCE_ONLY", "context_sha256":ACTUAL_CONTEXT_SHA256,
        "context_review_sha256":ACTUAL_CONTEXT_REVIEW_SHA256,
        "source_payloads_checked":len(source_rows), "target_calls":0,
        "active_workflow_files":0, "ref_writes":0}))
    for name, data in outputs.items():
        put(args.output, name, data)
    result = {"schema":"p196-strengthened-bound-operations-source-v1",
        "status":"BOUND_OPERATIONS_SOURCES_PENDING_COMPLETE_PACKET_REVIEW",
        "source_payloads_verified_in_input_package":source_rows,
        "source_payloads_copied_here":0,
        "literal_deltas":literal_deltas,
        "outputs":[{"path":name,"bytes":len(data),"sha256":sha(data)} for name,data in sorted(outputs.items())],
        "complete_packet_assembly_required":True,
        "independent_final_source_and_operations_review_required":True,
        "original_runtime_preparation_and_intake_required":True,
        "native_dispatch_allowed":False,
        "constructor_queries":0,"adapter_emissions":0,"compiler_calls":0,"checker_calls":0,
        "proof_replays":0,"control_calls":0,"solver_calls":0}
    put(args.output, "operations_binding_result.json", json_bytes(result))
    print(json.dumps({"status":result["status"],"source_files":len(source_rows),
                      "operations_files":len(outputs),"target_calls":0}), flush=True)

if __name__ == "__main__":
    main()
