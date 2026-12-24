#!/usr/bin/env python3
"""Seal the fixed GuardedFactorization/GuardedT11Intake research packet."""
from pathlib import Path
import ast
import hashlib
import json
import shutil
import yaml

B = Path(__file__).resolve().parent
GAUGE = B.parents[1]
P = B / "payload/research/ci/serotine57_t5_guarded"
OLD = B.parent / "corewidth1/execution/artifact/controls/packet"
PARENT = "e576f44c1c4c3fe979f7837b7e9bc4a3d87d8ac5"
TOKEN = "__P196_MANIFEST_SHA256__"

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p): return json.loads(p.read_text())
def save(p, x):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(x, indent=2, sort_keys=True) + "\n")

sources = [
    ("GuardedFactorization", GAUGE / "GuardedFactorization.lean.txt",
     GAUGE / "consumers71/audits/GuardedFactorizationAudit.lean",
     "2ab88fd9cb00a795672190ed28b265d75cf142e7f7a8bc7c255b9344c1187c20",
     "d04d1d608a0218228afc148f971f0eccd37be4eae9b80adbcbef2a6614cb7313",
     ["guarded_factorization_unique", "common_exit_state_no_full_five_source", "common_exit_state_no_four_family_source"]),
    ("GuardedT11Intake", GAUGE / "GuardedT11Intake.lean.txt",
     GAUGE / "guarded_t11/audits/GuardedT11IntakeAudit.lean",
     "9c47e75ea01254fc9e672c506a7f8222ec3e894f1fe93ba23c4bc2b05dc02499",
     "ced6b73011c5acd9ab6e9b9b394e7fc15b1d8d60792a4af4d155c4ec693c6e8a",
     None),
]
targets = []
for short, src, audit, src_pin, audit_pin, names in sources:
    assert sha(src) == src_pin and sha(audit) == audit_pin
    for kind, original in [("sources", src), ("audits", audit)]:
        dest = P / kind / (short + ("Audit.lean.txt" if kind == "audits" else ".lean.txt"))
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, dest)
    import re
    audited = re.findall(r"(?m)^#print axioms (\S+)\s*$", audit.read_text())
    if names is not None:
        assert audited == ["X07FiveReturnFullGauge." + n for n in names]
    assert len(audited) == (3 if short == "GuardedFactorization" else 2)
    module = "P196.X07FiveReturnFullGauge." + short
    targets.append({"module": module, "source_path": "lean/" + module.replace(".", "/") + ".lean",
        "packet_source_path": "sources/" + short + ".lean.txt", "source_bytes": src.stat().st_size,
        "source_sha256": src_pin, "audit_path": "audits/" + short + "Audit.lean.txt",
        "audit_sha256": audit_pin, "endpoints": audited, "predicate_type_and_body_print": None})
scalar_root = GAUGE / "consumers71/scalar_51661280781"
shutil.copyfile(scalar_root / "intake.json", P / "scalar-intake.json")
assert sha(P / "scalar-intake.json") == "2bd4ae81edab248399ab4adef2730b4fba588a26bcade430e48f63e7fe5a684f"
for original in sorted((scalar_root / "upstream").glob("*.json")):
    dest = P / "scalar-upstream" / original.name
    dest.parent.mkdir(exist_ok=True)
    shutil.copyfile(original, dest)

old = yaml.safe_load((OLD / "workflow.template.yml").read_text())
old_job = old["jobs"]["standalone-core-width"]
old_steps = {s.get("id"): s for s in old_job["steps"]}
workflow = {"name": "P196 Serotine57 guarded physical-state and T11 intake verification",
    "on": {"push": {"branches": ["ci/serotine57-t5-gauge"],
        "paths": ["research/ci/serotine57_t5_guarded/**", ".github/workflows/serotine57-t5-gauge-verify.yml"]}},
    "permissions": old["permissions"], "concurrency": old["concurrency"], "jobs": {}}
job = {"runs-on": "ubuntu-24.04", "timeout-minutes": 85,
       "env": dict(old_job["env"], P196_PACKET_PATH="research/ci/serotine57_t5_guarded",
                   P196_PUBLICATION_PARENT=PARENT, P196_EXPECTED_MANIFEST_SHA256=TOKEN), "steps": []}
workflow["jobs"]["standalone-guarded-t11"] = job
for step in old_job["steps"]:
    ident = step.get("id")
    if ident in {"fresh38_download", "common2_download"}:
        if ident == "fresh38_download":
            job["steps"].append({"name": "Download the immutable accepted Core and Width artifact",
                "id": "core_download", "uses": "actions/download-artifact@v4",
                "with": {"artifact-ids": 17802965868, "run-id": 51670841923,
                    "repository": "taco-jpg/p196-algorithm", "github-token": "${{ github.token }}",
                    "merge-multiple": True, "path": "${{ runner.temp }}/serotine57-guarded-core"}})
        continue
    step = json.loads(json.dumps(step))
    if ident not in {"toolchain", "checker"}:
        for key in ("run", "name"):
            if key in step:
                step[key] = step[key].replace("serotine57-corewidth", "serotine57-guarded").replace("serotine57_t5_corewidth", "serotine57_t5_guarded")
    if ident == "checkout":
        step["with"]["sparse-checkout"] = step["with"]["sparse-checkout"].replace("serotine57_t5_corewidth", "serotine57_t5_guarded")
    if ident == "transport":
        step["name"] = "Bind the accepted Core artifact and exact accepted Scalar archive"
    if ident == "intake":
        step["name"] = "Bind and copy exactly 55 accepted source-object pairs"
        step["run"] = '''set -euo pipefail
python3 -I -B "$P196_PACKET_PATH/intake.py" prepare \\
  --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
  --core "$RUNNER_TEMP/serotine57-guarded-core" \\
  --scalar "$RUNNER_TEMP/serotine57-guarded-transport/scalar-original-evidence.zip" \\
  --output "$P196_EVIDENCE/inputs" 2>&1 | tee "$P196_EVIDENCE/intake.log"
'''
    if ident == "gate":
        step["name"] = "Compile and replay only GuardedFactorization then GuardedT11Intake with imported audits"
    if ident == "postcheck":
        step["name"] = "Preserve all 55 accepted identities even after a new proof fails"
    if ident == "upload":
        step["with"]["name"] = "p196-serotine57-guarded-${{ github.run_id }}-${{ github.run_attempt }}"
        step["with"]["path"] = "${{ runner.temp }}/serotine57-guarded-verification"
    job["steps"].append(step)
new_steps = {s.get("id"): s for s in job["steps"]}
assert all(new_steps[k] == old_steps[k] for k in ("toolchain", "checker"))

class Dumper(yaml.SafeDumper): pass
def string(dumper, value):
    return dumper.represent_scalar("tag:yaml.org,2002:str", value, style="|" if "\n" in value else None)
Dumper.add_representer(str, string)
template = yaml.dump(workflow, Dumper=Dumper, sort_keys=False, width=110, allow_unicode=True)
assert template.count(TOKEN) == 1
(P / "workflow.template.yml").write_text(template)
donor = load(P / "accepted-corewidth-donor.json")
context = load(P / "core-accepted-context.json")
s = load(P / "scalar-intake.json")
stem = s["module"].replace(".", "/")
row = {"module": s["module"], "source_path": "lean/" + stem + ".lean",
    "source_sha256": s["source"]["sha256"], "source_bytes": s["source"]["bytes"],
    "object_path": "lean/" + stem + ".olean", "object_sha256": s["object"]["sha256"],
    "object_bytes": s["object"]["bytes"], "canonical_key_provenance": None,
    "trace_sha256_provenance": None, "donor_kind": "RESEARCHER71_ACCEPTED_STANDALONE",
    "prior_hosted_run_id": s["prior_hosted_run_id"], "storage_commit": s["storage_commit"]}
accepted = [r for r in donor["accepted_modules"] if r["module"] != "P196.X07FiveReturnFullGauge.IncomingFourWidth"] + [row]
assert len(accepted) == 55 and len({r["module"] for r in accepted}) == 55
files = [{"path": p.relative_to(P).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
         for p in sorted(P.rglob("*")) if p.is_file() and p.name != "input-manifest.json"]
c = {"schema": "p196-guarded-t11-standalone-v1", "publication_parent": PARENT,
    "canonical_gate": False, "canonical_activation": False, "canonical_ledger_mutations": False,
    "new_trace_sha256": None, "new_canonical_kernel_key": None, "p196_decided": False,
    "old_dependency_builds": 0, "old_dependency_replays": 0, "accepted_import_count": 55,
    "accepted_imports": accepted, "targets": targets,
    "overlap_variant_provenance": context["overlap_variant_provenance"],
    "variant_policy": load(OLD / "input-manifest.json")["variant_policy"],
    "official_runtime": load(OLD / "input-manifest.json")["official_runtime"],
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "resource_limits": {"address_space_bytes": 8589934592, "cpu_affinity_count": 1,
        "LEAN_NUM_THREADS": 1, "module_proof_budget_seconds": 1190, "unconditional_cleanup_seconds_max": 5},
    "workflow_template_sha256": hashlib.sha256(template.encode()).hexdigest(), "files": files}
save(P / "input-manifest.json", c)
manifest_sha = sha(P / "input-manifest.json")
wf = B / "payload/.github/workflows/serotine57-t5-gauge-verify.yml"
wf.parent.mkdir(parents=True, exist_ok=True)
wf.write_text(template.replace(TOKEN, manifest_sha))
for script in P.glob("*.py"): ast.parse(script.read_text())
payload = [{"path": p.relative_to(B / "payload").as_posix(), "mode": "100644", "type": "blob", "content": p.read_text()}
           for p in sorted((B / "payload").rglob("*")) if p.is_file()]
save(B / "publication-files.json", payload)
v = {"status": "SOURCE_ONLY_SEALED_NOT_EXECUTED", "publication_parent": PARENT,
    "manifest_sha256": manifest_sha, "workflow_sha256": sha(wf),
    "workflow_template_sha256": c["workflow_template_sha256"], "gate_sha256": sha(P / "gate.py"),
    "intake_sha256": sha(P / "intake.py"), "payload_file_count": len(payload), "manifest_input_count": len(files),
    "accepted_input_count": 55, "new_module_count": 2, "new_endpoint_count": 5,
    "native_executions": 0, "external_mutations": 0}
save(B / "validation.json", v)
print(json.dumps(v, indent=2))
