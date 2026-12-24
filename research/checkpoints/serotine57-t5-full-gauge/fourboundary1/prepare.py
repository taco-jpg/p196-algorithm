#!/usr/bin/env python3
"""Seal the fixed FourGaugeTransport/GuardBoundaryIntake research packet."""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re
import shutil
import yaml

B = Path(__file__).resolve().parent
GAUGE = B.parents[1]
P = B / "payload/research/ci/serotine57_t5_four_boundary"
OLD = B.parent / "guarded1/payload/research/ci/serotine57_t5_guarded"
DONOR = B.parent / "guarded1/execution"
TOKEN = "__P196_MANIFEST_SHA256__"

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p): return json.loads(p.read_text())
def save(p, x):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(x, indent=2, sort_keys=True) + "\n")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--publication-parent", required=True)
args = parser.parse_args()
assert re.fullmatch(r"[0-9a-f]{40}", args.publication_parent)
PARENT = args.publication_parent
P.mkdir(parents=True, exist_ok=True)
sources = [
    ("FourGaugeTransport", GAUGE / "FourGaugeTransport.lean.txt",
     GAUGE / "four_gauge/audits/FourGaugeTransportAudit.lean",
     "bfca01e578f8dbc846bc0eb4cdea303816fe0979d06baa00cfcdc4551af71294",
     "a4e0e82a8b42b890e5f4e3581977512fc2e50ba46ee9c3d0b0981d26654f9a55",
     ["fourFamilySource_first_sum", "fourFamilySource_orbit_after_one",
      "fourFamilySource_four_step_certificate", "fourFamilySource_familyA_continuation"]),
    ("GuardBoundaryIntake", GAUGE / "GuardBoundaryIntake.lean.txt",
     GAUGE / "guard_boundary/audits/GuardBoundaryIntakeAudit.lean",
     "2e18d55e07e8a3db7bad7d40b234aa794b02eca0ad51dc5d9e4977f765c49391",
     "68a5ccf5f26c4b4586d920d2d191f854494f26f1cc66f3b1b5bf1426e828f5c7",
     ["small_factorization_unique", "t11_next_state_no_full_five_source",
      "t11_next_state_no_four_family_source"]),
]
targets = []
for short, src, audit, src_pin, audit_pin, names in sources:
    assert sha(src) == src_pin and sha(audit) == audit_pin
    for kind, original in [("sources", src), ("audits", audit)]:
        dest = P / kind / (short + ("Audit.lean.txt" if kind == "audits" else ".lean.txt"))
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, dest)
    audited = re.findall(r"(?m)^#print axioms (\S+)\s*$", audit.read_text())
    assert audited == ["X07FiveReturnFullGauge." + n for n in names]
    module = "P196.X07FiveReturnFullGauge." + short
    targets.append({"module": module, "source_path": "lean/" + module.replace(".", "/") + ".lean",
        "packet_source_path": "sources/" + short + ".lean.txt", "source_bytes": src.stat().st_size,
        "source_sha256": src_pin, "audit_path": "audits/" + short + "Audit.lean.txt",
        "audit_sha256": audit_pin, "endpoints": audited, "predicate_type_and_body_print": None})

for original, dest, digest in [
    ("accepted-guarded-donor.json", "accepted-guarded-donor.json",
     "fecf06bc3fcb8909a61175584ebed9c13a10417c26d880ff8b5116131a209bd6"),
    ("accepted-context.json", "guarded-accepted-context.json",
     "d67ebc171f578c88ebf4ec1d5458e348462c66fed5cee94c6b606e95fc65f2ac"),
    ("independent-review.json", "donor-independent-review.json",
     "0e73177d7534bf5f30f31e089a3bee2388d9e80aa483c1a93bf0f3309828256a"),
    ("independent-sidecar-review.json", "donor-independent-sidecar-review.json",
     "c60202b3a781b2132046710300fe1d3ce25054e1499d91a0755d6078465760f9"),
]:
    assert sha(DONOR / original) == digest
    shutil.copyfile(DONOR / original, P / dest)

old = yaml.safe_load((OLD / "workflow.template.yml").read_text())
old_job = old["jobs"]["standalone-guarded-t11"]
old_steps = {s.get("id"): s for s in old_job["steps"]}
workflow = {"name": "P196 Serotine57 four-family transport and guard-boundary verification",
    "on": {"push": {"branches": ["ci/serotine57-t5-gauge"],
        "paths": ["research/ci/serotine57_t5_four_boundary/**", ".github/workflows/serotine57-t5-gauge-verify.yml"]}},
    "permissions": old["permissions"], "concurrency": old["concurrency"], "jobs": {}}
job = {"runs-on": "ubuntu-24.04", "timeout-minutes": old_job["timeout-minutes"],
       "env": dict(old_job["env"], P196_PACKET_PATH="research/ci/serotine57_t5_four_boundary",
                   P196_PUBLICATION_PARENT=PARENT, P196_EXPECTED_MANIFEST_SHA256=TOKEN), "steps": []}
workflow["jobs"]["standalone-four-boundary"] = job
for original in old_job["steps"]:
    step = json.loads(json.dumps(original))
    ident = step.get("id")
    if ident not in {"toolchain", "checker"}:
        for key in ("run", "name"):
            if key in step:
                step[key] = step[key].replace("serotine57-guarded", "serotine57-four-boundary").replace(
                    "serotine57_t5_guarded", "serotine57_t5_four_boundary")
    if ident == "checkout":
        step["with"]["sparse-checkout"] = step["with"]["sparse-checkout"].replace(
            "serotine57_t5_guarded", "serotine57_t5_four_boundary")
    if ident == "transport":
        step["name"] = "Bind the immutable accepted Guarded artifact containing the exact old 55 pairs"
    if ident == "core_download":
        step = {"name": "Download the immutable accepted Guarded artifact",
            "id": "donor_download", "uses": "actions/download-artifact@v4",
            "with": {"artifact-ids": 17804017753, "run-id": 51673616726,
                "repository": "taco-jpg/p196-algorithm", "github-token": "${{ github.token }}",
                "merge-multiple": True, "path": "${{ runner.temp }}/serotine57-four-boundary-donor"}}
    if ident == "intake":
        step["run"] = '''set -euo pipefail
python3 -I -B "$P196_PACKET_PATH/intake.py" prepare \\
  --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
  --donor "$RUNNER_TEMP/serotine57-four-boundary-donor" \\
  --output "$P196_EVIDENCE/inputs" 2>&1 | tee "$P196_EVIDENCE/intake.log"
'''
    if ident == "gate":
        step["name"] = "Compile and replay only FourGaugeTransport then GuardBoundaryIntake with imported audits"
    if ident == "upload":
        step["with"]["name"] = "p196-serotine57-four-boundary-${{ github.run_id }}-${{ github.run_attempt }}"
        step["with"]["path"] = "${{ runner.temp }}/serotine57-four-boundary-verification"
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
donor = load(P / "accepted-guarded-donor.json")
context = load(P / "guarded-accepted-context.json")
accepted = [r for r in donor["accepted_modules"] if r["module"] not in donor["new_module_order"]]
assert len(accepted) == len({r["module"] for r in accepted}) == 55
assert accepted == load(DONOR / "artifact/inputs/input-context.json")["accepted_imports"]
files = [{"path": p.relative_to(P).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
         for p in sorted(P.rglob("*")) if p.is_file() and p.name != "input-manifest.json"]
old_manifest = load(OLD / "input-manifest.json")
c = {"schema": "p196-four-boundary-standalone-v1", "publication_parent": PARENT,
    "canonical_gate": False, "canonical_activation": False, "canonical_ledger_mutations": False,
    "new_trace_sha256": None, "new_canonical_kernel_key": None, "p196_decided": False,
    "old_dependency_builds": 0, "old_dependency_replays": 0, "accepted_import_count": 55,
    "accepted_imports": accepted, "targets": targets,
    "overlap_variant_provenance": context["overlap_variant_provenance"],
    "variant_policy": old_manifest["variant_policy"], "official_runtime": old_manifest["official_runtime"],
    "allowed_axioms": old_manifest["allowed_axioms"], "resource_limits": old_manifest["resource_limits"],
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
    "accepted_input_count": 55, "new_module_count": 2, "new_endpoint_count": 7,
    "native_executions": 0, "external_mutations": 0}
save(B / "validation.json", v)
print(json.dumps(v, indent=2))
