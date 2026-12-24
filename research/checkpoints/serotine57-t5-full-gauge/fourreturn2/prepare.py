#!/usr/bin/env python3
"""Seal the fixed FourReturn-only retry with the accepted Residue prefix reused."""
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
P = B / "payload/research/ci/serotine57_t5_four_return_retry"
OLD = B.parent / "fourreturn1/payload/research/ci/serotine57_t5_four_return"
DONOR = B.parent / "fourreturn1/execution"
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
src = GAUGE / "FourReturnIntake.lean.txt"
audit = GAUGE / "four_return_intake/audits/FourReturnIntakeAudit.lean"
src_pin = "751fe504640c1360f15471547e16d06549c0e049b10caa71bebb123832398eab"
audit_pin = "eb8495afe24be59e91167c243f3fcfda2a21a1bf5d695068f2da04a4699b5d79"
assert sha(src) == src_pin and sha(audit) == audit_pin
short = "FourReturnIntake"
for kind, original in [("sources", src), ("audits", audit)]:
    dest = P / kind / (short + ("Audit.lean.txt" if kind == "audits" else ".lean.txt"))
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(original, dest)
audited = re.findall(r"(?m)^#print axioms (\S+)\s*$", audit.read_text())
assert audited == ["X07FiveReturnFullGauge." + n for n in [
    "original_four_return_mod11", "original_four_return_scalar_no_even_family",
    "original_four_return_guarded_no_full_sources", "fourFamilySource_return_no_full_sources"]]
module = "P196.X07FiveReturnFullGauge." + short
targets = [{"module": module, "source_path": "lean/" + module.replace(".", "/") + ".lean",
    "packet_source_path": "sources/" + short + ".lean.txt", "source_bytes": src.stat().st_size,
    "source_sha256": src_pin, "audit_path": "audits/" + short + "Audit.lean.txt",
    "audit_sha256": audit_pin, "endpoints": audited, "predicate_type_and_body_print": None}]

for original, dest, digest in [
    (DONOR / "accepted-residue-donor.json", "accepted-residue-donor.json",
     "5a4188ca222b50cbb82bd00f9b6c3b306f90a89853fe51ea715000cff334642c"),
    (DONOR / "accepted-context.json", "residue-accepted-context.json",
     "2a2743152137b212175cc15192e3dedfefb46bf6ca846c4f485e41fff9998c65"),
    (DONOR / "independent-partial-acceptance-review.json", "donor-independent-partial-review.json",
     "aa3a3b2d48a278e8730e150b1598c72ef633225b15a2bc3e92dfcee6dc9562b7"),
    (DONOR / "independent-sidecar-review.json", "donor-independent-sidecar-review.json",
     "25ba6c4fd6dd7a4772453aeab3281569fe0f3f9b2305a7e1016f867fb701b678"),
    (GAUGE / "four_return_intake/repair-review.json", "repair-review.json",
     "a4801a65e7d384896347b08e6792a4137ee69b11bbb2e858f1d222d78566b490"),
]:
    assert sha(original) == digest
    shutil.copyfile(original, P / dest)

old = yaml.safe_load((OLD / "workflow.template.yml").read_text())
old_job = old["jobs"]["standalone-four-return"]
old_steps = {s.get("id"): s for s in old_job["steps"]}
workflow = {"name": "P196 Serotine57 FourReturn-only retry with accepted Residue reuse",
    "on": {"push": {"branches": ["ci/serotine57-t5-gauge"],
        "paths": ["research/ci/serotine57_t5_four_return_retry/**", ".github/workflows/serotine57-t5-gauge-verify.yml"]}},
    "permissions": old["permissions"], "concurrency": old["concurrency"], "jobs": {}}
job = {"runs-on": "ubuntu-24.04", "timeout-minutes": old_job["timeout-minutes"],
       "env": dict(old_job["env"], P196_PACKET_PATH="research/ci/serotine57_t5_four_return_retry",
                   P196_PUBLICATION_PARENT=PARENT, P196_EXPECTED_MANIFEST_SHA256=TOKEN), "steps": []}
workflow["jobs"]["standalone-four-return-only"] = job
for original in old_job["steps"]:
    step = json.loads(json.dumps(original))
    ident = step.get("id")
    if ident in {"guarded_download", "common_download"}:
        continue
    if ident == "base_download":
        job["steps"].append({"name": "Download the immutable failed run with its accepted Residue prefix",
            "id": "donor_download", "uses": "actions/download-artifact@v4",
            "with": {"artifact-ids": 17805297291, "run-id": 51677981781,
                "repository": "taco-jpg/p196-algorithm", "github-token": "${{ github.token }}",
                "merge-multiple": True, "path": "${{ runner.temp }}/serotine57-four-return-retry-donor"}})
        continue
    if ident not in {"toolchain", "checker"}:
        for key in ("run", "name"):
            if key in step:
                step[key] = step[key].replace("serotine57-four-return", "serotine57-four-return-retry").replace(
                    "serotine57_t5_four_return", "serotine57_t5_four_return_retry")
    if ident == "checkout":
        step["with"]["sparse-checkout"] = step["with"]["sparse-checkout"].replace(
            "serotine57_t5_four_return", "serotine57_t5_four_return_retry")
    if ident == "transport":
        step["name"] = "Bind the exact partial-run artifact and its accepted prefix"
    if ident == "intake":
        step["name"] = "Copy 61 accepted pairs and retain all 696 prior files outside LEAN_PATH"
        step["run"] = ('set -euo pipefail\n'
            'python3 -I -B "$P196_PACKET_PATH/intake.py" prepare '
            '--packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" '
            '--donor "$RUNNER_TEMP/serotine57-four-return-retry-donor" '
            '--output "$P196_EVIDENCE/inputs" 2>&1 | tee "$P196_EVIDENCE/intake.log"\n')
    if ident == "gate":
        step["name"] = "Compile and replay only repaired FourReturnIntake with its four imported audits"
        step["timeout-minutes"] = 21
    if ident == "postcheck":
        step["name"] = "Preserve all 61 accepted identities even after the new proof fails"
    if ident == "upload":
        step["with"]["name"] = "p196-serotine57-four-return-retry-${{ github.run_id }}-${{ github.run_attempt }}"
        step["with"]["path"] = "${{ runner.temp }}/serotine57-four-return-retry-verification"
    job["steps"].append(step)
new_steps = {s.get("id"): s for s in job["steps"]}
assert all(new_steps[k] == old_steps[k] for k in ("toolchain", "checker"))
assert len([s for s in job["steps"] if s.get("uses") == "actions/download-artifact@v4"]) == 1

class Dumper(yaml.SafeDumper): pass
def string(dumper, value):
    return dumper.represent_scalar("tag:yaml.org,2002:str", value, style="|" if "\n" in value else None)
Dumper.add_representer(str, string)
template = yaml.dump(workflow, Dumper=Dumper, sort_keys=False, width=110, allow_unicode=True)
assert template.count(TOKEN) == 1
(P / "workflow.template.yml").write_text(template)
context = load(P / "residue-accepted-context.json")
accepted = context["accepted_modules"]
assert len(accepted) == len({r["module"] for r in accepted}) == 61
assert accepted == load(P / "accepted-residue-donor.json")["accepted_modules"]
assert accepted[-1]["module"] == "P196.X07FiveReturnFullGauge.ResidueTimeAncestry"
assert module not in {r["module"] for r in accepted}
files = [{"path": p.relative_to(P).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
         for p in sorted(P.rglob("*")) if p.is_file() and p.name != "input-manifest.json"]
old_manifest = load(OLD / "input-manifest.json")
c = {"schema": "p196-four-return-retry-standalone-v1", "publication_parent": PARENT,
    "canonical_gate": False, "canonical_activation": False, "canonical_ledger_mutations": False,
    "new_trace_sha256": None, "new_canonical_kernel_key": None, "p196_decided": False,
    "old_dependency_builds": 0, "old_dependency_replays": 0, "accepted_import_count": 61,
    "accepted_imports": accepted, "targets": targets,
    "overlap_variant_provenance": context["overlap_variant_provenance"],
    "variant_policy": old_manifest["variant_policy"], "official_runtime": old_manifest["official_runtime"],
    "allowed_axioms": old_manifest["allowed_axioms"], "resource_limits": old_manifest["resource_limits"],
    "prior_donor_files_preserved_outside_LEAN_PATH": 696,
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
    "accepted_input_count": 61, "new_module_count": 1, "new_endpoint_count": 4,
    "prior_donor_files_preserved_outside_LEAN_PATH": 696,
    "native_executions": 0, "external_mutations": 0}
save(B / "validation.json", v)
print(json.dumps(v, indent=2))
