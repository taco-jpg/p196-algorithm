#!/usr/bin/env python3
"""Seal the fixed ResidueTimeAncestry/FourReturnIntake research packet."""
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
P = B / "payload/research/ci/serotine57_t5_four_return"
OLD = B.parent / "fourboundary1/payload/research/ci/serotine57_t5_four_boundary"
DONOR = B.parent / "fourboundary1/execution"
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
    ("ResidueTimeAncestry", GAUGE / "ResidueTimeAncestry.lean.txt",
     GAUGE / "residue_time/audits/ResidueTimeAncestryAudit.lean",
     "4eb487f0e5de1eb24eb4958de44369e3877ddb5d8ba9b72316f3fd91b8679a71",
     "e5c7875ae7d5348c0c938449322eba0fa1a5de9a6ed8acc68ee375b6eb692d40",
     ["even_family_source_time_residue_cases", "residue_nine_ten_no_even_family_source"]),
    ("FourReturnIntake", GAUGE / "FourReturnIntake.lean.txt",
     GAUGE / "four_return_intake/audits/FourReturnIntakeAudit.lean",
     "98448ab1bdebf61e07b4bedf9c4e8efb78f97247d974462eac9d1474c382c275",
     "eb8495afe24be59e91167c243f3fcfda2a21a1bf5d695068f2da04a4699b5d79",
     ["original_four_return_mod11", "original_four_return_scalar_no_even_family",
      "original_four_return_guarded_no_full_sources", "fourFamilySource_return_no_full_sources"]),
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
    (DONOR / "accepted-fourboundary-donor.json", "accepted-fourboundary-donor.json",
     "d861bf13b1e6671dce2a141c52c411819a886b02aaf176ad8fbaa459341aa404"),
    (DONOR / "accepted-context.json", "fourboundary-accepted-context.json",
     "a74c75a24ffd378c377f53eff0771cc9ec868d25c68b2602eda17e93a6a3ee44"),
    (DONOR / "independent-review.json", "donor-independent-review.json",
     "8cfa8c676e1168e7724f7d6cc6ac92662790d6dfc7d90208a73a70333988af1c"),
    (DONOR / "independent-sidecar-review.json", "donor-independent-sidecar-review.json",
     "623b18a773844bb5e1d73790515c8e1643a66ce2cad1aeb1ad61881bb60e3f9d"),
    (B.parent / "guarded1/execution/accepted-guarded-donor.json", "accepted-guarded-donor.json",
     "fecf06bc3fcb8909a61175584ebed9c13a10417c26d880ff8b5116131a209bd6"),
    (B.parent / "corewidth1/execution/artifact/controls/packet/accepted-eight-donor.json", "accepted-eight-donor.json",
     "802a3985404bea009c0ca1c0812eb03225e2920ffc06760509f8dfe668b0243f"),
]:
    assert sha(original) == digest
    shutil.copyfile(original, P / dest)

old = yaml.safe_load((OLD / "workflow.template.yml").read_text())
old_job = old["jobs"]["standalone-four-boundary"]
old_steps = {s.get("id"): s for s in old_job["steps"]}
workflow = {"name": "P196 Serotine57 residue ancestry and four-return source intake verification",
    "on": {"push": {"branches": ["ci/serotine57-t5-gauge"],
        "paths": ["research/ci/serotine57_t5_four_return/**", ".github/workflows/serotine57-t5-gauge-verify.yml"]}},
    "permissions": old["permissions"], "concurrency": old["concurrency"], "jobs": {}}
job = {"runs-on": "ubuntu-24.04", "timeout-minutes": old_job["timeout-minutes"],
       "env": dict(old_job["env"], P196_PACKET_PATH="research/ci/serotine57_t5_four_return",
                   P196_PUBLICATION_PARENT=PARENT, P196_EXPECTED_MANIFEST_SHA256=TOKEN), "steps": []}
workflow["jobs"]["standalone-four-return"] = job
for original in old_job["steps"]:
    step = json.loads(json.dumps(original))
    ident = step.get("id")
    if ident not in {"toolchain", "checker"}:
        for key in ("run", "name"):
            if key in step:
                step[key] = step[key].replace("serotine57-four-boundary", "serotine57-four-return").replace(
                    "serotine57_t5_four_boundary", "serotine57_t5_four_return")
    if ident == "checkout":
        step["with"]["sparse-checkout"] = step["with"]["sparse-checkout"].replace(
            "serotine57_t5_four_boundary", "serotine57_t5_four_return")
    if ident == "transport":
        step["name"] = "Bind three immutable accepted artifacts for the exact 60-input union"
    if ident == "donor_download":
        for label, artifact, run in [("base", 17804636388, 51675586978),
                                     ("guarded", 17804017753, 51673616726),
                                     ("common", 17800103506, 51665836028)]:
            job["steps"].append({"name": "Download immutable accepted " + label + " artifact",
                "id": label + "_download", "uses": "actions/download-artifact@v4",
                "with": {"artifact-ids": artifact, "run-id": run,
                    "repository": "taco-jpg/p196-algorithm", "github-token": "${{ github.token }}",
                    "merge-multiple": True, "path": "${{ runner.temp }}/serotine57-four-return-" + label}})
        continue
    if ident == "intake":
        step["name"] = "Bind and copy exactly 60 accepted source-object pairs"
        step["run"] = ('set -euo pipefail\n'
            'python3 -I -B "$P196_PACKET_PATH/intake.py" prepare '
            '--packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" '
            '--base "$RUNNER_TEMP/serotine57-four-return-base" '
            '--guarded "$RUNNER_TEMP/serotine57-four-return-guarded" '
            '--common "$RUNNER_TEMP/serotine57-four-return-common" '
            '--output "$P196_EVIDENCE/inputs" 2>&1 | tee "$P196_EVIDENCE/intake.log"\n')
    if ident == "gate":
        step["name"] = "Compile and replay only ResidueTimeAncestry then FourReturnIntake with imported audits"
    if ident == "postcheck":
        step["name"] = "Preserve all 60 accepted identities even after a new proof fails"
    if ident == "upload":
        step["with"]["name"] = "p196-serotine57-four-return-${{ github.run_id }}-${{ github.run_attempt }}"
        step["with"]["path"] = "${{ runner.temp }}/serotine57-four-return-verification"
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
context = load(P / "fourboundary-accepted-context.json")
assert sha(B / "input-union-plan.json") == "3e50f3ff2c924c987c525ec29b51cf38a604c391e503374f015ec80c4804e28c"
accepted = load(B / "input-union-plan.json")["accepted_imports"]
assert len(accepted) == len({r["module"] for r in accepted}) == 60
assert accepted[:55] == load(DONOR / "artifact/inputs/input-context.json")["accepted_imports"]
files = [{"path": p.relative_to(P).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
         for p in sorted(P.rglob("*")) if p.is_file() and p.name != "input-manifest.json"]
old_manifest = load(OLD / "input-manifest.json")
c = {"schema": "p196-four-return-standalone-v1", "publication_parent": PARENT,
    "canonical_gate": False, "canonical_activation": False, "canonical_ledger_mutations": False,
    "new_trace_sha256": None, "new_canonical_kernel_key": None, "p196_decided": False,
    "old_dependency_builds": 0, "old_dependency_replays": 0, "accepted_import_count": 60,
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
    "accepted_input_count": 60, "new_module_count": 2, "new_endpoint_count": 6,
    "native_executions": 0, "external_mutations": 0}
save(B / "validation.json", v)
print(json.dumps(v, indent=2))
