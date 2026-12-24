#!/usr/bin/env python3
"""Seal only ScalarWidthTransport, SharpEvenAncestry and the local WideB core."""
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
P = B / "payload/research/ci/serotine57_t5_sharp_wide"
OLD = B.parent / "fourreturn2/payload/research/ci/serotine57_t5_four_return_retry"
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
sources = [
    ("ScalarWidthTransport", "scalar_width", "ScalarWidthTransportAudit.lean",
     "1fa2ffa8543762380db937193ce1064e2e602f425a5a9adf58cd99ba0099e0c2",
     "1c7d8bcb39d2a64756d91b04d40604f9ae6ba289d14c2d0b0d49d46c0805e6a3",
     "26bf3520ae772085bffc5f749173177ea3d3a22478f5d0c0c9572d401aa230d4",
     ["X07FiveReturnFullGauge.scalar_successor_even_width_eq"]),
    ("SharpEvenAncestry", "sharpness", "SharpEvenAncestryAudit.lean",
     "085f36cded6d1dcd284a24253beaccbd5b9fa2c9ad6146c541d892a925d5dd1a",
     "497d228944886b5bde582bf94c4409bb96e31fd37ba6db62b9a8ae8feb930431",
     "d0a95fcbd591547bdf129f566c99be4e25683c2c2f2c1a71a187e590461abc82",
     ["X07FiveReturnFullGauge.full_even_source_ancestry_bound_four",
      "X07FiveReturnFullGauge.even_family_source_time_three_control"]),
    ("X07WideBMiddleFour", "wide_b_middle_four", "X07WideBMiddleFourAudit.lean",
     "e4aca9871be1a169cfb543391d093e99c6e192b86d63029aa890e8c7cf7ff345",
     "6c50f001acadf139cea8dbaaa3c187a74bd7925e80054f8e832391808942f177",
     "016e9de58193d09455dea5510f3c1674cef10aef0a4e79a96172d05ef005f5d6",
     ["X07WideBMiddleFour.four_digit_middle_cases"]),
]
targets = []
for short, folder, audit_name, source_pin, audit_pin, review_pin, endpoints in sources:
    src = GAUGE / (short + ".lean.txt")
    audit = GAUGE / folder / "audits" / audit_name
    review = GAUGE / folder / "independent-source-audit-review.json"
    assert sha(src) == source_pin and sha(audit) == audit_pin and sha(review) == review_pin
    for kind, original, name in [("sources", src, short + ".lean.txt"),
                                 ("audits", audit, short + "Audit.lean.txt"),
                                 ("source-reviews", review, short + ".json")]:
        dest = P / kind / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, dest)
    imports = re.findall(r"(?m)^import (\S+)\s*$", audit.read_text())
    assert len(imports) == 1
    audited = re.findall(r"(?m)^#print axioms (\S+)\s*$", audit.read_text())
    assert audited == endpoints
    module = imports[0]
    targets.append({"module": module, "source_path": "lean/" + module.replace(".", "/") + ".lean",
        "packet_source_path": "sources/" + short + ".lean.txt", "source_bytes": src.stat().st_size,
        "source_sha256": source_pin, "audit_path": "audits/" + short + "Audit.lean.txt",
        "audit_sha256": audit_pin, "endpoints": audited, "predicate_type_and_body_print": None})
assert [t["module"] for t in targets] == ["P196.X07FiveReturnFullGauge.ScalarWidthTransport",
    "P196.X07FiveReturnFullGauge.SharpEvenAncestry", "P196.X07WideBMiddleFour"]
assert [len(t["endpoints"]) for t in targets] == [1, 2, 1]

for original, dest, digest in [
    (DONOR / "accepted-residue-donor.json", "accepted-residue-donor.json",
     "5a4188ca222b50cbb82bd00f9b6c3b306f90a89853fe51ea715000cff334642c"),
    (DONOR / "accepted-context.json", "residue-accepted-context.json",
     "2a2743152137b212175cc15192e3dedfefb46bf6ca846c4f485e41fff9998c65"),
    (DONOR / "independent-partial-acceptance-review.json", "donor-independent-partial-review.json",
     "aa3a3b2d48a278e8730e150b1598c72ef633225b15a2bc3e92dfcee6dc9562b7"),
    (DONOR / "independent-sidecar-review.json", "donor-independent-sidecar-review.json",
     "25ba6c4fd6dd7a4772453aeab3281569fe0f3f9b2305a7e1016f867fb701b678"),
]:
    assert sha(original) == digest
    shutil.copyfile(original, P / dest)

old = yaml.safe_load((OLD / "workflow.template.yml").read_text())
old_job = old["jobs"]["standalone-four-return-only"]
old_steps = {s.get("id"): s for s in old_job["steps"]}
workflow = {"name": "P196 Serotine57 sharp ancestry and local WideB core verification",
    "on": {"push": {"branches": ["ci/serotine57-t5-gauge"],
        "paths": ["research/ci/serotine57_t5_sharp_wide/**", ".github/workflows/serotine57-t5-gauge-verify.yml"]}},
    "permissions": old["permissions"], "concurrency": old["concurrency"], "jobs": {}}
job = {"runs-on": "ubuntu-24.04", "timeout-minutes": 110,
       "env": dict(old_job["env"], P196_PACKET_PATH="research/ci/serotine57_t5_sharp_wide",
                   P196_PUBLICATION_PARENT=PARENT, P196_EXPECTED_MANIFEST_SHA256=TOKEN), "steps": []}
workflow["jobs"]["standalone-sharp-wide"] = job
for original in old_job["steps"]:
    step = json.loads(json.dumps(original))
    ident = step.get("id")
    if ident not in {"toolchain", "checker"}:
        for key in ("run", "name"):
            if key in step:
                step[key] = step[key].replace("serotine57-four-return-retry", "serotine57-sharp-wide").replace(
                    "serotine57_t5_four_return_retry", "serotine57_t5_sharp_wide")
    if ident == "checkout":
        step["with"]["sparse-checkout"] = step["with"]["sparse-checkout"].replace(
            "serotine57_t5_four_return_retry", "serotine57_t5_sharp_wide")
    if ident == "donor_download":
        assert step["with"]["artifact-ids"] == 17805297291 and step["with"]["run-id"] == 51677981781
        step["with"]["path"] = "${{ runner.temp }}/serotine57-sharp-wide-donor"
    if ident == "gate":
        step["name"] = "Compile and replay only ScalarWidth then SharpEvenAncestry then the local WideB core"
        step["timeout-minutes"] = 61
    if ident == "upload":
        step["with"]["name"] = "p196-serotine57-sharp-wide-${{ github.run_id }}-${{ github.run_attempt }}"
        step["with"]["path"] = "${{ runner.temp }}/serotine57-sharp-wide-verification"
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
known = {r["module"] for r in accepted}
for target in targets:
    assert target["module"] not in known
    imports = re.findall(r"(?m)^import (\S+)\s*$", (P / target["packet_source_path"]).read_text())
    assert all(x in known or x in {"Std", "Init", "Lean"} for x in imports)
    known.add(target["module"])
assert "P196.X07FiveReturnFullGauge.FourReturnIntake" not in known
assert "P196.X07WideBMiddleFourActual" not in known
files = [{"path": p.relative_to(P).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
         for p in sorted(P.rglob("*")) if p.is_file() and p.name != "input-manifest.json"]
old_manifest = load(OLD / "input-manifest.json")
c = {"schema": "p196-sharp-wide-standalone-v1", "publication_parent": PARENT,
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
    "accepted_input_count": 61, "new_module_count": 3, "new_endpoint_count": 4,
    "prior_donor_files_preserved_outside_LEAN_PATH": 696,
    "native_executions": 0, "external_mutations": 0}
save(B / "validation.json", v)
print(json.dumps(v, indent=2))
