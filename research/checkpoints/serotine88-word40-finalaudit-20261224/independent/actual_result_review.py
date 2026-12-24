#!/usr/bin/env python3
"""Offline review of the frozen hosted Word40 final-audit artifact.

Reads ZIP/JSON/log/source bytes; never launches Lean/checker, restores runtime,
fetches inputs, or publishes. Identity values must come from the actual
download/run receipt supplied by the execution owner.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import hashlib
import importlib
import io
import json
import math
import os
import re
import stat
import sys
import zipfile

sys.dont_write_bytecode = True

def deny_native_network(event, args):
    if event in {
        "subprocess.Popen", "os.system", "os.posix_spawn", "os.fork",
        "os.forkpty", "os.exec", "socket.connect", "socket.getaddrinfo",
    }:
        raise RuntimeError("OFFLINE_REVIEW_FORBIDS_PROCESS_OR_NETWORK: " + event)

sys.addaudithook(deny_native_network)

COMMIT = "5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258"
BRANCH = "research/serotine75-k1-pairsum-verify-20261224"
MANIFEST = "54854a6dd09c267d2e55a0f7a999bef107c77b7e37b0187f38a4d0f00107ef95"
CONTROLLER = "ecd0b80abbd9f952a483a542dca86ccc3667e50a7a44714f1c4de663b4db2709"
WORKFLOW = "18e48208410f3c7e08c20141089a9555990b071291258f71636a51d609b0ecde"
AUDIT = "ee93e8a6593a4c6c1708dcfc2b0d0726783fcc75cd1811a7b64ff3520346eed0"
ORIGINAL = "f8ddf2fa7516b4a256b57b501f19cefa0d689573d2b043158e239e985f1b6567"
REUSE_REPORT = "ee3e5e0afa4b2f91012d1540b38f612f13007753678eb1586355643180e9319e"
FLAGS = ["-j1", "-s65536", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PASS = "PASSED_FINAL40_EXPECTED_CONTRACTS_AND_AXIOMS"
AXIOM_RE = re.compile(
    r"(?m)^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$"
)
TYPE_RE = re.compile(r"(?m)^(@?)(P196\.[\w.]+)[ \t]*:")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

def same(left, right):
    return canonical(left) == canonical(right)

def integer(value):
    return type(value) is int

class Review:
    def __init__(self):
        self.checks = []
        self.data = {
            "schema": "p196-word40-actual-artifact-independent-review-v1",
            "status": "INCOMPLETE",
            "reviewer_native_processes": 0,
            "reviewer_downloads": 0,
            "reviewer_runtime_restorations": 0,
            "reviewer_remote_mutations": 0,
            "process_and_network_guard_active": True,
            "original_decimal_196_status": "UNDECIDED",
            "canonical_integration": False,
        }

    def check(self, name, ok):
        if not ok:
            raise RuntimeError(name)
        self.checks.append(name)

class Archive:
    def __init__(self, raw, label, review, expected_count):
        self.z = zipfile.ZipFile(io.BytesIO(raw))
        self.label = label
        self.review = review
        infos = self.z.infolist()
        self.names = [i.filename for i in infos]
        review.check(label + " unique member count",
                     len(infos) == len(set(self.names)) == expected_count)
        review.check(label + " bounded uncompressed inventory",
                     sum(i.file_size for i in infos) <= 128 * 1024**2)
        self.inventory = []
        self.cache = {}
        for info in infos:
            p = PurePosixPath(info.filename)
            review.check(label + " safe regular member " + info.filename,
                         not info.is_dir() and not p.is_absolute()
                         and ".." not in p.parts and "\\" not in info.filename
                         and "\x00" not in info.filename and str(p) == info.filename
                         and not stat.S_ISLNK(info.external_attr >> 16)
                         and not (info.flag_bits & 1)
                         and info.file_size <= 64 * 1024**2)
            raw_member = self.z.read(info.filename)
            self.cache[info.filename] = raw_member
            self.inventory.append({
                "path": info.filename, "bytes": len(raw_member),
                "sha256": digest(raw_member), "crc32": info.CRC,
            })

    def read(self, name, sha=None):
        raw = self.cache[name]
        if sha is not None:
            self.review.check(self.label + " pinned bytes " + name, digest(raw) == sha)
        return raw

    def obj(self, name, sha=None):
        return json.loads(self.read(name, sha))

def parse_log(raw, expected, review, label):
    ax_matches = list(AXIOM_RE.finditer(raw))
    type_matches = list(TYPE_RE.finditer(raw))
    ax_order = [m.group(1) for m in ax_matches]
    type_order = [m.group(2) for m in type_matches]
    review.check(label + " exact axiom endpoint order", ax_order == expected)
    review.check(label + " exact full-type endpoint order", type_order == expected)
    review.check(label + " unique complete outputs",
                 len(set(ax_order)) == len(expected) == len(set(type_order)))
    axioms = {}
    for m in ax_matches:
        values = [x.strip() for x in (m.group(2) or "").split(",") if x.strip()]
        review.check(label + " allowed axioms " + m.group(1),
                     len(values) == len(set(values)) and set(values) <= ALLOWED)
        axioms[m.group(1)] = values
    boundaries = sorted([m.start() for m in ax_matches + type_matches] + [len(raw)])
    types = {}
    for m in type_matches:
        end = next(x for x in boundaries if x > m.start())
        rendered = raw[m.start():end].strip()
        types[m.group(2)] = rendered
    review.check(label + " no error or warning diagnostics",
                 not re.search(r"\b(?:warning|error):", raw))
    return axioms, types

def timestamp(value):
    t = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if t.tzinfo is None:
        raise RuntimeError("Timestamp lacks explicit timezone")
    return t

def review_artifact(args, r):
    packet = Path(args.packet_root).resolve()
    identity_path = Path(args.identity).resolve()
    artifact_path = Path(args.artifact).resolve()
    identity = json.loads(identity_path.read_text())
    r.check("identity schema", identity["schema"] == "p196-word40-actual-artifact-identity-v1")
    r.check("identity repository/branch/carrier",
            identity["repository"] == "taco-jpg/p196-algorithm"
            and identity["branch"] == BRANCH and identity["carrier_commit"] == COMMIT)
    for key in ["run_id", "job_id", "artifact_id", "artifact_bytes"]:
        r.check("positive identity " + key, integer(identity[key]) and identity[key] > 0)
    r.check("first completed successful attempt",
            integer(identity["run_attempt"]) and identity["run_attempt"] == 1
            and identity["run_status"] == "completed" and identity["run_conclusion"] == "success")
    run_id = identity["run_id"]
    r.check("exact artifact name",
            identity["artifact_name"] == f"p196-r88-word40-finalaudit-{run_id}-1")
    r.check("receipt SHA syntax",
            re.fullmatch(r"[0-9a-f]{64}", identity["artifact_sha256"]) is not None)
    r.check("declared external receipt provenance",
            isinstance(identity["identity_source"], str) and bool(identity["identity_source"].strip()))
    r.check("bounded artifact size",
            identity["artifact_bytes"] <= 64 * 1024**2
            and artifact_path.stat().st_size == identity["artifact_bytes"])
    raw = artifact_path.read_bytes()
    r.check("actual raw ZIP identity",
            len(raw) == identity["artifact_bytes"] and digest(raw) == identity["artifact_sha256"])
    r.data["identity"] = identity
    r.data["artifact_path"] = str(artifact_path)
    r.data["identity_file_sha256"] = digest(identity_path.read_bytes())
    r.data["artifact_sha256"] = digest(raw)

    mraw = (packet / "manifest.json").read_bytes()
    r.check("frozen local manifest", digest(mraw) == MANIFEST)
    m = json.loads(mraw)
    r.check("frozen local controller", digest((packet / "gate.py").read_bytes()) == CONTROLLER)
    for name, pin in m["controls"].items():
        r.check("frozen local control " + name, digest((packet / name).read_bytes()) == pin)

    z = Archive(raw, "actual", r, 72)
    r.check("actual manifest exactly frozen", z.read("manifest.json", MANIFEST) == mraw)
    r.check("actual workflow exactly frozen", digest(z.read("workflow.yml.txt")) == WORKFLOW)
    for name, pin in m["controls"].items():
        z.read(name, pin)
    for name, pin in m["frozen_audit_files"].items():
        z.read(name, pin)
    targets = [t["module"] for t in m["targets"]]
    dependencies = m["project_dependencies"]
    all_modules = dependencies + targets
    r.check("exact thirteen original modules", len(all_modules) == len(set(all_modules)) == 13)

    fixed_members = {
        "manifest.json", "start.json", "runtime-bindings.json", "runtime_manifest.json",
        "dependency-bindings.json", "ImportedAudit.lean.txt", "audit-contract-binding.json",
        "WordImportedTypeAudit.original.lean.txt", "word40-prefix-reuse.json",
        "word40-prior-provider.json", "audit-only-before-bindings.json",
        "imported-audit.json", "logs/imported-audit.log", "axiom-audit.json",
        "audit-only-after-bindings.json", "result.json", "workflow-outcomes.json",
        "workflow.yml.txt", "prior-word40/51667777737/original-artifact.zip",
        "dependencies/root7.tar.gz", "dependencies/own.zip", "dependencies/nat12.zip",
    }
    expected_members = fixed_members | set(m["controls"]) | set(m["frozen_audit_files"])
    expected_members |= {"sources/" + n.replace(".", "/") + ".lean.txt" for n in all_modules}
    expected_members |= {"objects/" + n.replace(".", "/") + ".olean" for n in all_modules}
    r.check("exact successful seventy-two-member scope",
            len(expected_members) == 72 and set(z.names) == expected_members)

    prior_raw = z.read("prior-word40/51667777737/original-artifact.zip", ORIGINAL)
    r.check("retained complete original artifact bytes", len(prior_raw) == 8763842)
    prior = Archive(prior_raw, "original", r, 92)
    deps = z.obj("dependency-bindings.json")
    r.check("unchanged original dependency evidence",
            same(deps, prior.obj("dependency-bindings.json")))

    sys.path.insert(0, str(packet))
    original_validator = importlib.import_module("word_reuse")
    r.check("pinned original reuse validator import",
            Path(original_validator.__file__).resolve() == packet / "word_reuse.py")
    reuse = original_validator.inspect_word40_prior(prior_raw, m["reuse_word40"], m, deps)
    r.check("unchanged original reuse report",
            same(reuse, z.obj("word40-prefix-reuse.json", REUSE_REPORT)))
    r.check("original failed final audit preserved",
            reuse["original_result_status"] == "FAILED_OR_INCOMPLETE")
    r.data["original_reuse_status"] = reuse["status"]
    r.data["original_archive_sha256"] = digest(prior_raw)
    r.data["original_members"] = prior.inventory

    sources = dict(deps["sources"])
    objects = dict(deps["objects"])
    sources.update({t["module"]: t["sha256"] for t in m["targets"]})
    objects.update(m["reuse_word40"]["object_hashes"])
    r.check("complete original source/object maps",
            set(sources) == set(objects) == set(all_modules))
    pairs = []
    for module in all_modules:
        stem = module.replace(".", "/")
        s = "sources/" + stem + ".lean.txt"
        o = "objects/" + stem + ".olean"
        source = z.read(s, sources[module])
        obj = z.read(o, objects[module])
        r.check("same original source/object bytes " + module,
                source == prior.read(s) and obj == prior.read(o))
        pairs.append({"module": module, "source_sha256": sources[module],
                      "object_sha256": objects[module],
                      "source_bytes": len(source), "object_bytes": len(obj)})
    r.data["project_pairs"] = pairs

    archives = []
    for name, key in [("root7.tar.gz", "root7"), ("own.zip", "own"), ("nat12.zip", "nat12")]:
        member = "dependencies/" + name
        data = z.read(member, m["archives"][key]["sha256"])
        r.check("same original dependency archive " + name, data == prior.read(member))
        archives.append({"path": member, "bytes": len(data), "sha256": digest(data)})
    r.data["original_dependency_archives"] = archives

    runtime = z.obj("runtime-bindings.json")
    old_runtime = prior.obj("runtime-bindings.json")
    rm = z.obj("runtime_manifest.json", m["runtime"]["manifest_sha256"])
    r.check("unchanged selected runtime context",
            same(runtime, old_runtime)
            and z.read("runtime_manifest.json") == prior.read("runtime_manifest.json")
            and len(runtime["selected"]) == 1504
            and runtime["checker_commit"] == m["runtime"]["checker_commit"]
            and runtime["manifest_sha256"] == m["runtime"]["manifest_sha256"]
            and rm["p196_compilations"] == rm["p196_replays"] == 0)
    providers = z.obj("word40-prior-provider.json")
    r.check("original artifact provider binding",
            same(providers["provider"], m["archives"]["word40_original"]))
    expected_providers = [m["archives"][k] for k in ["runtime", "root7", "own", "nat12", "word40_original"]]
    records = providers["records"]
    r.check("exact five read-only provider records",
            len(records) == 5 and all(same(x["provider"], p) for x, p in zip(records, expected_providers))
            and all(x["sha256"] == p["sha256"] and integer(x["bytes"]) and x["bytes"] > 0
                    for x, p in zip(records, expected_providers)))

    audit = z.read("ImportedAudit.lean.txt", AUDIT)
    r.check("exact fixed audit execution bytes",
            audit == z.read("ImportedAudit.explicit.lean.txt")
            and audit == z.read("WordImportedTypeAudit.explicit.lean.txt") + b"\n"
                         + z.read("WordImportedTypeAudit.original_checks.tail.txt"))
    r.check("original audit bytes preserved",
            z.read("WordImportedTypeAudit.original.lean.txt") == prior.read("WordImportedTypeAudit.lean.txt")
            and z.read("WordImportedTypeAudit.lean.txt") == prior.read("WordImportedTypeAudit.lean.txt"))
    binding = z.obj("audit-contract-binding.json")
    r.check("exact full-contract staging binding", same(binding, {
        "status": "EXACT_CONTRACTS_STAGED_NOT_YET_EXECUTED",
        "original_source_sha256": m["imported_audit"]["sha256"],
        "executed_source_sha256": AUDIT, "explicit_examples": 40,
        "axiom_endpoints": m["endpoints"], "printed_type_endpoints": m["endpoints"],
        "derivation": "Original bytes followed by one newline and forty fully qualified #check commands",
    }))
    endpoints = m["endpoints"]
    audit_text = audit.decode()
    r.check("full forty expected contracts/checks/axiom queries",
            len(re.findall(r"(?m)^example\b", audit_text)) == 40
            and re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$", audit_text) == endpoints
            and re.findall(r"(?m)^#check\s+@([\w.]+)\s*$", audit_text) == endpoints)

    start = z.obj("start.json")
    result = z.obj("result.json")
    outcome = z.obj("workflow-outcomes.json")
    stage = z.obj("imported-audit.json")
    allocation = f"github-actions:{run_id}:1"
    for label, record in [("start", start), ("result", result)]:
        r.check(label + " actual carrier/manifest/allocation",
                record["carrier_commit"] == COMMIT and record["manifest_sha256"] == MANIFEST
                and record["allocation"] == allocation)
    r.check("start identity", start["status"] == "STARTED" and str(start["run_id"]) == str(run_id))
    r.check("actual true success predicate",
            result["status"] == PASS and result["failure"] is None)
    r.check("one actual native process/stage",
            integer(result["native_processes_started"]) and result["native_processes_started"] == 1
            and integer(result["stages"]) and result["stages"] == 1)
    for key in ["producer_compilations", "producer_replays", "dependency_compilations", "dependency_replays"]:
        r.check("actual zero " + key, integer(result[key]) and result[key] == 0)
    r.check("actual unchanged result object maps",
            same(result["target_objects"], {k: objects[k] for k in targets})
            and same(result["dependency_objects"], {k: objects[k] for k in dependencies})
            and result["accepted_targets"] == {}
            and same(result["reused_targets"], {x["module"]: x for x in reuse["modules"]}))
    r.check("result scope/ownership/claim boundary",
            same(result["scope"], targets) and same(result["audit_scope"], endpoints)
            and result["verification_owner"] == 88 and result["original_verification_owner"] == 75
            and result["claim_fence"] == 2 and result["canonical_integration"] is False
            and result["original_decimal_196_status"] == "UNDECIDED")
    r.check("actual successful workflow outcomes",
            outcome["carrier_commit"] == COMMIT and str(outcome["run_id"]) == str(run_id)
            and outcome["controls"] == outcome["gate"] == "success"
            and outcome["canonical_integration"] is False
            and outcome["acceptance_requires"] == PASS + " plus exactly one actual audit stage")

    cwd = PurePosixPath(stage["cwd"])
    r.check("actual isolated run directory",
            cwd.is_absolute() and ".." not in cwd.parts and cwd.name == "work"
            and cwd.parent.name == f"p196-r75-word40-{run_id}")
    expected_command = [str(cwd.parent / "tools" / m["runtime"]["lean_path"]), *FLAGS, "ImportedAudit.lean"]
    r.check("only strict final audit command", same(stage["command"], expected_command))
    r.check("actual passed audit receipt",
            stage["stage"] == "imported-audit" and stage["kind"] == "audit"
            and stage["module"] is None and stage["status"] == "PASSED"
            and integer(stage["exit_code"]) and stage["exit_code"] == 0
            and stage["timed_out"] is False and stage["error_class"] is None
            and "integrity_error" not in stage and "produced_object_sha256" not in stage)
    r.check("strict original resource receipt",
            same(stage["policy"], m["policy"])
            and len(stage["cpu_affinity"]) == 1
            and integer(stage["cpu_affinity"][0]) and stage["cpu_affinity"][0] >= 0
            and isinstance(stage["seconds"], (int, float)) and not isinstance(stage["seconds"], bool)
            and math.isfinite(stage["seconds"]) and 0 <= stage["seconds"] < 30)
    r.check("complete actual source/object stage context",
            same(stage["source_hashes"], sources) and same(stage["prior_objects"], objects))
    for name, count in [("audit-only-before-bindings.json", 0), ("audit-only-after-bindings.json", 1)]:
        r.check("exact " + name, same(z.obj(name), {
            "source_hashes": sources, "object_hashes": objects,
            "audit_sha256": AUDIT, "native_processes_started": count,
        }))
    r.check("ordered actual UTC timestamps",
            timestamp(start["utc"]) <= timestamp(stage["started_at_utc"])
            <= timestamp(stage["finished_at_utc"]) <= timestamp(result["finished_at_utc"]))

    log = z.read("logs/imported-audit.log", stage["log_sha256"]).decode()
    axioms, rendered_types = parse_log(log, endpoints, r, "actual audit")
    r.check("actual axiom result agreement",
            same(result["imported_axioms"], axioms)
            and same(z.obj("axiom-audit.json"), {
                "status": "PASSED", "expected": endpoints, "observed": axioms,
                "allowed": sorted(ALLOWED), "objects": objects,
            }))

    original_types = {}
    original_stages = []
    for index, target in enumerate(m["targets"], 1):
        old_log = prior.read(f"logs/{index:02d}-imported-audit.log").decode()
        _, types = parse_log(old_log, target["endpoints"], r, "original " + target["module"])
        original_types.update(types)
        acceptance = prior.obj(f"{index:02d}-module-acceptance.json")
        for kind in ["compile", "replay", "imported-audit"]:
            name = f"{index:02d}-{kind}"
            receipt_raw = prior.read(name + ".json", acceptance["receipts"][kind]["sha256"])
            receipt = json.loads(receipt_raw)
            old_log_raw = prior.read("logs/" + name + ".log", receipt["log_sha256"])
            r.check("preserved passed original stage " + name,
                    receipt["status"] == "PASSED" and receipt["exit_code"] == 0)
            original_stages.append({
                "stage": name, "receipt_sha256": digest(receipt_raw),
                "log_sha256": digest(old_log_raw), "status": receipt["status"],
            })
    types_report = []
    for endpoint in endpoints:
        actual_normalized = " ".join(rendered_types[endpoint].split())
        original_normalized = " ".join(original_types[endpoint].split())
        r.check("same complete original printed type " + endpoint,
                actual_normalized == original_normalized)
        types_report.append({
            "endpoint": endpoint, "rendered_type": rendered_types[endpoint],
            "normalized_type_sha256": digest(actual_normalized.encode()),
            "same_original_printed_type": True, "axioms": axioms[endpoint],
        })
    r.data.update({
        "status": "PASS_ACTUAL_FINAL40_ARTIFACT_REVIEW",
        "actual_gate_status": result["status"],
        "allocation": allocation,
        "actual_native_processes": 1, "actual_stages": 1,
        "actual_producer_compilations": 0, "actual_producer_replays": 0,
        "actual_dependency_compilations": 0, "actual_dependency_replays": 0,
        "actual_stage_seconds": stage["seconds"],
        "actual_stage_policy": stage["policy"],
        "actual_command": stage["command"],
        "actual_stage_receipt_sha256": digest(z.read("imported-audit.json")),
        "actual_log_sha256": digest(z.read("logs/imported-audit.log")),
        "actual_result_sha256": digest(z.read("result.json")),
        "actual_members": z.inventory,
        "actual_member_count": len(z.names),
        "original_passed_stages": original_stages,
        "printed_types_and_axioms": types_report,
        "printed_type_count": len(types_report),
        "axiom_endpoint_count": len(axioms),
        "allowed_axioms": sorted(ALLOWED),
        "historical_qualification": m["audit_only_plan"]["historical_qualification"],
        "actual_final40_gate_verified": True,
        "full_p196_resolution": False,
    })

def render_markdown(report):
    lines = ["# Word40 actual artifact review", "", "**" + report["status"] + "**", ""]
    if report["status"] != "PASS_ACTUAL_FINAL40_ARTIFACT_REVIEW":
        lines += ["Failure: " + report.get("failure", "unspecified"), "",
                  "No accepted result is asserted.", ""]
    else:
        i = report["identity"]
        lines += [
            f"Run {i['run_id']}; job {i['job_id']}; attempt {i['run_attempt']}; artifact {i['artifact_id']}.",
            "", "Carrier: " + i["carrier_commit"] + ".",
            "", f"Raw ZIP: {i['artifact_bytes']:,} bytes; SHA-256 " + report["artifact_sha256"] + ".",
            "", "## Actual acceptance",
            "", f"The actual strict audit passed in {report['actual_stage_seconds']:.9f} seconds.",
            "Exactly one native audit stage/process is recorded. Producer/dependency compilation 和 replay counts remain zero.",
            "The complete 40 printed types match the original accepted per-module outputs after whitespace normalization. All 40 axiom reports match the result 和 axiom-audit records.",
            "", "All 13 original source/object pairs are byte-identical. The full original failed artifact, 12 passed original stages, three dependency archives, 和 original runtime context are retained.",
            "The original failed final audit remains failed in that preserved history.",
            "", "## Actual evidence identities", "",
            "| Evidence | SHA-256 |", "| --- | --- |",
            "| Stage receipt | " + report["actual_stage_receipt_sha256"] + " |",
            "| Actual audit log | " + report["actual_log_sha256"] + " |",
            "| Actual result | " + report["actual_result_sha256"] + " |",
            "| Retained original artifact | " + report["original_archive_sha256"] + " |",
            "", "The JSON report contains every raw ZIP member hash, every original pair, every passed original receipt/log hash, 和 all 40 complete printed types/axiom reports.",
            "", "## Scope", "",
            report["historical_qualification"],
            "This confirms the frozen finite-window Word40 expected-type/axiom gate. P196 remains UNDECIDED. Canonical integration, DFS, physical agreement, C++ execution, 和 all-time decimal196 remain separate.",
            "",
        ]
    lines += [
        "## Reviewer execution boundary", "",
        "The review reads local ZIP/JSON/source/log bytes. It launches zero Lean/checker processes, restores no runtime, performs zero network/download operations, 和 publishes nothing.",
        "External artifact/run/job identity is supplied by the execution owner; this offline tool binds those supplied values to the raw ZIP 和 internal evidence.",
        "", f"Completed metadata checks: {report['check_count']}.", "",
    ]
    return "\n".join(lines)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--identity", required=True)
    parser.add_argument("--packet-root", default=str(Path(__file__).resolve().parent / "packet"))
    parser.add_argument("--output-json", required=True)
    parser.add_argument("--output-md", required=True)
    args = parser.parse_args()
    outputs = [Path(args.output_json).resolve(), Path(args.output_md).resolve()]
    protected = [Path(args.artifact).resolve(), Path(args.identity).resolve(), Path(__file__).resolve()]
    packet = Path(args.packet_root).resolve()
    if len(set(outputs)) != 2 or any(p in protected or p == packet or packet in p.parents for p in outputs):
        parser.error("Output paths must be distinct review files outside the input packet")
    r = Review()
    try:
        review_artifact(args, r)
    except Exception as exc:
        r.data["status"] = "FAIL_ACTUAL_ARTIFACT_REVIEW"
        r.data["failure"] = type(exc).__name__ + ": " + str(exc)
        r.data["actual_final40_gate_verified"] = False
    r.data["reviewed_at_utc"] = datetime.now(timezone.utc).isoformat()
    r.data["review_tool_sha256"] = digest(Path(__file__).read_bytes())
    r.data["check_count"] = len(r.checks)
    r.data["checks"] = r.checks
    for p, text in [
        (outputs[0], json.dumps(r.data, indent=2, sort_keys=True, ensure_ascii=False) + "\n"),
        (outputs[1], render_markdown(r.data)),
    ]:
        p.parent.mkdir(parents=True, exist_ok=True)
        temp = p.with_name(p.name + ".tmp")
        temp.write_text(text)
        os.replace(temp, p)
    print(json.dumps({
        "status": r.data["status"], "checks": len(r.checks),
        "actual_native_processes": r.data.get("actual_native_processes"),
        "printed_types": r.data.get("printed_type_count"),
        "axiom_endpoints": r.data.get("axiom_endpoint_count"),
        "failure": r.data.get("failure"),
        "reviewer_native_processes": 0,
        "output_json": str(outputs[0]), "output_md": str(outputs[1]),
    }))
    return 0 if r.data["status"] == "PASS_ACTUAL_FINAL40_ARTIFACT_REVIEW" else 1

if __name__ == "__main__":
    raise SystemExit(main())
