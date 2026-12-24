#!/usr/bin/env python3
"""Assemble exact accepted component bytes and their original evidence; never run Lean."""
from pathlib import Path
import hashlib
import json
import re
import stat
import zipfile
ROOT = Path("/dev/shm/p196-r70-c4-carrier")
RESULTS = Path("/workspace/scratch/37786516200e/p196_formalizer70/verification/results")
ROOTS = ["P196Research13.BMiddleActual", "P196Research13.BDeltaOneExactValue",
         "P196.ExactModulo99Periods.Main", "P196.Drafts.Agent1CeilhalfVerification.PairWeights"]
TOOLCHAIN = "leanprover/lean4:v4.19.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLOCK = "P196Research70.BDeltaOneClockResidue"
TEMPORAL = "P196.Agent119EightFamilies.TemporalResidues"
ARCHIVES = {
 "time": {"path": str(RESULTS / "sharp_time51680131831/artifact17806925843.zip"),
          "artifact_id": 17806925843, "run_id": 51680131831,
          "source_commit": "69184d2851cc80f7156a8ab2d0b390ecf2841e51",
          "sha256": "0ad42af8e4fc4f17b8836205fde0c89a9536cc9383e687b38598206ec3fc4ada"},
 "frontier": {"path": str(RESULTS / "frontier51674333393/artifact17804611432.zip"),
          "artifact_id": 17804611432, "run_id": 51674333393,
          "source_commit": "93b621317060d807ec3adf65f2ae0d12af356280",
          "sha256": "e2987d169d8395afef8e9bc5c1505690c903ee577645d69ad95b6df2e19e223a"},
 "gate5": {"path": str(ROOT / "intake/original_gate5_17791409213.zip"),
          "artifact_id": 17791409213, "run_id": 51645671927,
          "source_commit": "5f7ca5743b0879454e566107c80a7f2755373e4e",
          "sha256": "700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a"},
}
CHECKS = []
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def ident(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
def require(condition, label):
    CHECKS.append({"label": label, "passed": bool(condition)})
    if not condition:
        raise ValueError(label)
def write_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(raw)
    return ident(raw)
def printed_axioms(raw):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    text = raw.decode()
    require(not pattern.sub("", text).strip(), "original imported audit has no extra diagnostic")
    result = {}
    for m in pattern.finditer(text):
        require(m[1] not in result, "unique original printed declaration")
        result[m[1]] = [x.strip() for x in (m[2] or "").split(",") if x.strip()]
    return result
def project_imports(source):
    return [x for x in re.findall(r"^import\s+([^\s]+)", source.decode(), re.M)
            if x.startswith(("P196.", "P196Research13.", "P196Research70."))]
def reach(graph, roots):
    seen, todo = set(), list(roots)
    while todo:
        n = todo.pop()
        if n in seen: continue
        if n not in graph:
            require(n in ["Std", "Lean", "Init"] or n.startswith(("Std.", "Lean.", "Init.")),
                    "only official runtime leaves: " + n)
            continue
        seen.add(n); todo.extend(graph[n])
    return seen

ROOT.mkdir(parents=True, exist_ok=True)
PACKAGE = ROOT / "package"
require(not PACKAGE.exists(), "fresh owned carrier package")
PACKAGE.mkdir()
opened, inventories = {}, {}
for label, spec in ARCHIVES.items():
    path = Path(spec["path"]); data = path.read_bytes()
    require(sha(data) == spec["sha256"], "exact original ZIP: " + label)
    spec.update(ident(data), carrier_path="original_archives/" + label + "-" + str(spec["artifact_id"]) + ".zip")
    z = zipfile.ZipFile(path); opened[label] = z; infos = z.infolist()
    require(len(infos) == len({x.filename for x in infos}), "unique original archive members: " + label)
    inventory = []
    for info in sorted(infos, key=lambda x: x.filename):
        p = Path(info.filename)
        require(not p.is_absolute() and ".." not in p.parts and "\\" not in info.filename
                and not stat.S_ISLNK(info.external_attr >> 16), "safe original member: " + label + "/" + info.filename)
        if not info.is_dir(): inventory.append({"path": info.filename, **ident(z.read(info))})
    inventories[label] = inventory
    write_json(PACKAGE / "evidence" / (label + "-original-member-inventory.json"),
               {"original_archive": spec, "original_file_count": len(inventory), "files": inventory})
def raw(label, path): return opened[label].read(path)
def doc(label, path): return json.loads(raw(label, path))
tp, fp = doc("time", "gate/pins.json"), doc("frontier", "gate/pins.json")
tr, fr = doc("time", "gate/receipt.json"), doc("frontier", "gate/receipt.json")
require(tr["status"] == "R70_SHARP_FRONTIER_TIME_GATE_PASSED" and
        fr["status"] == "R70_FRONTIER_ADAPTER_GATE_PASSED", "both original consumer carriers actually accepted")
for label, p, r in [("time", tp, tr), ("frontier", fp, fr)]:
    require(r["all_requested_module_gates_passed"] and r["workflow_commit"] == ARCHIVES[label]["source_commit"]
            and str(r["workflow_run"]) == str(ARCHIVES[label]["run_id"]), "original carrier run and source: " + label)
    require(r["pins_sha256"] == sha(raw(label, "gate/pins.json")) and p["toolchain"] == TOOLCHAIN,
            "exact original pins and toolchain: " + label)
    require(r["dependency_snapshot_before_native"] == r["dependency_snapshot_after_native"],
            "original accepted imports unchanged: " + label)
require(tp["dependencies"] == fp["dependencies"] and len(tp["dependencies"]) == 78,
        "all original78 tuples agree across both carriers")
require(tp["runtime"] == fp["runtime"], "one exact original runtime identity")
nodes, payloads = {}, {}
def add_node(module, imports, files, cohort, acceptance, original_record):
    require(module not in nodes, "one identity per staged module: " + module)
    binding = []
    for ext, data, origin in files:
        path = "lean/" + module.replace(".", "/") + ext
        require(path not in payloads, "one exact source/object/trace path")
        payloads[path] = data
        binding.append({"path": path, **ident(data), "original_payload": origin})
    source = next(data for ext, data, _ in files if ext == ".lean")
    require(project_imports(source) == [n for n in imports if n.startswith(("P196.", "P196Research13.", "P196Research70."))],
            "actual source imports agree with original pins: " + module)
    nodes[module] = {"module": module, "imports": imports, "cohort": cohort, "files": binding,
                     "acceptance": acceptance, "original_record": original_record,
                     "new_native_stages": 0, "new_mathematical_credit": False}

gm = doc("gate5", "manifest.json")
container = {r["module"]: r for r in gm["modules"]}
require(gm["source_commit"] == ARCHIVES["gate5"]["source_commit"] and gm["toolchain"] == TOOLCHAIN,
        "original Gate5 payload carrier metadata")
for name, key in [("manifest.json", "manifest_sha256"), ("verification.json", "report_sha256"),
                  ("kernel-replay-ok.json", "ledger_sha256"), ("native_replay_ledger_binding.json", "binding_sha256")]:
    require(raw("gate5", name) == raw("time", "gate/original_metadata/accepted_Gate5/" + name) and
            sha(raw("gate5", name)) == tp["accepted_Gate5"][key], "same original Gate5 metadata: " + name)
ar = doc("time", "gate/original_metadata/accepted_A6/verification.json")
al = doc("time", "gate/original_metadata/accepted_A6/kernel-replay-ok.json")
old12 = doc("time", "gate/original_metadata/accepted_Gate12/direct196-e764-verification.json")
for row in tp["dependencies"]:
    module = row["module"]; files = []; pieces = {}
    for f in row["files"]:
        data = raw("gate5", f["path"]); ext = Path(f["path"]).suffix
        require(len(data) == f["bytes"] and sha(data) == f["sha256"], "original core bytes: " + f["path"])
        pieces[ext] = data; files.append((ext, data, {"archive": "gate5", "member": f["path"]}))
    require(set(pieces) == {".lean", ".olean", ".trace"} and
            sha(TOOLCHAIN.encode() + pieces[".olean"] + pieces[".trace"]) == row["accepted_kernel_key"],
            "unchanged original core toolchain/object/trace key: " + module)
    require(container[module]["source_sha256"] == sha(pieces[".lean"]) and
            container[module]["olean_sha256"] == sha(pieces[".olean"]) and
            container[module]["imports"] == row["imports"], "Gate5 exact source/object manifest: " + module)
    label = "accepted_A6" if row["evidence"] == "A6 original ledger" else "accepted_Gate12"
    report = ar if label == "accepted_A6" else old12
    key = al[module] if label == "accepted_A6" else report["phases"]["kernel_replay"]["accepted_module_keys"][module]
    require(report["status"] == "passed" and not report["errors"] and key == row["accepted_kernel_key"]
            and report["source_modules_sha256"][module] == sha(pieces[".lean"]), "original core accepted origin: " + module)
    add_node(module, row["imports"], files, "original_core", {
        "kind": "original_source_object_trace_key", "accepted_kernel_key": key,
        "origin": tp[label], "payload_carrier_origin": tp["accepted_Gate5"],
        "original_report_source_commit": report["source_commit"]}, row)
r13_interfaces = {}
for p in [tp, fp]:
    for row in p["upstream_modules"]:
        if row["module"] in r13_interfaces:
            previous = r13_interfaces[row["module"]]
            require({k: v for k, v in row.items() if k != "source_sha256"} ==
                    {k: v for k, v in previous.items() if k != "source_sha256"},
                    "same exact overlapping R13 theorem interface")
            if "source_sha256" in previous and "source_sha256" in row:
                require(previous["source_sha256"] == row["source_sha256"], "same optional R13 source identity")
            r13_interfaces[row["module"]] = {**previous, **row}
        else:
            r13_interfaces[row["module"]] = row
r13_specs = {}
for label, p in [("time", tp), ("frontier", fp)]:
    for row in p["accepted_R13"]["components"]:
        if row["module"] in r13_specs:
            old_label, old = r13_specs[row["module"]]
            for field in ["source_sha256", "source_bytes", "object_sha256", "object_bytes"]:
                require(old[field] == row[field], "same overlapping R13 identity: " + field)
            for ext in [".lean", ".olean"]:
                member = "gate/accepted_component_objects/" + row["module"].replace(".", "/") + ext
                require(raw(label, member) == raw(old_label, member), "byte-identical overlapping R13 payload")
        else: r13_specs[row["module"]] = (label, row)
require(len(r13_specs) == 4, "exact FullWord, ExactValue, Projection, Actual components")

for module, (label, row) in r13_specs.items():
    if "source_sha256" in r13_interfaces[module]:
        require(r13_interfaces[module]["source_sha256"] == row["source_sha256"],
                "optional interface source hash equals actual accepted source identity")
    p = tp if label == "time" else fp
    outer = p["accepted_R13"]["artifacts"][row["origin"]]
    prefix = "gate/component_provenance/accepted_R13_" + row["origin"] + "/"
    require(sha(raw(label, prefix + "receipt.json")) == outer["receipt_sha256"] and
            sha(raw(label, prefix + "pins.json")) == outer["pins_sha256"], "exact R13 outer evidence")
    if row.get("evidence_prefix"):
        prefix += row["evidence_prefix"]
        require(sha(raw(label, prefix + "receipt.json")) == row["evidence_receipt_sha256"] and
                sha(raw(label, prefix + "pins.json")) == row["evidence_pins_sha256"], "exact original FullWord nested evidence")
    report, old_pins = doc(label, prefix + "receipt.json"), doc(label, prefix + "pins.json")
    states = [x for x in report["modules"] if x["module"] == module]
    require(len(states) == 1, "one original R13 component state")
    state = states[0]
    require(state["status"] == "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED" and state["same_object"] is True
            and state["source_sha256"] == row["source_sha256"] and
            all(state[k] == row["object_sha256"] for k in
                ["object_sha256_before_replay", "object_sha256_after_replay", "object_sha256_after_audit"]),
            "original R13 component passed with the same source/object")
    log_members = {}
    for kind, stage_label in row["steps"].items():
        steps = [s for s in report["steps"] if s["label"] == stage_label]
        require(len(steps) == 1 and steps[0]["exit"] == 0 and steps[0]["status"] == "PASSED"
                and not steps[0]["wall_timeout"], "original R13 component stage passed")
        member = prefix + stage_label + ".log"
        require(sha(raw(label, member)) == steps[0]["log_sha256"], "exact original R13 stage log")
        log_members[kind] = {"archive": label, "member": member, **ident(raw(label, member))}
    findings = printed_axioms(raw(label, log_members["imported_audit"]["member"]))
    require(findings == state["axioms"] and
            set(findings) == set(r13_interfaces[module]["audited_endpoints"]) and
            all(set(xs) <= ALLOWED for xs in findings.values()), "complete original R13 public audit")
    files = []
    for ext, field, size in [(".lean", "source_sha256", "source_bytes"), (".olean", "object_sha256", "object_bytes")]:
        member = "gate/accepted_component_objects/" + module.replace(".", "/") + ext
        data = raw(label, member)
        require(sha(data) == row[field] and len(data) == row[size], "exact accepted R13 payload")
        files.append((ext, data, {"archive": label, "member": member}))
    add_node(module, r13_interfaces[module]["imports"], files, "researcher13_component", {
        "kind": "original_component_compile_same_object_replay_imported_audit",
        "original_run_id": int(report["workflow_run"]), "original_run_attempt": int(report["workflow_attempt"]),
        "original_source_commit": report["workflow_commit"], "original_aggregate_status": report["status"],
        "original_component_status": state["status"], "receipt": {"archive": label, "member": prefix + "receipt.json",
            **ident(raw(label, prefix + "receipt.json"))},
        "pins": {"archive": label, "member": prefix + "pins.json", **ident(raw(label, prefix + "pins.json"))},
        "carrier_origin": outer, "original_identity": row.get("original_identity", outer),
        "native_stage_logs": log_members, "axioms": findings,
        "trace_exists": False, "scoped_kernel_key_assigned": False}, row)
clock_prefix = "gate/component_provenance/accepted_clock/"
clock = doc("time", clock_prefix + "receipt.json")
clock_pins = doc("time", clock_prefix + "pins.json")
old = doc("time", clock_prefix + "original_full92af_report.json")
require(sha(raw("time", clock_prefix + "receipt.json")) == tp["accepted_clock"]["receipt_sha256"] and
        clock["status"] == "R70_CLOCK_GATE_PASSED", "actual original accepted Clock receipt")
legacy_states = {x["module"]: x for x in clock["legacy_modules"]}

for row in tp["accepted_legacy_modules"]:
    module = row["module"]; product = tp["accepted_clock"]["products"][module]; state = legacy_states[module]
    require(old["source_modules_sha256"][module] == row["source_sha256"] == product["source_sha256"]
            and old["phases"]["kernel_replay"]["accepted_module_keys"][module] == row["accepted_kernel_key"],
            "unchanged established source attribution: " + module)
    files = []
    for ext, field, size in [(".lean", "source_sha256", "source_bytes"), (".olean", "object_sha256", "object_bytes")]:
        member = "gate/accepted_component_objects/" + module.replace(".", "/") + ext
        data = raw("time", member)
        require(sha(data) == product[field] and len(data) == product[size], "exact original accepted legacy product")
        files.append((ext, data, {"archive": "time", "member": member}))
    if module == TEMPORAL:
        member = "gate/accepted_component_objects/" + module.replace(".", "/") + ".trace"
        trace = raw("time", member)
        require(sha(trace) == product["trace_sha256"] and len(trace) == product["trace_bytes"],
                "original Temporal trace exists unchanged")
        require(sha(TOOLCHAIN.encode() + files[1][1] + trace) == row["accepted_kernel_key"],
                "original Temporal source/object/trace key")
        require(state["status"] == "ORIGINAL_ACCEPTED_CARRIER_REUSED" and state["recompiled"] is False
                and state["replayed"] is False and state["imported_audit_compilations"] == 0,
                "Temporal original acceptance reused without native repetition")
        files.append((".trace", trace, {"archive": "time", "member": member}))
        original = doc("time", clock_prefix + "temporal_original/report.json")
        binding = doc("time", clock_prefix + "temporal_original/binding.json")
        require(original["status"] == "passed" and not original["errors"] and
                original["source_modules_sha256"][module] == product["source_sha256"] and
                original["phases"]["kernel_replay"]["accepted_module_keys"][module] == row["accepted_kernel_key"],
                "original Temporal accepted report binds current bytes")
        acceptance = {"kind": "original_source_object_trace_key", "accepted_kernel_key": row["accepted_kernel_key"],
            "original_source_commit": original["source_commit"], "original_run_id": binding["run_id"],
            "original_binding": binding, "original_carrier": clock_pins["accepted_temporal_carrier"],
            "receipt_member": clock_prefix + "temporal_original/report.json", "receipt_archive": "time",
            "receipt_sha256": sha(raw("time", clock_prefix + "temporal_original/report.json"))}
    else:
        require(state["status"] == "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED" and state["same_object"] is True and
                state["compile_mode"] == "unchanged_established_recovery" and state["new_mathematical_credit"] is False and
                all(state[k] == product["object_sha256"] for k in
                    ["object_sha256_before_replay", "object_sha256_after_replay", "object_sha256_after_audit"]),
                "same previously recovered object accepted through all original stages")
        logs = {}
        for kind, label in product["steps"].items():
            steps = [s for s in clock["steps"] if s["label"] == label]
            require(len(steps) == 1 and steps[0]["exit"] == 0 and steps[0]["status"] == "PASSED"
                    and not steps[0]["wall_timeout"], "original legacy recovery stage passed")
            member = clock_prefix + label + ".log"
            require(sha(raw("time", member)) == steps[0]["log_sha256"], "original recovery stage log")
            logs[kind] = {"archive": "time", "member": member, **ident(raw("time", member))}
        findings = printed_axioms(raw("time", logs["imported_audit"]["member"]))
        require(findings == state["axioms"] and set(findings) == set(row["audited_endpoints"]) and
                all(set(xs) <= ALLOWED for xs in findings.values()), "complete original recovery imported audit")
        acceptance = {"kind": "original_unchanged_legacy_recovery_component",
            "original_run_id": int(clock["workflow_run"]), "original_source_commit": clock["workflow_commit"],
            "original_component_status": state["status"], "original_aggregate_status": clock["status"],
            "receipt": {"archive": "time", "member": clock_prefix + "receipt.json",
                        **ident(raw("time", clock_prefix + "receipt.json"))},
            "original_established_source_commit": old["source_commit"],
            "historical_old_object_key_only": row["accepted_kernel_key"],
            "current_object_has_trace": False, "current_object_scoped_kernel_key_assigned": False,
            "original_compile_mode": state["compile_mode"], "original_new_mathematical_credit": False,
            "native_stage_logs": logs, "axioms": findings}
    add_node(module, row["imports"], files, "established_legacy", acceptance,
             {"historical_established_source_pin": row, "accepted_current_product": product})

graph = {n: r["imports"] for n, r in nodes.items()}
selected = reach(graph, ROOTS)
require(selected == set(nodes) and len(nodes) == 86, "exact minimal four-root86-module accepted union")
require(len(payloads) == 251 and sum(p.endswith(".lean") for p in payloads) == 86 and
        sum(p.endswith(".olean") for p in payloads) == 86 and sum(p.endswith(".trace") for p in payloads) == 79,
        "exact86 sources,86 objects,79 original traces")
bindings = {path.removeprefix("lean/"): sha(data) for path, data in payloads.items()}
for module, node in nodes.items():
    for f in node["files"]:
        key = f["path"].removeprefix("lean/")
        observed = []
        for receipt in [tr, fr]:
            if key in receipt["dependency_snapshot_before_native"]:
                observed.append(receipt["dependency_snapshot_before_native"][key])
        require(observed and all(x == f["sha256"] for x in observed),
                "staged binding matches every original consumer overlap: " + key)
minimal_root = Path("/workspace/scratch/37786516200e/p196_formalizer70/integration/wide_b_c4_minimal_intake")
minimal = json.loads((minimal_root / "accepted-minimal-closure.json").read_text())
minimal_bindings = json.loads((minimal_root / "expected-dependency-bindings.json").read_text())
require(len(minimal["nodes"]) == 81 and len(minimal_bindings) == 240 and set(minimal["nodes"]) <= set(nodes),
        "independent c4-only81-module scope is a strict carrier subset")
require(all(bindings[k] == v for k, v in minimal_bindings.items()), "independent240 bindings agree byte for byte")
require(all(graph[n] == minimal["nodes"][n]["imports"] for n in minimal["nodes"]),
        "independent accepted subset imports are unchanged")
write_json(PACKAGE / "evidence/independent-81-module-subset.json", {
    "status": "DEPENDENCY_IDENTITIES_ONLY_NO_NEW_TARGET_ACCEPTANCE",
    "original_independent_manifest_sha256": sha((minimal_root / "MANIFEST.json").read_bytes()),
    "modules": sorted(minimal["nodes"]), "file_bindings": minimal_bindings,
    "original_manifest_status": json.loads((minimal_root / "MANIFEST.json").read_text())["status"],
    "pending_target_source_included": False})
for path, data in payloads.items():
    target = PACKAGE / path; target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(data)
source_manifest = {
    "schema": "p196-r70-accepted-component-carrier-v1",
    "status": "ORIGINAL_ACCEPTED_COMPONENT_BYTES_REPACKED_NO_NEW_PROOF",
    "requested_roots": ROOTS, "accepted_module_count": 86, "file_binding_count": 251,
    "file_counts": {"lean": 86, "olean": 86, "trace": 79},
    "toolchain": TOOLCHAIN, "runtime_identity": tp["runtime"], "runtime_binaries_included": False,
    "one_common_source_commit_assigned": False, "synthetic_traces_or_keys_created": False,
    "new_native_processes": 0, "new_mathematical_credit": False, "pending_C4_source_included": False,
    "original_archives": {n: {k: v for k, v in a.items() if k != "path"} for n, a in ARCHIVES.items()},
    "nodes": nodes, "exact_dependency_bindings": bindings,
    "independent_minimal_subset": {"accepted_modules": 81, "file_bindings": 240,
        "manifest": "evidence/independent-81-module-subset.json"},
}
write_json(PACKAGE / "SOURCE_OBJECT_MANIFEST.json", source_manifest)
write_json(PACKAGE / "DATA_CHECKS.json", {"status": "ALL_DATA_IDENTITY_CHECKS_PASSED",
    "checks_passed": len(CHECKS), "checks_total": len(CHECKS), "checks": CHECKS,
    "native_processes": 0, "builder": ident(Path(__file__).read_bytes())})
readme = """# Accepted component evidence carrier

This single archive contains the exact accepted source/object/evidence closure for four requested roots:
P196Research13.BMiddleActual; P196Research13.BDeltaOneExactValue;
P196.ExactModulo99Periods.Main; P196.Drafts.Agent1CeilhalfVerification.PairWeights.

The minimal union contains86 accepted modules 和251 files:86 sources,86 objects,79 original traces.
The separate c4-only intake has81 accepted modules 和240 bindings; it is an exact subset of this carrier.

Only lean/ is the reusable project object namespace. The three original ZIPs are preserved in full
under original_archives/, with complete original member/hash inventories in evidence/.
SOURCE_OBJECT_MANIFEST.json binds every staged file to its original carrier member, accepted origin,
source/object hashes, exact import edges 和 recorded native acceptance. DATA_CHECKS.json records the
data-only assembly checks. The official Lean4.19 runtime is an external prerequisite pinned by identity.

Each component retains its actual original source commit, run, receipt 和 acceptance scheme.
FullWord, ExactValue 和 Projection retain the distinction between original FAILED aggregates 和
successful individual component stages. Actual retains its separate successful original origin.
Arithmetic, PairWeights 和 Main reuse the three already accepted unchanged-source recovery objects;
their historical full92af keys are metadata only. No trace or replacement key was created for them.
Temporal retains its original trace 和 accepted toolchain/object/trace key.

No new controller, native proof process, theorem acceptance or pending C4 source is included.
No common source commit is invented for this union. Original authorship 和 mathematical credit remain
with the established proofs. This carrier makes no global P196 resolution claim.
"""
(PACKAGE / "README.md").write_text(readme)
(PACKAGE / "assemble_carrier.py").write_bytes(Path(__file__).read_bytes())
for name in ["assemble_carrier.py", "assembly_stdout.log", "assembly_stderr.log", "correction.json"]:
    target = PACKAGE / "assembly_history/attempt1" / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes((ROOT / "history/attempt1" / name).read_bytes())
members = {}
for path in sorted(PACKAGE.rglob("*")):
    if path.is_file(): members[path.relative_to(PACKAGE).as_posix()] = path
for spec in ARCHIVES.values(): members[spec["carrier_path"]] = Path(spec["path"])
inventory = [{"path": name, **ident(path.read_bytes())} for name, path in sorted(members.items())]
write_json(ROOT / "CARRIER_MEMBER_INVENTORY.json", {"files": inventory, "member_count": len(inventory),
    "accepted_namespace_file_count": 251, "full_original_archives_included": 3})
out = ROOT / "accepted-four-root-components.zip"
require(not out.exists(), "one immutable output carrier")
with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as carrier:
    for name, path in sorted(members.items()):
        info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
        info.create_system = 3; info.external_attr = 0o100644 << 16
        info.compress_type = zipfile.ZIP_STORED if name.startswith("original_archives/") else zipfile.ZIP_DEFLATED
        carrier.writestr(info, path.read_bytes(), compresslevel=9)
with zipfile.ZipFile(out) as carrier:
    require(len(carrier.namelist()) == len(inventory), "complete packaged member list")
    for row in inventory:
        data = carrier.read(row["path"])
        require(len(data) == row["bytes"] and sha(data) == row["sha256"], "exact packaged member: " + row["path"])
for z in opened.values(): z.close()
result = {"schema": "p196-r70-accepted-component-carrier-result-v1",
    "status": "COMPLETE_ORIGINAL_ACCEPTED_COMPONENT_CARRIER",
    "carrier": {"path": str(out), **ident(out.read_bytes())},
    "source_object_manifest": ident((PACKAGE / "SOURCE_OBJECT_MANIFEST.json").read_bytes()),
    "member_inventory": ident((ROOT / "CARRIER_MEMBER_INVENTORY.json").read_bytes()),
    "member_count": len(inventory), "accepted_modules": 86, "accepted_file_bindings": 251,
    "checks_passed": len(CHECKS), "checks_total": len(CHECKS), "native_processes": 0,
    "original_Gate5_local_downloads": 1, "original_Time_Frontier_new_downloads": 0,
    "new_controller": False, "ref_changes": 0, "new_C4_acceptance_claimed": False}
write_json(ROOT / "ASSEMBLY_RESULT.json", result)
write_json(ROOT / "FINAL_DATA_CHECKS.json", {"status": "ALL_DATA_IDENTITY_CHECKS_PASSED", "checks": CHECKS, "native_processes": 0})
print(json.dumps(result, indent=2))
