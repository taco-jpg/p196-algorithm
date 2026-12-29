#!/usr/bin/env python3
"""File-only preparation. Never imports or launches the native controller or a proof tool."""
import ast
import datetime
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parent

def pin(path):
    path = Path(path)
    b = path.read_bytes()
    return {"path": str(path), "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}

def equal(got, ref):
    if any(got[k] != ref[k] for k in ("bytes", "sha256", "git_blob")):
        raise RuntimeError("Identity mismatch: " + str(ref))

def verify(ref):
    got = pin(ref["path"])
    equal(got, ref)
    return got

def write(relative, raw):
    rel = Path(relative)
    if rel.is_absolute() or ".." in rel.parts:
        raise RuntimeError("Unsafe relative path")
    path = ROOT / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw if isinstance(raw, bytes) else raw.encode())
    return pin(path)

def js(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"

def main():
    data = json.loads((ROOT / "INPUT.json").read_text())
    if data["root"] != str(ROOT):
        raise RuntimeError("Root mismatch")
    for name in ("PLAN.json", "PREPARATION_REPORT.json", "ATTEMPT_STARTED.json", "RESULT.json"):
        if (ROOT / name).exists():
            raise RuntimeError("Existing preparation or attempt: " + name)
    verify(data["controller"])
    verify(data["controller_runtime"])
    ast.parse((ROOT / "CONTROLLER.py").read_text())
    if data["native_execution_authorized"] is not False or data["final_manager_activation"] is not None:
        raise RuntimeError("Preparation must remain disabled")
    history = {}
    original_before = []
    for item in data["original_snapshots"]:
        original_before.append(verify({"path": item["local_path"], **item["pin"]}))
        dest = write("history/original/" + item["path"], item["body"])
        equal(dest, item["pin"])
        history["original:" + item["path"]] = dest
    disposition = write("history/MANAGER365_DISPOSITION.json", data["disposition"]["body"])
    equal(disposition, data["disposition"])
    history["manager_disposition"] = disposition
    for name in ("group_RSS_supervisor", "reviewed_disabled_MLow_controller"):
        rec = data["reuse_evidence"][name]
        body = rec["body"]
        expected = rec.get("pin", rec)
        dest = write("history/donors/" + name + ".py", body)
        equal(dest, expected)
        history["donor:" + name] = dest
    for existing in sorted((ROOT / "history").glob("CONTROLLER*")):
        if existing.is_file():
            history["preexecution:" + existing.name] = pin(existing)
    module = data["module"]
    relative_source = "sources/" + module.replace(".", "/") + ".lean"
    selected_source = write(relative_source, data["selected_source"]["body"])
    selected_audit = write("audit/ImportedAudit.lean", data["selected_audit"]["body"])
    equal(selected_source, data["selected_source"])
    equal(selected_audit, data["selected_audit"])
    direct_imports = re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)\s*$",
                               data["selected_source"]["body"], re.M)
    if direct_imports != ["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]:
        raise RuntimeError("Selected direct import changed")
    dependencies = []
    origins = []
    for rec in data["dependencies"]:
        sources = {}
        for kind, extension, folder in (("source", ".lean", "sources"), ("object", ".olean", "objects")):
            origin = verify(rec[kind])
            origins.append(origin)
            rel = folder + "/" + rec["module"].replace(".", "/") + extension
            dest = ROOT / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                raise RuntimeError("Existing provider destination")
            shutil.copyfile(origin["path"], dest)
            copied = pin(dest)
            equal(copied, origin)
            sources[kind] = copied
        dependencies.append({"module": rec["module"], **sources, "authority": rec["authority"],
                             "origin_source": rec["source"], "origin_object": rec["object"],
                             "policy": "COPY_ONLY_NO_ACCEPTED_PROVIDER_EXECUTION"})
    runtime_files = [verify(data["runtime"][k]) for k in ("compiler", "checker")]
    source_paths = {module: Path(selected_source["path"])}
    source_paths.update({x["module"]: Path(x["source"]["path"]) for x in dependencies})
    graph = {name: re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)\s*$", path.read_text(), re.M)
             for name, path in source_paths.items()}
    if graph != {
        module: ["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],
        "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction": ["P196.Foundations.LychrelDigitSums"],
        "P196.Foundations.LychrelDigitSums": []
    }:
        raise RuntimeError("Accepted provider closure differs")
    for folder in ("logs", "events", "preflight", "objects/ImportedAudits"):
        (ROOT / folder).mkdir(parents=True, exist_ok=True)
    target_base = ROOT / "objects" / module.replace(".", "/")
    target_base.parent.mkdir(parents=True, exist_ok=True)
    target_outputs = [str(target_base) + ".olean", str(target_base) + ".ilean"]
    audit_outputs = [str(ROOT / "objects/ImportedAudits/N1122Audit.olean"),
                     str(ROOT / "objects/ImportedAudits/N1122Audit.ilean")]
    if any(Path(p).exists() for p in target_outputs + audit_outputs):
        raise RuntimeError("Target outputs must not preexist")
    compiler = data["runtime"]["compiler"]["path"]
    checker = data["runtime"]["checker"]["path"]
    flags = ["-j1", "-DautoImplicit=false", "-DwarningAsError=true", "-DElab.async=false"]
    stages = [
        {"index": 1, "name": "strict_compile", "cwd": str(ROOT / "sources"),
         "argv": [compiler, *flags, "-o", target_outputs[0], "-i", target_outputs[1],
                  module.replace(".", "/") + ".lean"], "outputs": target_outputs,
         "active_cap_ns": 300000000000},
        {"index": 2, "name": "default_same_object_replay", "cwd": str(ROOT / "sources"),
         "argv": [checker, module], "outputs": [], "active_cap_ns": 120000000000},
        {"index": 3, "name": "full_imported_audit", "cwd": str(ROOT / "audit"),
         "argv": [compiler, *flags, "-o", audit_outputs[0], "-i", audit_outputs[1],
                  "ImportedAudit.lean"], "outputs": audit_outputs, "active_cap_ns": 300000000000}
    ]
    old_root = Path(data["original_root"])
    old_target = old_root / "objects" / module.replace(".", "/")
    observation_paths = {
        "result": str(old_root / "RESULT.json"),
        "attempt_start": str(old_root / "NATIVE_ATTEMPT_STARTED.json"),
        "olean": str(old_target) + ".olean", "ilean": str(old_target) + ".ilean",
        "compile_stdout": str(old_root / "logs/1-compile.stdout"),
        "compile_stderr": str(old_root / "logs/1-compile.stderr")
    }
    observation = []
    for name, path in observation_paths.items():
        p = Path(path)
        observation.append({"name": name, "path": path, "exists": p.exists(),
                            "identity": pin(p) if p.exists() else None})
    running_pin = next(x["pin"]["git_blob"] for x in data["original_snapshots"] if x["path"] == "RESULT.json")
    old_result = next(x for x in observation if x["name"] == "result")
    if not old_result["exists"] or old_result["identity"]["git_blob"] != running_pin:
        raise RuntimeError("Changed original result requires reconciliation")
    if any(x["exists"] for x in observation if x["name"] in ("olean", "ilean")):
        raise RuntimeError("Recovered original product requires reconciliation")
    plan = {
        "schema": "support388-N1122-isolated-recovery-plan-v1",
        "status": "DISABLED_AWAITING_INDEPENDENT_REVIEW_AND_FINAL_365_ACTIVATION",
        "root": str(ROOT), "module": module, "holder": 370, "operator": 388, "admission_owner": 365,
        "execution_authorized": False, "additional_allowance_allocated": False,
        "input": pin(ROOT / "INPUT.json"), "builder": pin(__file__),
        "controller": data["controller"], "controller_runtime": data["controller_runtime"],
        "disposition": disposition, "history": history,
        "selected": {"source": selected_source, "audit": selected_audit},
        "dependencies": dependencies, "dependency_graph": graph, "runtime_files": runtime_files,
        "environment": {"LEAN_SYSROOT": data["runtime"]["sysroot"], "LEAN_PATH": str(ROOT / "objects"),
                        "LEAN_NUM_THREADS": "1", "NO_COLOR": "1"},
        "required_claim_taskId": data["required_claim_taskId"],
        "preparation_claim_notice": data["preparation_claim_notice"],
        "old_accounting": data["original_accounting"], "bounds": data["bounds"],
        "endpoints": data["endpoints"], "public_arities": data["public_arities"],
        "stages": stages, "new_target_outputs": target_outputs + audit_outputs,
        "original_observation": {"paths": observation_paths, "running_snapshot_git_blob": running_pin,
                                 "policy": "Only read original files. Stop replacement on any changed outcome or recovered product; reuse an authenticated accepted result through manager365."},
        "prelaunch_freshness_ns": data["prelaunch_freshness_ns"],
        "cleanup_policy": "Managed signals are masked during launch/receipt and cleanup. Always attempt final group SIGKILL even after leader exit. Measure cumulative cleanup <=5 seconds and preserve any unresolved group state.",
        "resource_policy": "One CPU affinity and compiler worker, child-observed RLIMIT_AS 8 GiB; group RSS sampled at 25 ms nominal intervals with a 3 GiB limit. Sampling is not a continuous RSS or old-process containment guarantee.",
        "accepted_provider_executions": 0, "prior_theorem_replays": 0,
        "old_directory_mutations": 0, "native_launches": 0,
        "independent_controller_review": None, "final_manager_activation": None,
        "authentication_policy": "The controller checks supplied immutable bindings and claim expiry. Manager365 and Root370 verify the authenticity of external review, allocation, activation and current claim receipts.",
        "unknown_execution_qualification": data["history_qualification"]
    }
    plan_pin = write("PLAN.json", js(plan))
    activation_template = {
        "schema": "manager365-N1122-isolated-recovery-final-activation-v1",
        "holder": 370, "operator": 388, "plan_git_blob": plan_pin["git_blob"],
        "controller_git_blob": data["controller"]["git_blob"],
        "prelaunch_path": None, "prelaunch_git_blob": None,
        "disposition_git_blob": disposition["git_blob"],
        "source_git_blob": selected_source["git_blob"], "audit_git_blob": selected_audit["git_blob"],
        "manager_activation": {"agent": 365, "approved": False, "receipt": None},
        "root_activation": {"holder": 370, "approved": False, "receipt": None},
        "independent_controller_review": {"status": "PENDING", "reviewer": None, "receipt": None,
            "controller_git_blob": data["controller"]["git_blob"], "plan_git_blob": plan_pin["git_blob"]},
        "bounds": data["bounds"], "maximum_new_attempts": 1, "claim": None,
        "old_disposition": "ABANDONED_UNOBSERVED_NO_ACCEPTANCE",
        "unknown_old_execution_acknowledged": False,
        "cost_model": "UNKNOWN_OLD_PLUS_MEASURED_NEW", "combined_family_actual_bound": None
    }
    template = write("ACTIVATION_REQUIRED_TEMPLATE.json", js(activation_template))
    for original in original_before:
        verify(original)
    for original in origins:
        verify(original)
    report = {
        "schema": "support388-N1122-file-only-preparation-report-v1",
        "status": plan["status"], "plan": plan_pin, "controller": data["controller"],
        "input": plan["input"], "builder": plan["builder"], "activation_template": template,
        "selected": plan["selected"], "dependencies": dependencies, "runtime_files": runtime_files,
        "original_observation": observation,
        "original_snapshots_unchanged": True, "accepted_provider_origin_unchanged": True,
        "old_actual_active_seconds": None, "old_actual_cleanup_seconds": None,
        "old_actual_upper_bound_seconds": None, "new_native_processes_created": 0,
        "controller_imports": 0, "controller_preflight_calls": 0, "controller_run_calls": 0,
        "accepted_provider_executions": 0, "source_or_audit_edits": 0,
        "current_process_or_resource_probes": 0, "additional_allowance_allocated": False
    }
    report_pin = write("PREPARATION_REPORT.json", js(report))
    print(json.dumps({"status": report["status"], "plan": plan_pin, "report": report_pin,
                      "native_processes_created": 0, "controller_executions": 0}))

if __name__ == "__main__":
    try:
        main()
    except BaseException:
        import traceback
        failure = {"schema": "support388-N1122-file-only-preparation-failure-v1",
                   "error": traceback.format_exc(), "native_processes_created": 0,
                   "controller_executions": 0}
        path = ROOT / "PREPARATION_FAILURE.json"
        if not path.exists():
            with path.open("x") as f:
                f.write(js(failure))
        raise
