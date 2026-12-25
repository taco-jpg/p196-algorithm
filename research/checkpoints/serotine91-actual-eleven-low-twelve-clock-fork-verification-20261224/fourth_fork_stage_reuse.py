"""Read-only original-stage validator copied from the frozen low-fourth continuation."""
import hashlib
import json
from pathlib import Path

MODULES = ["P196.Direct196Nongrowth.ElevenLowFourthForkHistory"]

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def expected_audit(row):
    if row.get("audit_layout", "batched") == "interleaved":
        return row["audit_header"] + "\n".join(
            example + "\n#print axioms " + name + "\n"
            for example, name in zip(row["type_examples"], row["endpoints"]))
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + \
        "".join("#print axioms " + name + "\n" for name in row["endpoints"])


def validate_terminal_reuse(packet, control, h):
    """Read-only validation of two completed stages from the immutable failed run."""
    spec = control["terminal_stage_reuse"]
    h.require(spec["schema"] == "p196-r91-terminal-completed-stages-reuse-v1"
              and spec["module"] == MODULES[0] and spec["reused_stages"] == ["compile", "replay"]
              and spec["new_native_stages"] == 1, "Exact low-fourth partial-stage reuse required")
    history = packet / "provenance/terminal-stage-reuse"
    required = {"source.lean", "object.olean", "old-audit.lean", "compile.json", "compile.log",
                "replay.json", "replay.log", "failed-audit.json", "failed-audit.log",
                "dependency-reuse.json", "module-result.json", "run-result.json",
                "control.json", "runtime-receipt.json", "publication-manifest.json", "module-control.json"}
    h.require(set(spec["files"]) == required, "Exact historical file set required")
    for name, pin in spec["files"].items():
        path = history / name
        h.require(pin["commit"] == spec["carrier_commit"] and pin["encoding"] == "raw"
                  and pin["path"].startswith(spec["publication_root"] + "/")
                  and path.is_file() and not path.is_symlink()
                  and path.stat().st_size == pin["bytes"] and digest(path) == pin["sha256"],
                  "Historical bytes or carrier differ: " + name)
    read = lambda name: json.loads((history / name).read_text())
    publication = read("publication-manifest.json")
    h.require(publication["status"] == "FAILED" and publication["accepted_modules"] == []
              and publication["accepted_endpoints"] == []
              and publication["source_commit"] == spec["source_commit"]
              and publication["workflow_run"] == spec["workflow_run"],
              "Original failed publication differs")
    for name, pin in spec["files"].items():
        if name != "publication-manifest.json":
            rel = pin["path"][len(spec["publication_root"]) + 1:]
            h.require(publication["files"][rel] == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
                      "Historical publication member binding differs")
    original = read("control.json")
    h.require(digest(history / "control.json") == spec["original_control_sha256"]
              and original["dependencies"] == control["dependencies"]
              and all(original[k] == control[k] for k in ["toolchain", "checker_commit", "runtime"]),
              "Original control/runtime/dependency identity differs")
    row, old_row = control["modules"][0], original["modules"][0]
    h.require(all(row[k] == old_row[k] for k in
                  ["module", "source_sha256", "source_bytes", "original_source_commit", "imports", "endpoints"]),
              "Low-fourth source or statement inventory drift")
    h.require(digest(history / "source.lean") == row["source_sha256"] == spec["source_sha256"]
              and (history / "source.lean").stat().st_size == row["source_bytes"]
              and digest(history / "object.olean") == spec["object_sha256"]
              and (history / "object.olean").stat().st_size == spec["object_bytes"],
              "Original low-fourth source/object differs")
    old_audit = (history / "old-audit.lean").read_text()
    h.require(old_audit == expected_audit(old_row)
              and digest(history / "old-audit.lean") == spec["original_audit_sha256"],
              "Original audit source differs")
    renamed = old_audit
    old_name = "EarlierFiveAncestryCuts.shortWidthConflict"
    new_name = "P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict"
    h.require(renamed.count(old_name) == 2, "Exact two low-fourth audit qualifications required")
    renamed = renamed.replace(old_name, new_name)
    h.require(renamed == expected_audit(row)
              and (packet / row["audit_path"]).read_text() == renamed
              and digest(packet / row["audit_path"]) == spec["corrected_audit_sha256"],
              "Corrected audit is not the exact two-occurrence qualification repair")
    h.require(read("module-control.json") == old_row,
              "Original module control differs from the full prepared control")
    dependency = read("dependency-reuse.json")
    h.require(dependency["original_dependencies"] == control["dependencies"]
              and dependency["accepted_prior_targets"] == []
              and dependency["dependency_compilations"] == dependency["dependency_replays"] == 0,
              "Original low-fourth dependency reuse differs")
    runtime = read("runtime-receipt.json")
    h.require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
              and runtime["native_processes_launched"] == 0
              and all(runtime[k] == control["runtime"][k] for k in
                      ["manifest_sha256", "export_receipt_sha256"]),
              "Original accepted runtime hydration differs")
    records = [read("compile.json"), read("replay.json")]
    old_work = Path(records[0]["cwd"])
    lean = old_work / (MODULES[0].replace(".", "/") + ".lean")
    obj = lean.with_suffix(".olean")
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(lean)],
                [checker, "-v", MODULES[0]]]
    for stage, command, record in zip(["compile", "replay"], commands, records):
        h.require(record["stage"] == stage and record["command"] == command
                  and record["status"] == "PASS" and record["exit_code"] == 0
                  and record["cwd"] == record["LEAN_PATH"] == str(old_work)
                  and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == h.LIMITS
                  and record["source_sha256"] == spec["source_sha256"]
                  and record["object_sha256"] == spec["object_sha256"]
                  and record["object_bytes"] == spec["object_bytes"]
                  and record["audit_source_sha256"] == spec["original_audit_sha256"]
                  and record["dependency_reuse_sha256"] == digest(history / "dependency-reuse.json")
                  and record["log_sha256"] == digest(history / (stage + ".log")),
                  "Original completed stage binding differs: " + stage)
    h.require(records[1]["input_object_sha256"] == spec["object_sha256"],
              "Original replay input object differs")
    failed = read("failed-audit.json")
    h.require(failed["stage"] == "audit" and failed["status"] == "FAIL" and failed["exit_code"] == 1
              and failed["source_sha256"] == spec["source_sha256"]
              and failed["input_object_sha256"] == failed["object_sha256"] == spec["object_sha256"]
              and failed["audit_source_sha256"] == spec["original_audit_sha256"]
              and failed["log_sha256"] == digest(history / "failed-audit.log"),
              "Original failed audit was not retained")
    module_result, run_result = read("module-result.json"), read("run-result.json")
    for result in [module_result, run_result]:
        h.require(result["status"] == "FAILED" and result["source_commit"] == spec["source_commit"]
                  and str(result["workflow_run"]) == str(spec["workflow_run"]),
                  "Original failed run identity differs")
    h.require(module_result["module"] == MODULES[0] and module_result["completed_records"] == records
              and module_result["native_processes_total"] == 3
              and run_result["failed_module"] == MODULES[0] and run_result["accepted_modules"] == []
              and run_result["native_processes"] == 3, "Original partial completion differs")
    return records


def stage_origins(module, control, source_commit, workflow_run, audit_hash):
    origins = {stage: {"kind": "current-run", "source_commit": source_commit,
                       "workflow_run": str(workflow_run), "audit_source_sha256": audit_hash}
               for stage in ["compile", "replay", "audit"]}
    if module == MODULES[0]:
        spec = control["terminal_stage_reuse"]
        for stage in ["compile", "replay"]:
            origins[stage] = {"kind": "reused-completed-stage",
                              "source_commit": spec["source_commit"],
                              "workflow_run": str(spec["workflow_run"]),
                              "control_sha256": spec["original_control_sha256"],
                              "audit_source_sha256": spec["original_audit_sha256"],
                              "receipt": spec["files"][stage + ".json"],
                              "log": spec["files"][stage + ".log"]}
    return origins


