#!/usr/bin/env python3
"""Bounded ordinary public maintenance; no private or remote write operation."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import time
import traceback

RUNTIME = {"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"}
MANIFEST = "docs/history/physical_migration.json"
MAX_BLOB = 100663296
MAX_EVIDENCE = 2147483648
LIMITS = {"cpu_seconds":1200,"wall_seconds":1800,"address_space_bytes":8589934592,
          "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864,
          "object_bytes":MAX_BLOB,
          "cleanup_seconds":5,"max_descendants":128,"max_tracked_processes":1024,
          "max_proc_entries":65536}
SCHEMA = "p196.public.repository-maintenance.v1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    runtime_path = Path(__file__).with_name("process_runtime.py")
    raw_runtime = runtime_path.read_bytes()
    actual_runtime = {"bytes":len(raw_runtime),"sha256":hashlib.sha256(raw_runtime).hexdigest(),
                      "git_blob":hashlib.sha1(b"blob " + str(len(raw_runtime)).encode("ascii")
                                               + b"\0" + raw_runtime).hexdigest()}
    if actual_runtime != RUNTIME:
        raise RuntimeError("The exact public process runtime differs")
    spec = importlib.util.spec_from_file_location("public_maintenance_processes", runtime_path)
    R = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(R)
    R.need(R.pin(runtime_path.read_bytes()) == RUNTIME, "EXACT_PROCESS_RUNTIME")
    config_raw = args.config.read_bytes()
    config = R.parsed(config_raw)
    R.need(config.get("schema") == SCHEMA + ".config", "CONFIG_SCHEMA")
    R.need(config.get("repository") == "taco-jpg/p196-algorithm", "PUBLIC_REPOSITORY")
    R.need(config.get("mode") in ("inspect", "final-maintenance"), "CONFIG_MODE")
    R.need(config.get("remote_writes") is False, "NO_REMOTE_WRITES")
    repo = args.repo.resolve(strict=True)
    out = args.out.absolute()
    R.need(not out.exists() and not out.is_relative_to(repo), "NEW_EXTERNAL_EVIDENCE")
    out.mkdir(mode=0o700, parents=True)
    phases = out / "phases"
    phases.mkdir(mode=0o700)
    temporary = out / "temporary"
    temporary.mkdir(mode=0o700)
    R.enable_subreaper()
    cpu = min(os.sched_getaffinity(0))
    started = time.monotonic()
    deadline = started + 18000
    python, git = str(Path(sys.executable).resolve(strict=True)), shutil.which("git")
    R.need(git is not None, "GIT_AVAILABLE")
    env = {"PATH":os.environ.get("PATH","/usr/bin:/bin"),"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
           "TMPDIR":str(temporary),"PYTHONDONTWRITEBYTECODE":"1","PYTHONNOUSERSITE":"1",
           "GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
           "GIT_NO_REPLACE_OBJECTS":"1","GIT_OPTIONAL_LOCKS":"0"}
    state = {"schema":SCHEMA,"status":"INCOMPLETE","mode":config["mode"],
             "configuration":R.pin(config_raw),"target":config["target"],"runtime":RUNTIME,
             "driver":R.pin(Path(__file__).read_bytes()),"commands":[],"failures":[],
             "before_generated":[],"after_generated":[],"changed_paths":[],"checked_tree":None,
             "direct_native_commands":0,"private_operations":0,"remote_writes":0,
             "native_acceptance":None,"main_publication":False,
             "phase_field_qualification":"native_process_started in the retained primitive records a Python/Git process."}
    copied = 0
    generated = []
    ready = False

    def save():
        R.checkpoint(out / "result.json", state)

    def run(name, argv, critical=False, extra=None, final=False):
        R.need(len(state["commands"]) < 128, "COMMAND_COUNT")
        R.need(isinstance(name,str) and re.fullmatch("[a-z0-9-]+",name), "PHASE_NAME")
        label = "%03d-%s" % (len(state["commands"]) + 1, name)
        current_env = dict(env)
        current_env.update(extra or {})
        result = R.run_process(label, argv, repo, current_env, phases, LIMITS, cpu,
                               deadline + (600 if final else 0))
        result["scope"] = "ordinary-public-repository-maintenance"
        state["commands"].append(result)
        if result["status"] != "PASS":
            state["failures"].append({"phase":label,"exit_code":result["exit_code"],
                                      "failure":result["failure"],"cleanup":result["cleanup"],
                                      "stream_complete":result["stream_complete"]})
        save()
        print(json.dumps({"phase":label,"status":result["status"],"exit_code":result["exit_code"],
                          "seconds":round(result["elapsed_seconds"],3),
                          "stream_complete":result["stream_complete"],
                          "cleanup_complete":result["cleanup"]["complete"]}, sort_keys=True), flush=True)
        R.need(result["cleanup"]["complete"], "OWNED_PROCESS_CLEANUP")
        R.need(not critical or result["status"] == "PASS", "REQUIRED_PHASE_" + label)
        return result

    def git_read(name, argv, extra=None, final=False):
        result = run(name, [git] + argv, True, extra, final)
        return R.read_path(result["streams"]["stdout"]["path"], LIMITS["stream_bytes_combined"], True)

    def snapshot(label, names):
        nonlocal copied
        rows = []
        for name in names:
            R.safe_relative(name)
            path = repo / name
            if not path.exists():
                rows.append({"path":name,"present":False})
                continue
            pin = R.file_pin(str(path), MAX_BLOB)
            copied += pin["bytes"]
            R.need(copied <= MAX_EVIDENCE, "BODY_EVIDENCE_CAP")
            destination = out / label / name
            destination.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            shutil.copyfile(path, destination, follow_symlinks=False)
            R.need(R.file_pin(str(destination), MAX_BLOB) == pin, "WHOLE_BODY_COPY")
            rows.append({"path":name,"present":True,"identity":pin,
                         "evidence_path":destination.relative_to(out).as_posix()})
        return rows

    save()
    try:
        R.need(git_read("selected-head", ["rev-parse","HEAD"]).decode().strip()
               == config["target"]["commit"], "EXACT_PUBLIC_COMMIT")
        R.need(git_read("selected-tree", ["rev-parse","HEAD^{tree}"]).decode().strip()
               == config["target"]["tree"], "EXACT_PUBLIC_TREE")
        R.need(git_read("initial-clean", ["status","--porcelain=v1","-z","--untracked-files=all"])
               == b"", "CLEAN_CHECKOUT")
        for path, expected in config["source_pins"].items():
            R.safe_relative(path)
            R.need(R.file_pin(str(repo / path), MAX_BLOB) == expected, "SOURCE_" + path)
        for path, expected in config.get("control_pins", {}).items():
            R.safe_relative(path)
            R.need(R.file_pin(str(args.config.resolve().parent / path), MAX_BLOB)
                   == expected, "CONTROL_" + path)
        sys.path.insert(0, str(repo / "tools"))
        import research_catalog
        import reference_audit_support
        from physical_migration import load_migration
        migration = load_migration(repo, required=True)
        catalog = list(research_catalog.OUTPUTS)
        references = sorted(migration.resolve(p) for p in reference_audit_support.OUTPUTS)
        checkpoints = ["docs/audit/checkpoint_audit.json","docs/audit/frozen_source_map.tsv"]
        generated = catalog + references + checkpoints
        R.need(len(generated) == len(set(generated)), "DISJOINT_GENERATED_DOMAINS")
        generated.sort()
        state["generated_sources"] = {
            "catalog_authority":"research_catalog.OUTPUTS","catalog":catalog,
            "reference_authority":"reference_audit_support.OUTPUTS","references":references,
            "checkpoint_authority":"unchanged audit_checkpoints.py write branch","checkpoints":checkpoints}
        snapshot_names = generated + [MANIFEST] if config["mode"] == "final-maintenance" else []
        if config["mode"] == "final-maintenance" and "catalog_source_encoding" in config:
            from catalog_source_payload import LEGACY_PATH, SOURCE_PATH, selected_transition
            selected_transition(config["catalog_source_encoding"])
            R.need(SOURCE_PATH in generated and LEGACY_PATH not in generated
                   and config.get("declared_obsolete_generated_paths") == [LEGACY_PATH],
                   "EXACT_SOURCE_CATALOG_PATH_TRANSITION")
            snapshot_names.append(LEGACY_PATH)
        state["before_generated"] = snapshot("before", snapshot_names)
        state["before_inventory"] = R.pin(git_read(
            "before-tree-inventory", ["ls-tree","-r","-z","--full-tree","HEAD"]))
        ready = True
        for command in config["commands"]:
            argv = list(command["argv"])
            R.need(bool(argv) and all(isinstance(part,str) for part in argv), "COMMAND_ARGUMENTS")
            R.need(argv[0] in ("python3","git"), "ORDINARY_EXECUTABLE")
            argv[0] = python if argv[0] == "python3" else git
            for key, value in (("<external-evidence>",str(out)),
                               ("<public-controls>",str(args.config.resolve().parent))):
                argv = [part.replace(key,value) for part in argv]
            R.need(not any("<external-" in part or "<public-" in part for part in argv),
                   "RESOLVED_ARGUMENTS")
            run(command["stage"], argv, bool(command.get("critical",False)))
    except BaseException as error:
        state["failures"].append({"phase":"controller","error_type":type(error).__name__,"error":str(error)})
        R.write_new(out / "controller-exception.txt", traceback.format_exc().encode("utf-8"))
        save()
    finally:
        if ready:
            try:
                state["after_generated"] = snapshot("after", snapshot_names)
                index_env = {"GIT_INDEX_FILE":str(out / "after.index")}
                git_read("after-private-index", ["read-tree",config["target"]["commit"]], index_env, True)
                git_read("after-stage-working-copy", ["add","-A","--","."], index_env, True)
                tree = git_read("after-write-tree", ["write-tree"], index_env, True).decode().strip()
                R.need(re.fullmatch("[0-9a-f]{40}",tree), "AFTER_TREE")
                state["checked_tree"] = tree
                diff = git_read("after-exact-diff",
                    ["diff-tree","--no-commit-id","--no-abbrev","--no-renames","--raw","-r","-z",
                     config["target"]["commit"],tree], index_env, True)
                parts = diff.split(b"\0")
                R.need(parts.pop() == b"" and len(parts) % 2 == 0, "COMPLETE_GIT_DIFF")
                for header, name in zip(parts[0::2],parts[1::2]):
                    match = re.fullmatch(
                        rb":([0-7]{6}) ([0-7]{6}) ([0-9a-f]{40}) ([0-9a-f]{40}) ([AMD])", header)
                    R.need(match is not None, "EXACT_CHANGE_RECORD")
                    state["changed_paths"].append({
                        "path":name.decode("utf-8",errors="strict"),"old_mode":match[1].decode(),
                        "new_mode":match[2].decode(),"old_blob":match[3].decode(),
                        "new_blob":match[4].decode(),"kind":match[5].decode()})
                allowed = set(generated) if config["mode"] == "final-maintenance" else set()
                if config["mode"] == "final-maintenance" and config.get("reviewed_manifest_transformation"):
                    allowed.add(MANIFEST)
                obsolete = set(config.get("declared_obsolete_generated_paths",[]))
                for change in state["changed_paths"]:
                    if change["path"] not in allowed and not (
                            config["mode"] == "final-maintenance" and change["kind"] == "D"
                            and change["path"] in obsolete):
                        state["failures"].append({"phase":"preservation","error":"Unexpected change","change":change})
                state["after_inventory"] = R.pin(git_read(
                    "after-tree-inventory", ["ls-tree","-r","-z","--full-tree",tree], index_env, True))
            except BaseException as error:
                state["failures"].append({"phase":"after-accounting","error_type":type(error).__name__,
                                          "error":str(error)})
                R.write_new(out / "after-accounting-exception.txt", traceback.format_exc().encode("utf-8"))
        state["status"] = "PASS_SELECTED_PUBLIC_COMMANDS" if not state["failures"] else "FAILED"
        state["elapsed_seconds"] = time.monotonic() - started
        state["complete_copied_body_bytes"] = copied
        save()
        print("P196_PUBLIC_MAINTENANCE_RESULT " + json.dumps({
            "status":state["status"],"mode":state["mode"],"target":state["target"],
            "checked_tree":state["checked_tree"],"commands":len(state["commands"]),
            "failures":state["failures"],"changed_paths":state["changed_paths"],
            "result":R.file_pin(str(out / "result.json"),MAX_BLOB),
            "native_acceptance":None,"remote_writes":0,"main_publication":False},
            sort_keys=True), flush=True)
    return 0 if state["status"] == "PASS_SELECTED_PUBLIC_COMMANDS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
