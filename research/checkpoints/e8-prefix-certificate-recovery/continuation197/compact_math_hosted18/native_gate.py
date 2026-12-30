#!/usr/bin/env python3
"""Root197: restore accepted common objects and verify the frozen new mathematics batch."""
from pathlib import Path
import argparse, base64, hashlib, json, os, re, resource, signal, subprocess, time

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(path):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "Not a regular file: " + str(path))
    n = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(n).encode() + b"\0")
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1048576), b""):
            h.update(b); g.update(b)
    need(path.stat().st_size == n, "File changed during read")
    return {"bytes": n, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def checked(path, expected):
    got = pin(path)
    need(all(got[k] == expected[k] for k in ("bytes", "sha256", "git_blob")), "Pin mismatch: " + str(path))
    return got

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

def read(path):
    return json.loads(path.read_bytes())

def child_env(runtime):
    return {"PATH": str(Path(runtime["lean"]["path"]).parent) + ":/usr/bin:/bin",
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1",
            "LEAN_ABORT_ON_PANIC": "1",
            "LEAN_PATH": str(ROOT / "objects") + ":" +
                         str(Path(runtime["lean"]["path"]).parent.parent / "lib/lean")}

LIMITS = {"cpus": 1, "as_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1260}
def before_exec():
    os.setsid()
    os.sched_setaffinity(0, {sorted(os.sched_getaffinity(0))[0]})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

def stage(folder, name, argv, env, deadline):
    need(deadline - time.monotonic() >= 1260, "BUDGET_STOP_BEFORE_NEW_STAGE")
    log, receipt = folder / (name + ".log"), folder / (name + ".json")
    need(not log.exists() and not receipt.exists(), "Existing intent: no automatic re-entry")
    record = {"stage": name, "argv": argv, "cwd": str(ROOT / "sources"), "limits": LIMITS,
              "environment": env, "credential_variables_forwarded": [],
              "status": "LAUNCH_INTENT_UNKNOWN_UNTIL_PID", "started": time.monotonic()}
    save(receipt, record)
    proc = None
    usage0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        with log.open("xb") as stream:
            proc = subprocess.Popen(argv, cwd=ROOT / "sources", env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, preexec_fn=before_exec)
            record.update(status="RUNNING", pid=proc.pid)
            save(receipt, record)
            timed = False
            while True:
                elapsed = time.monotonic() - record["started"]
                if elapsed >= 1260:
                    timed = True
                    os.killpg(proc.pid, signal.SIGKILL)
                    code = proc.wait()
                    break
                try:
                    code = proc.wait(timeout=min(10, 1260 - elapsed))
                    break
                except subprocess.TimeoutExpired:
                    save(folder / (name + ".heartbeat.json"), {"pid": proc.pid, "seconds": elapsed})
        usage1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        record.update(status="PASS" if code == 0 and not timed else "FAILED",
                      exit_code=code, wall_timeout=timed, seconds=time.monotonic() - record["started"],
                      cpu_user_seconds=usage1.ru_utime - usage0.ru_utime,
                      cpu_system_seconds=usage1.ru_stime - usage0.ru_stime,
                      maxrss_kib=usage1.ru_maxrss, log=pin(log))
    except BaseException as error:
        if proc is not None:
            try: os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()
        record.update(status="UNKNOWN_INTERRUPTED_NO_AUTOMATIC_REENTRY", error_type=type(error).__name__)
        if log.exists(): record["log"] = pin(log)
        save(receipt, record)
        raise
    save(receipt, record)
    print(json.dumps({"module": folder.name, "stage": name, "status": record["status"],
                      "exit_code": code, "seconds": record["seconds"]}), flush=True)
    return record

def qualify():
    base = Path(os.environ["RUNNER_TEMP"]) / "p196-2fda-native162"
    original = read(base / "evidence/runtime.json")
    need(original["status"] == "PASSED", "Original runtime bootstrap did not pass")
    need(original["tool_builds"] == original["provider_compilations"] == original["provider_replays"] == 0,
         "Runtime restoration did unexpected builds")
    need(original["toolchain"] == "leanprover/lean4:v4.19.0" and
         original["checker_revision"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f", "Wrong runtime version")
    lean = base / "tools/runtime/toolchain/bin/lean"
    checker = base / "tools/runtime/checker/.lake/build/bin/lean4checker"
    need(Path(original["compiler"]["path"]) == lean and Path(original["checker"]["path"]) == checker,
         "Wrong bootstrap restore layout")
    lp, cp = pin(lean), pin(checker)
    need(lp["bytes"] == 8880 and lp["sha256"] == CONTROL["runtime"]["lean_sha256"], "Wrong Lean binary")
    need(cp["bytes"] == 154840392 and cp["sha256"] == CONTROL["runtime"]["checker_sha256"], "Wrong checker")
    out = {"status": "QUALIFIED_EXISTING_RUNTIME", "lean": {"path": str(lean), "pin": lp},
           "checker": {"path": str(checker), "pin": cp}, "bootstrap": CONTROL["files"]["runtime_bootstrap.py"],
           "artifact": CONTROL["runtime"]["artifact"], "original_receipts": []}
    for name, source in [
        ("runtime.json", base / "evidence/runtime.json"),
        ("export_receipt.json", base / "evidence/runtime-originals/export_receipt.json"),
        ("runtime_manifest.json", base / "evidence/runtime-originals/runtime_manifest.json")]:
        target = ROOT / "evidence/preentry/runtime" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream: stream.write(source.read_bytes())
        out["original_receipts"].append({"file": name, "pin": pin(target)})
    # Optional inventory only: this does not invoke or install a solver.
    try:
        cadical = base / "tools/runtime/toolchain/bin/cadical"
        manifest = read(base / "evidence/runtime-originals/runtime_manifest.json")
        out["optional_cadical_inventory"] = {
            "status": "REGULAR_FILE" if cadical.is_file() and not cadical.is_symlink() else
                      ("ABSENT" if not cadical.exists() and not cadical.is_symlink() else "OTHER_KIND"),
            "path": str(cadical), "invocations": 0,
            "pin": pin(cadical) if cadical.is_file() and not cadical.is_symlink() else None,
            "original_manifest_rows": [r for r in manifest["files"]
                if r["path"] == "runtime/toolchain/bin/cadical"]}
    except (OSError, KeyError, TypeError, ValueError, RuntimeError) as error:
        out["optional_cadical_inventory"] = {"status": "INVENTORY_UNAVAILABLE",
                                              "error_type": type(error).__name__, "invocations": 0}
    save(ROOT / "evidence/preentry/RUNTIME.json", out)
    print(json.dumps({"status": out["status"], "lean": lp, "checker": cp}), flush=True)

def integrity(runtime, sources, objects):
    for row in sources: checked(ROOT / "sources" / row["relative"], row["pin"])
    for relative, expected in objects.items(): checked(ROOT / "objects" / relative, expected)
    for key in ("lean", "checker"): checked(runtime[key]["path"], runtime[key]["pin"])
    for name, expected in CONTROL["files"].items(): checked(ROOT / "controls" / name, expected)

def reconcile_stages(current):
    folder = ROOT / "evidence/modules" / ("%03d-" % current["row"] + current["module"])
    names = ("strict-build", "official-same-object-replay", "imported-full-type-axiom-audit")
    current["stages"] = [read(folder / (name + ".json")) for name in names
                         if (folder / (name + ".json")).exists()]
    current["stage_receipts_reconciled"] = True
    current["stage_intent_exists"] = bool(current["stages"])

def run_native():
    intent = ROOT / "evidence/ENTRY_INTENT.json"
    need(not intent.exists(), "Native intent already exists; no automatic retry")
    prepared = read(ROOT / "evidence/preentry/PREPARED.json")
    runtime = read(ROOT / "evidence/preentry/RUNTIME.json")
    need(prepared["status"] == "PREPARED_NO_NATIVE_ENTRY" and runtime["status"] == "QUALIFIED_EXISTING_RUNTIME",
         "Missing preparation/runtime qualification")
    artifact_id = os.environ.get("P196_PREENTRY_ARTIFACT_ID", "")
    artifact_digest = os.environ.get("P196_PREENTRY_ARTIFACT_DIGEST", "")
    need(artifact_id.isdigit() and re.fullmatch(r"(?:sha256:)?[0-9a-f]{64}", artifact_digest),
         "Exact inputs and original commit bodies must be uploaded before native entry")
    batch = read(ROOT / "controls/BATCH.json")
    providers = read(ROOT / "controls/PROVIDERS.json")
    supplement = read(ROOT / "controls/SUPPLEMENT.json")
    positive = read(ROOT / "controls/POSITIVE_PROVIDER.json")
    boundary = read(ROOT / "controls/BOUNDARY_PROVIDER.json")
    windows = read(ROOT / "controls/WINDOWS_PROVIDER.json")
    gd = read(ROOT / "controls/GEOMETRY_DELETING_PROVIDER.json")
    cut = read(ROOT / "controls/CUT_ROTATION_PROVIDER.json")
    footprint = read(ROOT / "controls/FOOTPRINT_PROVIDER.json")
    periodic = read(ROOT / "controls/PERIODIC_PROVIDER.json")
    center = read(ROOT / "controls/CENTER_PROVIDER.json")
    need(batch["schema"] == "p196.root197.compact-math-batch.v1" and
         providers["status"] == "ACCEPTED_COMMON77_FROM_ORIGINAL_AND_CONTINUATION" and
         supplement["status"] == "ACCEPTED_THREE_FROM_EXACT_MATH02" and
         positive["status"] == "ACCEPTED_POSITIVE_ROWS_FROM_EXACT_MATH08" and
         boundary["status"] == "ACCEPTED_BOUNDARY_FROM_EXACT_MATH09" and
         windows["status"] == "ACCEPTED_WINDOWS_FROM_EXACT_MATH10" and
         gd["status"] == "ACCEPTED_GEOMETRY_DELETING_FROM_EXACT_MATH11" and
         cut["status"] == "ACCEPTED_CUT_ROTATION_FROM_EXACT_MATH06" and
         footprint["status"] == "ACCEPTED_FOOTPRINT_FROM_EXACT_MATH14" and
         periodic["status"] == "ACCEPTED_PERIODIC_FOOTPRINT_FROM_EXACT_MATH15" and
         center["status"] == "ACCEPTED_FIXED_ROOT_CENTER_FROM_EXACT_MATH16",
         "The new source selection or actual accepted-provider authority is missing")
    checked(ROOT / "evidence/preentry/PROVIDER_RESTORE.json", prepared["provider_restore"])
    restored = read(ROOT / "evidence/preentry/PROVIDER_RESTORE.json")
    need(restored["status"] == "EXACT_ACCEPTED_COMMON77_RESTORED_NO_NATIVE_CALLS" and
         restored["provider_manifest"] == CONTROL["files"]["PROVIDERS.json"],
         "Missing exact common-provider qualification")
    objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
               for r in restored["objects"]}
    need(len(objects) == 77 and objects == {r["relative"]: r["pin"] for r in providers["objects"]},
         "Changed common object set")
    checked(ROOT / "evidence/preentry/SUPPLEMENT_RESTORE.json", prepared["supplement_restore"])
    extra = read(ROOT / "evidence/preentry/SUPPLEMENT_RESTORE.json")
    need(extra["status"] == "EXACT_ACCEPTED_THREE_RESTORED_NO_NATIVE_CALLS" and
         extra["supplement_manifest"] == CONTROL["files"]["SUPPLEMENT.json"] and
         extra["common_provider_authority"] == CONTROL["files"]["PROVIDERS.json"],
         "Missing exact three-provider qualification")
    additional = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                  for r in extra["objects"]}
    need(len(additional) == 3 and not set(objects).intersection(additional) and
         additional == {r["object"]["relative"]: r["object"]["pin"] for r in supplement["modules"]},
         "Changed or overlapping accepted supplement")
    objects.update(additional)
    need(len(objects) == 80, "The80-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/POSITIVE_RESTORE.json", prepared["positive_restore"])
    pos = read(ROOT / "evidence/preentry/POSITIVE_RESTORE.json")
    need(pos["status"] == "EXACT_ACCEPTED_POSITIVE_ROWS_RESTORED_NO_NATIVE_CALLS" and
         pos["positive_manifest"] == CONTROL["files"]["POSITIVE_PROVIDER.json"] and
         pos["common_provider_authority"] == CONTROL["files"]["PROVIDERS.json"] and
         pos["supplement_authority"] == CONTROL["files"]["SUPPLEMENT.json"],
         "Missing exact PositiveRows qualification")
    positive_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                        for r in pos["objects"]}
    need(len(positive_objects) == 1 and not set(objects).intersection(positive_objects) and
         positive_objects == {r["object"]["relative"]: r["object"]["pin"] for r in positive["modules"]},
         "Changed or overlapping accepted PositiveRows object")
    objects.update(positive_objects)
    need(len(objects) == 81, "The81-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/BOUNDARY_RESTORE.json", prepared["boundary_restore"])
    bound = read(ROOT / "evidence/preentry/BOUNDARY_RESTORE.json")
    need(bound["status"] == "EXACT_ACCEPTED_BOUNDARY_RESTORED_NO_NATIVE_CALLS" and
         bound["boundary_manifest"] == CONTROL["files"]["BOUNDARY_PROVIDER.json"] and
         bound["common_provider_authority"] == CONTROL["files"]["PROVIDERS.json"] and
         bound["supplement_authority"] == CONTROL["files"]["SUPPLEMENT.json"] and
         bound["positive_provider_authority"] == CONTROL["files"]["POSITIVE_PROVIDER.json"],
         "Missing exact Boundary qualification")
    boundary_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                        for r in bound["objects"]}
    need(len(boundary_objects) == 1 and not set(objects).intersection(boundary_objects) and
         boundary_objects == {r["object"]["relative"]: r["object"]["pin"] for r in boundary["modules"]},
         "Changed or overlapping accepted Boundary object")
    objects.update(boundary_objects)
    need(len(objects) == 82, "The82-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/WINDOWS_RESTORE.json", prepared["windows_restore"])
    win = read(ROOT / "evidence/preentry/WINDOWS_RESTORE.json")
    need(win["status"] == "EXACT_ACCEPTED_WINDOWS_RESTORED_NO_NATIVE_CALLS" and
         win["windows_manifest"] == CONTROL["files"]["WINDOWS_PROVIDER.json"] and
         win["common_provider_authority"] == CONTROL["files"]["PROVIDERS.json"] and
         win["supplement_authority"] == CONTROL["files"]["SUPPLEMENT.json"] and
         win["positive_provider_authority"] == CONTROL["files"]["POSITIVE_PROVIDER.json"] and
         win["boundary_provider_authority"] == CONTROL["files"]["BOUNDARY_PROVIDER.json"],
         "Missing exact Windows qualification")
    windows_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                       for r in win["objects"]}
    need(len(windows_objects) == 1 and not set(objects).intersection(windows_objects) and
         windows_objects == {r["object"]["relative"]: r["object"]["pin"] for r in windows["modules"]},
         "Changed or overlapping accepted Windows object")
    objects.update(windows_objects)
    need(len(objects) == 83, "The83-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/GEOMETRY_DELETING_RESTORE.json", prepared["geometry_deleting_restore"])
    geo = read(ROOT / "evidence/preentry/GEOMETRY_DELETING_RESTORE.json")
    need(geo["status"] == "EXACT_ACCEPTED_GEOMETRY_DELETING_RESTORED_NO_NATIVE_CALLS" and
         geo["geometry_deleting_manifest"] == CONTROL["files"]["GEOMETRY_DELETING_PROVIDER.json"] and
         geo["common_provider_authority"] == CONTROL["files"]["PROVIDERS.json"] and
         geo["supplement_authority"] == CONTROL["files"]["SUPPLEMENT.json"] and
         geo["positive_provider_authority"] == CONTROL["files"]["POSITIVE_PROVIDER.json"] and
         geo["boundary_provider_authority"] == CONTROL["files"]["BOUNDARY_PROVIDER.json"] and
         geo["windows_provider_authority"] == CONTROL["files"]["WINDOWS_PROVIDER.json"],
         "Missing exact geometry/deleting qualification")
    gd_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                  for r in geo["objects"]}
    need(len(gd_objects) == 2 and not set(objects).intersection(gd_objects) and
         gd_objects == {r["object"]["relative"]: r["object"]["pin"] for r in gd["modules"]},
         "Changed or overlapping geometry/deleting objects")
    objects.update(gd_objects)
    need(len(objects) == 85, "The85-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/CUT_ROTATION_RESTORE.json", prepared["cut_rotation_restore"])
    rotation = read(ROOT / "evidence/preentry/CUT_ROTATION_RESTORE.json")
    need(rotation["status"] == "EXACT_ACCEPTED_CUT_ROTATION_RESTORED_NO_NATIVE_CALLS" and
         rotation["cut_rotation_manifest"] == CONTROL["files"]["CUT_ROTATION_PROVIDER.json"] and
         rotation["common_provider_authority"] == CONTROL["files"]["PROVIDERS.json"] and
         rotation["supplement_authority"] == CONTROL["files"]["SUPPLEMENT.json"] and
         rotation["original_result"] == CONTROL["files"]["CUT_ROTATION_RESULT.json"] and
         rotation["root_accepted_registry"] == cut["root_accepted_registry"] and
         rotation["archive_digest_verified"] is True and
         rotation["provider_compilations"] == 0 and rotation["provider_replays"] == 0 and
         rotation["provider_audit_invocations"] == 0, "Missing exact CutRotation qualification")
    cut_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                   for r in rotation["objects"]}
    need(len(cut_objects) == 1 and not set(objects).intersection(cut_objects) and
         cut_objects == {r["object"]["relative"]: r["object"]["pin"] for r in cut["modules"]},
         "Changed or overlapping CutRotation object")
    objects.update(cut_objects)
    need(len(objects) == 86, "The86-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/FOOTPRINT_RESTORE.json", prepared["footprint_restore"])
    foot = read(ROOT / "evidence/preentry/FOOTPRINT_RESTORE.json")
    need(foot["status"] == "EXACT_ACCEPTED_FOOTPRINT_RESTORED_NO_NATIVE_CALLS" and
         foot["footprint_manifest"] == CONTROL["files"]["FOOTPRINT_PROVIDER.json"] and
         foot["provider_authorities"] == footprint["provider_authorities"] and
         all(CONTROL["files"][name] == expected for name, expected in foot["provider_authorities"].items()) and
         foot["original_result"] == CONTROL["files"]["FOOTPRINT_RESULT.json"] and
         foot["root_accepted_registry"] == footprint["root_accepted_registry"] and
         foot["archive_digest_verified"] is True and
         foot["provider_compilations"] == 0 and foot["provider_replays"] == 0 and
         foot["provider_audit_invocations"] == 0, "Missing exact Footprint qualification")
    footprint_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                         for r in foot["objects"]}
    need(len(footprint_objects) == 1 and not set(objects).intersection(footprint_objects) and
         footprint_objects == {r["object"]["relative"]: r["object"]["pin"] for r in footprint["modules"]},
         "Changed or overlapping Footprint object")
    objects.update(footprint_objects)
    need(len(objects) == 87, "The87-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/PERIODIC_RESTORE.json", prepared["periodic_restore"])
    period = read(ROOT / "evidence/preentry/PERIODIC_RESTORE.json")
    need(period["status"] == "EXACT_ACCEPTED_PERIODIC_RESTORED_NO_NATIVE_CALLS" and
         period["periodic_manifest"] == CONTROL["files"]["PERIODIC_PROVIDER.json"] and
         period["provider_authorities"] == periodic["provider_authorities"] and
         all(CONTROL["files"][name] == expected for name, expected in period["provider_authorities"].items()) and
         period["original_result"] == CONTROL["files"]["PERIODIC_RESULT.json"] and
         period["root_accepted_registry"] == periodic["root_accepted_registry"] and
         period["archive_digest_verified"] is True and
         period["provider_compilations"] == 0 and period["provider_replays"] == 0 and
         period["provider_audit_invocations"] == 0, "Missing exact Periodic qualification")
    periodic_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                        for r in period["objects"]}
    need(len(periodic_objects) == 1 and not set(objects).intersection(periodic_objects) and
         periodic_objects == {r["object"]["relative"]: r["object"]["pin"] for r in periodic["modules"]},
         "Changed or overlapping Periodic object")
    objects.update(periodic_objects)
    need(len(objects) == 88, "The88-provider import context is incomplete")
    checked(ROOT / "evidence/preentry/CENTER_RESTORE.json", prepared["center_restore"])
    cent = read(ROOT / "evidence/preentry/CENTER_RESTORE.json")
    need(cent["status"] == "EXACT_ACCEPTED_CENTER_RESTORED_NO_NATIVE_CALLS" and
         cent["center_manifest"] == CONTROL["files"]["CENTER_PROVIDER.json"] and
         cent["provider_authorities"] == center["provider_authorities"] and
         all(CONTROL["files"][name] == expected for name, expected in cent["provider_authorities"].items()) and
         cent["original_result"] == CONTROL["files"]["CENTER_RESULT.json"] and
         cent["root_accepted_registry"] == center["root_accepted_registry"] and
         cent["archive_digest_verified"] is True and
         cent["provider_compilations"] == 0 and cent["provider_replays"] == 0 and
         cent["provider_audit_invocations"] == 0, "Missing exact Center qualification")
    center_objects = {r["relative"]: checked(ROOT / "objects" / r["relative"], r["pin"])
                      for r in cent["objects"]}
    need(len(center_objects) == 1 and not set(objects).intersection(center_objects) and
         center_objects == {r["object"]["relative"]: r["object"]["pin"] for r in center["modules"]},
         "Changed or overlapping Center object")
    objects.update(center_objects)
    need(len(objects) == 89, "The89-provider import context is incomplete")
    need(sorted(str(p.relative_to(ROOT / "objects")) for p in (ROOT / "objects").rglob("*.olean")) ==
         sorted(objects), "Unexpected pre-existing project objects")
    sources, env = prepared["sources"], child_env(runtime)
    integrity(runtime, sources, objects)
    need(type(CONTROL["whole_preparation_and_gate_seconds"]) is int and
         CONTROL["whole_preparation_and_gate_seconds"] >= 1260, "Unbound native budget")
    deadline = prepared["started_monotonic"] + CONTROL["whole_preparation_and_gate_seconds"]
    result = {"schema": "p196.root197.compact-math.original-native.v1", "status": "ENTERED",
              "task_id": CONTROL["task_id"], "source_inputs": CONTROL["files"]["BATCH.json"],
              "control": pin(ROOT / "controls/CONTROL.json"), "runtime": runtime,
              "history": prepared["history"],
              "preentry_artifact": {"id": int(artifact_id), "digest": artifact_digest},
              "mode": "COPY_ONLY_COMMON89_PLUS_TWO_PENDING_MODULES",
              "provider_authority": CONTROL["files"]["PROVIDERS.json"],
              "provider_artifact": providers["artifact"],
              "provider_supplement_authority": CONTROL["files"]["SUPPLEMENT.json"],
              "provider_supplement_artifact": supplement["artifact"],
              "provider_positive_authority": CONTROL["files"]["POSITIVE_PROVIDER.json"],
              "provider_positive_artifact": positive["artifact"],
              "provider_boundary_authority": CONTROL["files"]["BOUNDARY_PROVIDER.json"],
              "provider_boundary_artifact": boundary["artifact"],
              "provider_windows_authority": CONTROL["files"]["WINDOWS_PROVIDER.json"],
              "provider_windows_artifact": windows["artifact"],
              "provider_geometry_deleting_authority": CONTROL["files"]["GEOMETRY_DELETING_PROVIDER.json"],
              "provider_geometry_deleting_artifact": gd["artifact"],
              "provider_cut_rotation_authority": CONTROL["files"]["CUT_ROTATION_PROVIDER.json"],
              "provider_cut_rotation_artifact": cut["artifact"],
              "provider_footprint_authority": CONTROL["files"]["FOOTPRINT_PROVIDER.json"],
              "provider_footprint_artifact": footprint["artifact"],
              "provider_periodic_authority": CONTROL["files"]["PERIODIC_PROVIDER.json"],
              "provider_periodic_artifact": periodic["artifact"],
              "provider_center_authority": CONTROL["files"]["CENTER_PROVIDER.json"],
              "provider_center_artifact": center["artifact"],
              "provider_restores": 89, "provider_compile_calls": 0, "provider_replay_calls": 0,
              "budget": CONTROL["budget"],
              "modules": [], "limits": LIMITS, "automatic_resume": False}
    save(intent, {"status": "ENTRY_INTENT_NO_AUTOMATIC_REENTRY", "history": result["history"],
                  "preentry_artifact": result["preentry_artifact"]})
    destination = ROOT / "evidence/RESULT.json"
    save(destination, result)
    try:
        for index in batch["compile_order"]:
            row = batch["source_rows"][index - 1]
            current = {"row": index, "module": row["module"], "source": row["source"]["pin"],
                       "role": "new_mathematics_module",
                       "status": "SELECTED_NOT_YET_ENTERED", "stages": []}
            result["modules"].append(current); save(destination, result)
            folder = ROOT / "evidence/modules" / ("%03d-" % index + row["module"])
            folder.mkdir(parents=True, exist_ok=False)
            relative = row["module"].replace(".", "/") + ".olean"
            obj = ROOT / "objects" / relative
            obj.parent.mkdir(parents=True, exist_ok=True)
            need(not obj.exists(), "Selected object already exists")
            integrity(runtime, sources, objects)
            argv = [runtime["lean"]["path"], "-j1", "-s131072", "-Dprofiler=true",
                    "-Dprofiler.threshold=100", "-DElab.async=false", "-o", str(obj),
                    row["module"].replace(".", "/") + ".lean"]
            current["stages"].append(stage(folder, "strict-build", argv, env, deadline))
            save(destination, result)
            need(current["stages"][-1]["status"] == "PASS", "Strict compilation failed")
            need("declaration uses 'sorry'" not in (folder / "strict-build.log").read_text(errors="replace"),
                 "Compiler reported sorry")
            current["object"] = pin(obj)
            need(current["object"]["bytes"] > 0, "Empty compiler object")
            obj.chmod(0o444); objects[relative] = current["object"]
            current["status"] = "COMPILED_REPLAY_PENDING"; save(destination, result)
            integrity(runtime, sources, objects)
            current["stages"].append(stage(folder, "official-same-object-replay",
                [runtime["checker"]["path"], "-v", row["module"]], env, deadline))
            integrity(runtime, sources, objects); save(destination, result)
            need(current["stages"][-1]["status"] == "PASS", "Official replay failed")
            current["status"] = "BUILD_AND_OFFICIAL_REPLAY_PASS"
            audit = ROOT / row["audit"]["relative"]
            checked(audit, row["audit"]["pin"])
            current["stages"].append(stage(folder, "imported-full-type-axiom-audit",
                [runtime["lean"]["path"], "-j1", "-s131072", str(audit)], env, deadline))
            integrity(runtime, sources, objects)
            checked(audit, row["audit"]["pin"])
            text = (folder / "imported-full-type-axiom-audit.log").read_text(errors="replace")
            found = {}
            for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
                need(m.group(1) not in found, "Duplicate axiom report")
                found[m.group(1)] = {v.strip() for v in m.group(2).split(",") if v.strip()}
            for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
                need(m.group(1) not in found, "Duplicate axiom report")
                found[m.group(1)] = set()
            current["endpoint_axioms"] = {k: sorted(v) for k, v in found.items()}
            need(current["stages"][-1]["status"] == "PASS" and
                 all(e in found and found[e] <= {"propext", "Classical.choice", "Quot.sound"}
                     for e in row["endpoints"]), "Full-type/axiom audit failed")
            current["audit"] = row["audit"]["pin"]
            current["status"] = "STRICT_REPLAY_FULL_TYPES_AXIOMS_PASS"
            save(destination, result)
        integrity(runtime, sources, objects)
        result["status"] = "PASS_FROZEN_COMPACT_MATHEMATICS_BATCH"
    except BaseException as error:
        result.update(status="STOPPED_NO_FURTHER_ENTRY", error_type=type(error).__name__, error=str(error))
        if result["modules"]:
            current = result["modules"][-1]
            reconcile_stages(current)
            receipts = current["stages"]
            unknown = [r for r in receipts if r["status"] not in ("PASS", "FAILED")]
            failed = [r for r in receipts if r["status"] == "FAILED"]
            if unknown:
                current["status"] = "ENTRY_UNKNOWN_NO_AUTOMATIC_REENTRY"
            elif failed:
                current["status"] = {
                    "strict-build": "STRICT_BUILD_FAILED_NO_ACCEPTANCE",
                    "official-same-object-replay": "REPLAY_FAILED_NO_ACCEPTANCE",
                    "imported-full-type-axiom-audit": "IMPORTED_AUDIT_FAILED_NO_ACCEPTANCE"
                }[failed[0]["stage"]]
            elif not receipts:
                current["status"] = "STOPPED_BEFORE_ANY_STAGE_INTENT"
            elif receipts[-1]["stage"] == "imported-full-type-axiom-audit":
                current["status"] = "AUDIT_OR_INTEGRITY_FAILED_NO_ACCEPTANCE"
            else:
                current["status"] = "STOPPED_AFTER_RECORDED_PASS_NO_MODULE_ACCEPTANCE"
            current["stop_reason"] = str(error)
        raise
    finally:
        for current in result["modules"]:
            reconcile_stages(current)
        result["actual_stage_intents"] = {name: len(list((ROOT / "evidence/modules").rglob(name + ".json")))
            for name in ("strict-build", "official-same-object-replay", "imported-full-type-axiom-audit")}
        result["objects_observed"] = [{"relative": str(p.relative_to(ROOT / "objects")), "pin": pin(p)}
            for p in sorted((ROOT / "objects").rglob("*.olean")) if p.is_file() and not p.is_symlink()]
        result["elapsed_from_preparation_seconds"] = time.monotonic() - prepared["started_monotonic"]
        result["cumulative_known_actual_elapsed_seconds"] = CONTROL["budget"]["prior_actual_seconds"] + result["elapsed_from_preparation_seconds"]
        result["cumulative_actual_elapsed_seconds"] = None
        result["unmeasured_prior_preparation_runs"] = CONTROL["budget"]["unmeasured_prior_preparation_runs"]
        result["actual_time_qualification"] = "Known measured subtotal excludes the unmeasured Math13 preparation; its conservative reservation is included only in the debit."
        result["cumulative_debited_seconds"] = CONTROL["budget"]["prior_debit_seconds"] + result["elapsed_from_preparation_seconds"]
        save(destination, result)

def report_chunks(name, raw, expected):
    size = 8192
    count = (len(raw)+size-1)//size
    print("ROOT197_ORIGINAL_AUDIT_BEGIN "+json.dumps(
        {"name":name,"pin":expected,"chunk_bytes":size,"chunk_count":count},
        sort_keys=True,separators=(",",":")),flush=True)
    for index in range(count):
        piece = raw[index*size:(index+1)*size]
        print("ROOT197_ORIGINAL_AUDIT_CHUNK "+json.dumps(
            {"name":name,"index":index,"base64":base64.b64encode(piece).decode("ascii")},
            sort_keys=True,separators=(",",":")),flush=True)
    print("ROOT197_ORIGINAL_AUDIT_END "+name,flush=True)

def report():
    for path in sorted((ROOT / "evidence").rglob("*")):
        if not path.is_file() or path.suffix not in (".json", ".log") or path.name.endswith(".heartbeat.json"):
            continue
        raw, name = path.read_bytes(), str(path.relative_to(ROOT))
        if len(raw) > 65536 and path.suffix == ".log" and path.is_relative_to(ROOT / "evidence/modules"):
            report_chunks(name, raw, pin(path))
            continue
        print("ROOT197_TEXT_BEGIN " + json.dumps({"path": name, "pin": pin(path)}), flush=True)
        if len(raw) <= 65536:
            print(raw.decode("utf-8", errors="replace"), flush=True)
        else:
            print(raw[:16384].decode("utf-8", errors="replace"), flush=True)
            print("[MIDDLE OMITTED HERE; COMPLETE ORIGINAL FILE IN ARTIFACT]", flush=True)
            print(raw[-49152:].decode("utf-8", errors="replace"), flush=True)
        print("ROOT197_TEXT_END " + name, flush=True)

parser = argparse.ArgumentParser()
parser.add_argument("phase", choices=("qualify", "run", "report"))
parser.add_argument("--root", required=True)
args = parser.parse_args()
ROOT = Path(args.root).resolve()
CONTROL = read(ROOT / "controls/CONTROL.json")
need(CONTROL["schema"] == "p196.root197.compact-math.hosted-control.v1", "Wrong control schema")
def interrupted(signum, frame):
    raise InterruptedError("Controller interrupted; no automatic re-entry")
signal.signal(signal.SIGTERM, interrupted)
try:
    {"qualify": qualify, "run": run_native, "report": report}[args.phase]()
except BaseException as error:
    save(ROOT / "evidence" / (args.phase + "-controller-error.json"),
         {"phase": args.phase, "error_type": type(error).__name__, "message": str(error),
          "automatic_retry": False, "native_nonentry_not_inferred_from_exception": True})
    print(json.dumps({"phase": args.phase, "status": "STOPPED", "error_type": type(error).__name__,
                      "message": str(error)}), flush=True)
    raise SystemExit(1)
