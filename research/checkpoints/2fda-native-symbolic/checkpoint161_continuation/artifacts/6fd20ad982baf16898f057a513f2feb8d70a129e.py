"""Strictly verify only new modules against exact accepted parent objects."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal, subprocess, sys, time, traceback
from pathlib import Path
from common import ROOT, EVIDENCE, COUNTERS, checked, get_text, pin, publish_json, publish_text, safe_module, write_json

def invoke(name, args, cwd, env, directory, limits):
    log = directory / (name + ".log")
    started = time.monotonic()
    def restrict():
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_CPU, (limits["cpu_seconds"], limits["cpu_seconds"]))
        resource.setrlimit(resource.RLIMIT_AS, (limits["address_space_bytes"], limits["address_space_bytes"]))
    timed_out = False
    with log.open("wb") as output:
        process = subprocess.Popen(args, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT,
                                   preexec_fn=restrict, start_new_session=True)
        try:
            exit_code = process.wait(timeout=limits["wall_seconds"])
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            exit_code = process.wait()
    result = {"name": name, "command": args, "cwd": str(cwd), "LEAN_PATH": env["LEAN_PATH"],
              "limits": limits, "LEAN_NUM_THREADS": env["LEAN_NUM_THREADS"], "exit_code": exit_code, "wall_timeout": timed_out,
              "elapsed_seconds": time.monotonic() - started, "log": str(log),
              "log_pin": pin(log.read_bytes()), "status": "PASS" if exit_code == 0 and not timed_out else "FAIL"}
    write_json(directory / (name + ".json"), result)
    return result

def axioms(log, endpoints, allowed):
    text = Path(log).read_text()
    parsed = {}
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text):
        name = match.group(1)
        assert name not in parsed, ("duplicate-axiom-output", name)
        names = match.group(2)
        parsed[name] = [] if names is None else [x.strip() for x in names.split(",") if x.strip()]
    assert set(parsed) == set(endpoints), (set(parsed), set(endpoints))
    assert all(a in allowed for values in parsed.values() for a in values), parsed
    return parsed

def original_parents_unchanged(selection):
    for row in selection["rows"]:
        relative = safe_module(row["module"])
        for kind, directory, suffix in [("source", "sources", ".lean"), ("object", "lib", ".olean")]:
            path = (ROOT / "parents" / directory / relative).with_suffix(suffix)
            checked(path.read_bytes(), row[kind], "unchanged-parent:" + row["module"] + ":" + kind)
        unified = (ROOT / "new-lib" / relative).with_suffix(".olean")
        assert unified.is_file() and not unified.is_symlink()
        checked(unified.read_bytes(), row["object"], "unchanged-unified-parent:" + row["module"])
        assert not unified.stat().st_mode & 0o222

def encode_new_object(path, directory):
    raw = path.read_bytes()
    opaque = (base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii") + "\n").encode()
    COUNTERS["new_object_encodings"] += 1
    (directory / "candidate.olean.gz.b64").write_bytes(opaque)
    parts = []
    for start in range(0, len(opaque), 1500000):
        fragment = opaque[start:start + 1500000]
        parts.append({"start": start, "end_exclusive": start + len(fragment), "pin": publish_text(fragment)})
    descriptor = {"schema": "p196.cp161.once-encoded-new-object.v1", "raw": pin(raw),
                  "encoding": "gzip-mtime0+base64-with-final-newline", "opaque": pin(opaque),
                  "literal_parts": parts, "encoding_invocations": 1, "raw_decodes": 0,
                  "whole_opaque_is_standalone_git_blob": len(parts) == 1}
    write_json(directory / "object-transport.json", descriptor)
    return {"descriptor": publish_json(descriptor), "complete_descriptor": descriptor}

def seal_text_evidence(directory):
    files = []
    for path in sorted(directory.rglob("*")):
        if not path.is_file() or path.suffix == ".olean" or path.name == "candidate.olean.gz.b64":
            continue
        b = path.read_bytes()
        if len(b) <= 1500000:
            p = publish_text(b)
            files.append({"path": str(path.relative_to(directory)), "pin": p})
    return files


ACTIVE_CONTEXT = {}

def finalize_input_custody(original_error=None):
    if not ACTIVE_CONTEXT:
        return {"status": "NOT_INITIALIZED", "native_acceptance_claimed": False}
    result = ACTIVE_CONTEXT["result"]
    selection = ACTIVE_CONTEXT["selection"]
    record = ACTIVE_CONTEXT.get("record")
    directory = ACTIVE_CONTEXT.get("directory")
    receipts = []; errors = []

    def observe(path, expected, role, required=True):
        if path is None:
            return None
        path = Path(path)
        row = {"role": role, "path": str(path), "expected": expected}
        data = None
        try:
            if not path.exists():
                assert not required, ("required-input-missing", role)
                row["status"] = "ABSENT"
            else:
                assert path.is_file() and not path.is_symlink(), ("not-regular-input", role)
                data = path.read_bytes()
                row["observed"] = pin(data)
                st = path.stat()
                row["mode"] = oct(st.st_mode & 0o777)
                row["nlink"] = st.st_nlink
                if expected is not None:
                    checked(data, expected, "terminal-custody:" + role)
                row["status"] = "EXACT" if expected is not None else "PRESERVED_UNACCEPTED_BYTES"
        except BaseException as failure:
            row["status"] = "FAILED"
            row["error"] = {"type": type(failure).__name__, "message": str(failure)}
            errors.append(row["error"] | {"role": role})
        receipts.append(row)
        return (row, data)

    for row in selection["rows"]:
        relative = safe_module(row["module"])
        for kind, folder, suffix in [("source", "sources", ".lean"), ("object", "lib", ".olean")]:
            observe((ROOT / "parents" / folder / relative).with_suffix(suffix),
                    row[kind], "accepted-parent:" + row["module"] + ":" + kind)
        observe((ROOT / "new-lib" / relative).with_suffix(".olean"),
                row["object"], "single-library-parent:" + row["module"])
    for pair in ACTIVE_CONTEXT["new_pairs"]:
        observe(pair["source_path"], pair["source"], "completed-new-source:" + pair["module"])
        observe(pair["object_path"], pair["object"], "completed-new-object:" + pair["module"])
    if record is not None:
        observe(ACTIVE_CONTEXT.get("source_path"), record["source"], "current-source")
        observed = observe(ACTIVE_CONTEXT.get("object_path"), record.get("object"),
                           "current-object", required=record.get("object") is not None)
        if observed is not None and observed[1] is not None:
            obj_row, raw = observed
            record["terminal_observed_object"] = pin(raw)
            if directory is not None:
                try:
                    name = "candidate.olean" if record.get("object") else "unaccepted-candidate.olean"
                    destination = directory / name
                    if destination.exists() and pin(destination.read_bytes()) != pin(raw):
                        destination = directory / ("unaccepted-terminal-" + pin(raw)["sha256"] + ".olean")
                    if not destination.exists():
                        destination.write_bytes(raw)
                    checked(destination.read_bytes(), pin(raw), "preserved-terminal-object")
                    destination.chmod(0o444)
                    record["terminal_object_copy"] = {"path": str(destination), "pin": pin(raw)}
                except BaseException as failure:
                    errors.append({"role": "terminal-object-copy", "type": type(failure).__name__, "message": str(failure)})
        if directory is not None:
            record["terminal_existing_codec_files"] = []
            for name in ("candidate.olean.gz.b64", "object-transport.json"):
                path = directory / name
                if path.is_file():
                    record.setdefault("terminal_existing_codec_files", []).append({"path": str(path), "pin": pin(path.read_bytes())})
    custody = {"schema": "p196.cp161.terminal-input-custody.v1",
               "status": "PASS" if not errors else "FAIL",
               "checks": len(receipts), "receipts": receipts, "errors": errors,
               "native_or_codec_reexecutions": 0}
    if original_error is not None:
        custody["original_error"] = original_error
        if result["status"] == "PASS":
            result["publication_failure"] = original_error
        else:
            result["status"] = "FAILED"
            if record is not None and record["status"] == "RUNNING":
                record["status"] = "TARGET_DRIVER_FAILED"
            result["terminal_driver_error"] = original_error
    if errors:
        result["status"] = "FAILED"
        if record is not None:
            record["status_before_custody_failure"] = record["status"]
            record["status"] = "INPUT_CUSTODY_FAILED"
    if record is not None:
        record["terminal_input_custody"] = custody
    result["last_terminal_input_custody"] = custody
    write_json(EVIDENCE / "terminal-input-custody.json", custody)
    write_json(EVIDENCE / "native-result.json", result)
    if directory is not None and record is not None:
        write_json(directory / "terminal-input-custody.json", custody)
        write_json(directory / "native.json", record)
    return custody

def main(config_path):
    config_path = Path(config_path)
    cfg_bytes = config_path.read_bytes()
    assert pin(cfg_bytes)["sha256"] == os.environ["P196_PLAN_SHA256"]
    cfg = json.loads(cfg_bytes)
    for name, expected in cfg["controller_pins"].items():
        checked((Path(__file__).parent / name).read_bytes(), expected, "controller:" + name)
    runtime = json.loads((EVIDENCE / "runtime.json").read_bytes())
    restoration = json.loads((EVIDENCE / "parent-materialization.json").read_bytes())
    assert runtime["status"] == restoration["status"] == "PASS"
    selection = json.loads(get_text(cfg["parent_selection"]))
    assert len(selection["rows"]) == cfg["parent_count"]
    existing_modules = {r["module"] for r in selection["rows"]}
    completed_modules = set(existing_modules)
    lean = runtime["compiler"]["path"]; checker = runtime["checker"]["path"]
    checked(Path(lean).read_bytes(), runtime["compiler"], "compiler-at-gate")
    checked(Path(checker).read_bytes(), runtime["checker"], "checker-at-gate")
    limits = cfg["native_limits"]
    assert limits == {"cpu_seconds": 1200, "wall_seconds": 1210, "address_space_bytes": 8589934592, "threads": 1}
    sources = ROOT / "new-sources"; library = ROOT / "new-lib"
    sources.mkdir(parents=True, exist_ok=True); library.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(library)
    assert len(env["LEAN_PATH"].split(os.pathsep)) == 1
    env["LEAN_NUM_THREADS"] = "1"
    for private_name in ("GH_TOKEN", "GITHUB_TOKEN", "LEAN_SYSROOT"):
        env.pop(private_name, None)
    result = {"schema": "p196.cp161.hosted-native-result.v1", "status": "RUNNING",
              "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "workflow_commit": os.environ.get("GITHUB_SHA"), "frozen_plan": pin(cfg_bytes),
              "runtime": runtime, "parent_materialization": pin((EVIDENCE / "parent-materialization.json").read_bytes()),
              "parent_count": len(existing_modules), "targets": [], "accepted_parent_builds": 0,
              "accepted_parent_replays": 0, "decimal196_resolved": False}
    write_json(EVIDENCE / "native-result.json", result)
    new_pairs = []
    ACTIVE_CONTEXT.update(selection=selection, result=result, new_pairs=new_pairs, record=None, directory=None)
    library_rows = []
    for row in selection["rows"]:
        relative = safe_module(row["module"])
        original = (ROOT / "parents/lib" / relative).with_suffix(".olean")
        unified = (library / relative).with_suffix(".olean")
        assert original.is_file() and not original.is_symlink()
        checked(original.read_bytes(), row["object"], "single-library-original:" + row["module"])
        assert not original.stat().st_mode & 0o222
        unified.parent.mkdir(parents=True, exist_ok=True)
        if unified.exists():
            assert unified.is_file() and not unified.is_symlink()
            assert os.path.samefile(original, unified), "existing-unified-object-is-not-original-hardlink"
        else:
            os.link(original, unified)
        checked(unified.read_bytes(), row["object"], "single-library-hardlink:" + row["module"])
        assert not unified.stat().st_mode & 0o222
        library_rows.append({"module": row["module"], "object": row["object"],
                             "original": str(original), "unified": str(unified),
                             "same_inode": os.path.samefile(original, unified),
                             "nlink": unified.stat().st_nlink,
                             "method": "EXACT_RAW_HARDLINK_NO_CODEC_OR_PROOF"})
    result["single_library"] = {"root": str(library), "LEAN_PATH": env["LEAN_PATH"],
                                "accepted_objects": library_rows, "parent_codecs": 0,
                                "parent_builds": 0, "parent_replays": 0}
    write_json(EVIDENCE / "single-library.json", result["single_library"])
    write_json(EVIDENCE / "native-result.json", result)
    def all_inputs_unchanged():
        original_parents_unchanged(selection)
        for pair in new_pairs:
            checked(Path(pair["source_path"]).read_bytes(), pair["source"], "unchanged-new-parent-source")
            checked(Path(pair["object_path"]).read_bytes(), pair["object"], "unchanged-new-parent-object")
    for index, target in enumerate(cfg["new_targets"]):
        ACTIVE_CONTEXT.update(record=None, directory=None, source_path=None, object_path=None)
        module = target["module"]; relative = safe_module(module)
        assert module not in completed_modules
        assert target["source"]["blob"] not in cfg["prohibited_rebuild_sources"]
        endpoints = target["endpoints"]
        assert endpoints and len(set(endpoints)) == len(endpoints)
        assert all(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+", e) for e in endpoints)
        all_inputs_unchanged()
        source = get_text(target["source"])
        assert not re.search(r"\b(sorry|admit|native_decide)\b", source)
        assert not re.search(r"^\s*axiom\s", source, re.M)
        imports = re.findall(r"^import\s+(\S+)", source, re.M)
        assert imports == target["imports"]
        assert all(x in completed_modules for x in imports if x.startswith("P196."))
        source_path = (sources / relative).with_suffix(".lean")
        object_path = (library / relative).with_suffix(".olean")
        assert not source_path.exists() and not object_path.exists()
        source_path.parent.mkdir(parents=True, exist_ok=True); object_path.parent.mkdir(parents=True, exist_ok=True)
        source_path.write_text(source); source_path.chmod(0o444)
        directory = EVIDENCE / ("target-%02d" % index); directory.mkdir(parents=True, exist_ok=True)
        (directory / (relative.name + ".lean.txt")).write_text(source)
        record = {"module": module, "source": target["source"], "endpoints": endpoints,
                  "imports": imports, "status": "RUNNING", "stages": [], "object": None}
        result["targets"].append(record)
        ACTIVE_CONTEXT.update(record=record, directory=directory, source_path=source_path, object_path=object_path)
        write_json(EVIDENCE / "native-result.json", result)
        stage = invoke("strict", [lean, "-j1", "-DwarningAsError=true", "-Dprofiler=true", "-Dprofiler.threshold=1000", "-o", str(object_path), str(source_path)],
                       sources, env, directory, limits)
        record["stages"].append(stage)
        write_json(EVIDENCE / "native-result.json", result)
        if stage["status"] != "PASS":
            record["status"] = "STRICT_FAILED"; result["status"] = "FAILED"
            if object_path.exists():
                record["unaccepted_object"] = pin(object_path.read_bytes())
                shutil.copyfile(object_path, directory / "unaccepted-candidate.olean")
            break
        record["object"] = pin(object_path.read_bytes())
        object_path.chmod(0o444)
        shutil.copyfile(object_path, directory / "candidate.olean")
        write_json(EVIDENCE / "native-result.json", result)
        record["object_transport"] = encode_new_object(object_path, directory)
        write_json(EVIDENCE / "native-result.json", result)
        record["strict_axioms"] = axioms(stage["log"], endpoints, cfg["allowed_axioms"])
        stage = invoke("official-replay", [checker, module], sources, env, directory, limits)
        record["stages"].append(stage)
        write_json(EVIDENCE / "native-result.json", result)
        if stage["status"] != "PASS":
            record["status"] = "REPLAY_FAILED"; result["status"] = "FAILED"; break
        checked(object_path.read_bytes(), record["object"], "same-object-after-replay")
        audit_path = directory / "ImportedAudit.lean"
        audit_path.write_text("import " + module + "\n" + "".join("#check @" + e + "\n#print axioms " + e + "\n" for e in endpoints))
        stage = invoke("imported-axioms", [lean, "-j1", "-DwarningAsError=true", str(audit_path)],
                       sources, env, directory, limits)
        record["stages"].append(stage)
        write_json(EVIDENCE / "native-result.json", result)
        if stage["status"] != "PASS":
            record["status"] = "IMPORTED_AUDIT_FAILED"; result["status"] = "FAILED"; break
        record["imported_axioms"] = axioms(stage["log"], endpoints, cfg["allowed_axioms"])
        assert record["strict_axioms"] == record["imported_axioms"]
        checked(object_path.read_bytes(), record["object"], "same-object-after-imported-audit")
        checked(source_path.read_bytes(), target["source"], "same-current-source")
        all_inputs_unchanged()
        record["same_object_unchanged"] = True; record["accepted_parents_unchanged"] = True
        new_pairs.append({"module": module, "source_path": str(source_path), "object_path": str(object_path),
                          "source": target["source"], "object": record["object"]})
        record["status"] = "PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT"
        completed_modules.add(module)
        write_json(directory / "native.json", record)
        write_json(EVIDENCE / "native-result.json", result)
    custody = finalize_input_custody()
    if custody["status"] == "PASS" and len(result["targets"]) == len(cfg["new_targets"]) and all(r["status"] == "PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT" for r in result["targets"]):
        result["status"] = "PASS"
    for index, record in enumerate(result["targets"]):
        directory = EVIDENCE / ("target-%02d" % index)
        write_json(directory / "native.json", record)
        record["published_original_texts"] = seal_text_evidence(directory)
    result["public_support"] = []
    for name in ["runtime.json", "parent-materialization.json", "frozen-plan.json", "single-library.json"]:
        result["public_support"].append({"path": name, "pin": publish_text((EVIDENCE / name).read_bytes())})
    result["counters"] = dict(COUNTERS)
    write_json(EVIDENCE / "native-result.json", result)
    result_pin = publish_json(result)
    print("P196_CP161_NATIVE_RESULT_BEGIN")
    print(json.dumps({"result_pin": result_pin, "complete_result": result}, indent=2, ensure_ascii=False))
    print("P196_CP161_NATIVE_RESULT_END")
    assert result["status"] == "PASS", "New target failed; preserve this exact result before a source-only repair."

if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except BaseException as e:
        original = {"type": type(e).__name__, "message": str(e), "traceback": traceback.format_exc()}
        try:
            custody = finalize_input_custody(original)
        except BaseException as finalizer_error:
            custody = {"status": "FINALIZER_FAILED", "original_error": original,
                       "finalizer_error": {"type": type(finalizer_error).__name__,
                                           "message": str(finalizer_error),
                                           "traceback": traceback.format_exc()}}
        failure = {"schema": "p196.cp161.hosted-native-driver-failure.v1", "status": "FAILED",
                   "error": str(e), "traceback": original["traceback"], "counters": COUNTERS,
                   "terminal_input_custody": custody,
                   "native_result_status": ACTIVE_CONTEXT.get("result", {}).get("status", "NOT_INITIALIZED")}
        write_json(EVIDENCE / "driver-failure.json", failure)
        try:
            print("P196_CP161_DRIVER_FAILURE_PIN", json.dumps(publish_json(failure), sort_keys=True))
        except BaseException:
            print("P196_CP161_FAILURE_PUBLICATION_PENDING")
        raise
