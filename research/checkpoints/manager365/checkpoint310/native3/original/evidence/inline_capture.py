#!/usr/bin/env python3
"""Bounded DATA-only inline custody. No subprocess, network or proof command."""
import base64
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import signal
import stat
import time

def capture_original_evidence(root, state, config, start):
    if state.get("cleanup", {}).get("confirmed_empty") is not True:
        return {"status": "SKIPPED_DESCENDANTS_NOT_CONFIRMED_EMPTY", "complete": False}
    now = time.monotonic()
    if not math.isfinite(start) or not 0 <= start <= now < start + 176.0:
        return {"status": "SKIPPED_CAPTURE_WINDOW_EXHAUSTED", "complete": False}
    deadline = min(start + 176.0, now + 20.0)
    def hard_stop(_signum, _frame):
        os._exit(124)
    signal.signal(signal.SIGALRM, hard_stop)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, deadline - time.monotonic()))
    wire_cap, body_cap, file_cap = 12*1024*1024, 64*1024*1024, 8*1024*1024
    transport_cap, count_cap = 8*1024*1024, 1024
    wire = raw_total = transport_total = 0
    stream_hash = hashlib.sha256()
    sequence = 0
    completed, emitted_bodies, failures, missing = {}, {}, [], []
    root = Path(root).resolve(strict=True)
    if not root.is_dir():
        raise ValueError("CAPTURE_ROOT")
    def check_time():
        if time.monotonic() >= deadline - 0.25:
            raise TimeoutError("INLINE_CAPTURE_DEADLINE")
    def identity(raw):
        return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    def key(pin):
        return (pin["bytes"], pin["sha256"], pin["git_blob"])
    def frame(kind, data):
        nonlocal wire, sequence
        check_time()
        row = {"kind":kind, "sequence":sequence, **data}
        line = ("P196_N3_EVIDENCE_V1 "+json.dumps(row, sort_keys=True,
                 separators=(",",":"), ensure_ascii=True)+"\n").encode()
        if len(line) > 16384 or wire + len(line) > wire_cap:
            raise ValueError("INLINE_WIRE_OR_LINE_BOUND")
        offset = 0
        while offset < len(line):
            check_time()
            sent = os.write(1, line[offset:])
            if sent <= 0:
                raise OSError("INLINE_STDOUT_WRITE")
            offset += sent
        stream_hash.update(line)
        wire += len(line)
        sequence += 1
    def safe(path):
        path = Path(path)
        if path.is_symlink() or not stat.S_ISREG(path.lstat().st_mode):
            raise ValueError("NONREGULAR_CAPTURE_PATH")
        if not path.resolve(strict=True).is_relative_to(root):
            raise ValueError("CAPTURE_PATH_ESCAPE")
        name = path.relative_to(root).as_posix()
        if len(name.encode()) > 512 or any(x in ("", ".", "..") for x in name.split("/")):
            raise ValueError("CAPTURE_RELATIVE_PATH")
        return name
    def read_small(path):
        safe(path)
        size = path.stat().st_size
        if size > file_cap:
            raise ValueError("ORIGINAL_MEMBER_EXCEEDS_INLINE_BOUND")
        raw = path.read_bytes()
        if len(raw) != size:
            raise ValueError("ORIGINAL_MEMBER_CHANGED")
        return raw
    def hash_file(path, expected, limit):
        safe(path)
        size = path.stat().st_size
        if size != expected["bytes"] or not 0 <= size <= limit:
            raise ValueError("REFERENCED_OBJECT_SIZE_BOUND")
        digest = hashlib.sha256()
        git = hashlib.sha1(b"blob "+str(size).encode()+b"\0")
        count = 0
        with path.open("rb") as source:
            while True:
                check_time()
                block = source.read(1048576)
                if not block:
                    break
                count += len(block)
                if count > size:
                    raise ValueError("REFERENCED_OBJECT_CHANGED")
                digest.update(block)
                git.update(block)
        observed = {"bytes":count,"sha256":digest.hexdigest(),"git_blob":git.hexdigest()}
        if observed != expected:
            raise ValueError("REFERENCED_OBJECT_HASH_MISMATCH")
        return observed
    def record(path, raw, known):
        nonlocal raw_total, transport_total
        name, pin = safe(path), identity(raw)
        k = key(pin)
        if k in known:
            frame("IMMUTABLE_REFERENCE", {"path":name,"identity":pin,"source":known[k],
                  "actual_current_bytes_matched":True})
            completed[name] = pin
            return
        if k in emitted_bodies:
            frame("DUPLICATE_REFERENCE", {"path":name,"identity":pin,
                  "complete_record":emitted_bodies[k]})
            completed[name] = pin
            return
        packed = gzip.compress(raw, compresslevel=6, mtime=0)
        if raw_total + len(raw) > body_cap or transport_total + len(packed) > transport_cap:
            raise ValueError("INLINE_AGGREGATE_BOUND")
        packed_pin = identity(packed)
        record_id = len(emitted_bodies)
        chunks = (len(packed) + 6143)//6144
        frame("BEGIN", {"record_id":record_id,"path":name,"identity":pin,
              "encoding":"gzip-base64-of-original-file-bytes",
              "transport_identity":packed_pin,"chunks":chunks})
        for number, offset in enumerate(range(0,len(packed),6144)):
            frame("CHUNK", {"record_id":record_id,"index":number,
                  "data":base64.b64encode(packed[offset:offset+6144]).decode("ascii")})
        frame("END", {"record_id":record_id,"path":name,"identity":pin,
              "transport_identity":packed_pin,"chunks":chunks,"status":"COMPLETE_RECORD_EMITTED"})
        raw_total += len(raw)
        transport_total += len(packed)
        emitted_bodies[k] = record_id
        completed[name] = pin
    known, bundle = {}, None
    frozen = config["frozen"]
    for name, pin in frozen.items():
        if name != "plans":
            known[key(pin)] = {"git_blob":pin["git_blob"],"already_published_control":True}
    for name, pin in frozen["plans"].items():
        known[key(pin)] = {"git_blob":pin["git_blob"],"already_published_plan":name}
    frame("SESSION_BEGIN", {"task":"p196-manager365-original7-first-return-native",
          "native_attempt":3,"run_id":os.environ.get("GITHUB_RUN_ID"),
          "head":os.environ.get("GITHUB_SHA"),"prior_debit_seconds":421,
          "entry_limit_seconds":179,"capture_deadline_monotonic":deadline,
          "status":"INCOMPLETE_UNTIL_SESSION_END","cleanup":state["cleanup"]})
    early = ["evidence/OUTER_RESULT.json","driver/EXECUTION.json",
             "evidence/native-driver.stdout","evidence/native-driver.stderr",
             "evidence/BOUND_OWNER.json","evidence/OWNER_RECORD.json","evidence/RUNTIME.json"]
    for name in early:
        path = root/name
        if not path.exists():
            missing.append(name)
            frame("MISSING_DIAGNOSTIC", {"path":name})
            continue
        try:
            record(path, read_small(path), known)
        except (OSError, ValueError) as error:
            failures.append({"path":name,"error":str(error)[:160]})
            frame("DIAGNOSTIC_NOT_CAPTURED", failures[-1])
    input_path = root/"inputs/INPUT_BUNDLE.json"
    if input_path.is_file():
        raw = read_small(input_path)
        if identity(raw) != frozen["input"]:
            raise ValueError("CAPTURE_INPUT_PIN")
        bundle = json.loads(raw)
        for i, item in enumerate(bundle["files"]):
            embedded = item["body"].encode("utf-8")
            if identity(embedded) != item["identity"]:
                raise ValueError("CAPTURE_EMBEDDED_SOURCE_PIN")
            known[key(item["identity"])] = {"container":frozen["input"],
                  "json_pointer":"/files/"+str(i)+"/body","already_published_literal_member":True}
        for i, item in enumerate(bundle["prefix_reuse"]["records"]):
            if identity(item["body"].encode("utf-8")) != item["identity"]:
                raise ValueError("CAPTURE_EMBEDDED_ORIGINAL_PIN")
            known[key(item["identity"])] = {"container":frozen["input"],
                  "json_pointer":"/prefix_reuse/records/"+str(i)+"/body",
                  "already_published_original_record":True}
    excluded = set()
    if bundle is not None:
        excluded.update("driver/"+p["object_path"] for p in bundle["providers"])
        excluded.update("driver/lib/"+t["module"].replace(".","/")+".olean"
                        for t in bundle["targets"][:2])
        if len(excluded) != 252:
            raise ValueError("EXACT_IMPORTED_OBJECT_EXCLUSION_SET")
    execution_path = root/"driver/EXECUTION.json"
    execution = {}
    if execution_path.is_file():
        execution = json.loads(read_small(execution_path))
    required_records, requirement_errors = {}, []
    def original_name(text):
        path = Path(text)
        if not path.is_absolute():
            path = root/path
        resolved = path.resolve(strict=False)
        if not resolved.is_relative_to(root):
            raise ValueError("REQUIRED_RECORD_PATH_ESCAPE")
        name = path.relative_to(root).as_posix()
        if len(name.encode()) > 512 or any(x in ("", ".", "..") for x in name.split("/")):
            raise ValueError("REQUIRED_RECORD_PATH")
        return name
    def expect(text, pin, reason):
        name = original_name(text)
        previous = required_records.get(name)
        if previous and previous["identity"] is not None and pin is not None and previous["identity"] != pin:
            requirement_errors.append({"path":name,"error":"CONFLICTING_ORIGINAL_RECORD_IDENTITIES"})
        if previous is None:
            required_records[name] = {"identity":pin,"reasons":[reason]}
        else:
            previous["reasons"].append(reason)
            if previous["identity"] is None:
                previous["identity"] = pin
        return name
    for name in ("evidence/OUTER_RESULT.json","evidence/BOUND_OWNER.json",
                 "evidence/OWNER_RECORD.json","evidence/RUNTIME.json","driver/EXECUTION.json",
                 "driver/PREFLIGHT.json","driver/COMBINED_PACKAGE.json","driver/PREFIX_RESTORED.json",
                 "driver/PROVIDERS_VERIFIED.json","driver/MATERIALIZER_RESULT.json",
                 "driver/RUNTIME_RECORD.json","driver/runtime_evidence/checker_build_stdout.log",
                 "driver/runtime_evidence/checker_build_stderr.log",
                 "evidence/actual-run.json","evidence/workflow-history.json",
                 "evidence/activation-commit.json","evidence/trigger.json","evidence/workflow-source.json"):
        expect(name,None,"required_shared_original")
    expect("evidence/outer.py",state.get("outer_identity"),"executed_controller")
    expect("evidence/inline_capture.py",config["frozen"]["inline_capture"],"executed_data_emitter")
    if bundle is not None:
        expect("inputs/INPUT_BUNDLE.json",frozen["input"],"frozen_input")
        expect("driver/INPUT_BUNDLE.json",frozen["input"],"used_input")
        expect("inputs/driver.py",frozen["driver"],"frozen_driver")
        expect("driver/execute_serial.py",frozen["driver"],"used_driver")
        for item in bundle["files"]:
            expect("driver/"+item["path"],item["identity"],"exact_selected_source_or_audit")
        for item in bundle["prefix_reuse"]["records"]:
            expect("driver/inherited_original/"+item["identity"]["git_blob"]+".txt",
                   item["identity"],"inherited_original_record")
    else:
        requirement_errors.append({"path":"inputs/INPUT_BUNDLE.json","error":"NO_AUTHENTICATED_INPUT"})
    if execution:
        for name in ("evidence/OWNER_RECORD.json","driver/OWNER_RECORD.json"):
            expect(name,execution.get("owner_record_identity"),"actual_owner_identity")
        runtime_pin = execution.get("runtime",{}).get("record")
        for name in ("evidence/RUNTIME.json","driver/RUNTIME_RECORD.json"):
            expect(name,runtime_pin,"actual_runtime_identity")
        restoration = execution.get("prefix_restoration")
        if restoration:
            expect(restoration["path"],restoration["identity"],"original_prefix_restore_record")
        events = [event for event in execution.get("events",[])
                  if event.get("kind") == "TRACKED_INPUT_READBACK"]
        for event in events:
            if "record_path" not in event or "record_identity" not in event:
                requirement_errors.append({"path":"driver/EXECUTION.json","error":"INCOMPLETE_SNAPSHOT_EVENT"})
            else:
                expect(event["record_path"],event["record_identity"],"original_snapshot_event:"+event.get("label",""))
        for stage in execution.get("stages",[]):
            if stage.get("log_path") and stage.get("log_identity"):
                expect(stage["log_path"],stage["log_identity"],"original_stage_log")
            else:
                requirement_errors.append({"path":"driver/EXECUTION.json","error":"STAGE_LOG_IDENTITY_MISSING"})
            for when in ("before","after"):
                snapshot = stage.get("inputs_"+when)
                if snapshot is None:
                    if stage.get("status") == "EXIT_ZERO":
                        requirement_errors.append({"path":"driver/EXECUTION.json","error":"PASSED_STAGE_SNAPSHOT_MISSING"})
                    continue
                label = stage["module"]+":"+stage["kind"]+":"+when
                joined = [event for event in events if event.get("label") == label]
                if len(joined) != 1 or joined[0].get("record_identity") != snapshot.get("full_record_identity"):
                    requirement_errors.append({"path":"driver/EXECUTION.json","error":"STAGE_SNAPSHOT_EVENT_JOIN",
                                               "label":label})
        for target in execution.get("targets",[]):
            ack = target.get("durable_ack")
            if ack:
                expect(ack["path"],ack["identity"],"original_durable_ack")
            if target.get("status") == "ALL_THREE_GATES_PASS_NOT_ADOPTED" and not ack:
                requirement_errors.append({"path":"driver/EXECUTION.json","error":"PASSED_TARGET_ACK_MISSING"})
            capture = target.get("object_capture")
            if capture:
                manifest = root/"driver/capture"/target["module"]/"MANIFEST.json"
                literal = (json.dumps(capture,indent=2,ensure_ascii=False)+"\n").encode()
                expect(manifest,identity(literal),"original_manifest_literal_capture_record")
                expect(capture["object_path"],capture["object"],"original_same_object")
                for part in capture["parts"]:
                    expect(part["path"],part["identity"],"original_object_carrier_part")
            elif target.get("status") == "ALL_THREE_GATES_PASS_NOT_ADOPTED":
                requirement_errors.append({"path":"driver/EXECUTION.json","error":"PASSED_TARGET_CAPTURE_MISSING"})
    else:
        requirement_errors.append({"path":"driver/EXECUTION.json","error":"NO_ORIGINAL_EXECUTION_RECORD"})
    current_runtime = root/"evidence/RUNTIME.json"
    if current_runtime.is_file():
        try:
            runtime_doc = json.loads(read_small(current_runtime))
            for field in ("checker_build_stdout","checker_build_stderr"):
                entry = runtime_doc[field]
                expect(entry["path"],entry["identity"],"fresh_checker_build_log")
                expect("driver/runtime_evidence/"+field+".log",entry["identity"],"used_checker_build_log")
        except (ValueError,KeyError,TypeError) as error:
            requirement_errors.append({"path":"evidence/RUNTIME.json","error":"RUNTIME_LOG_BINDING:"+str(error)[:120]})
    captured_objects, object_carrier_paths = {}, {}
    for target in execution.get("targets",[]):
        capture = target.get("object_capture")
        if capture:
            object_path = Path(capture["object_path"])
            name = safe(object_path)
            module = target["module"]
            manifest_path = root/"driver/capture"/module/"MANIFEST.json"
            if json.loads(read_small(manifest_path)) != capture:
                raise ValueError("ORIGINAL_CAPTURE_MANIFEST_JOIN")
            observed_object = hash_file(object_path, capture["object"], 32*1024*1024)
            if observed_object != capture["object"] or capture["object"] != target["object_after_all_gates"]:
                raise ValueError("CURRENT_OBJECT_CARRIER_JOIN")
            carrier_names = [safe(manifest_path)]
            for part in capture["parts"]:
                part_path = Path(part["path"])
                if identity(read_small(part_path)) != part["identity"]:
                    raise ValueError("ORIGINAL_CAPTURE_PART_JOIN")
                carrier_names.append(safe(part_path))
            captured_objects[name] = capture["object"]
            object_carrier_paths[name] = carrier_names
    paths = {}
    for directory in ("evidence","inputs","driver","providers/evidence"):
        top = root/directory
        if not top.exists():
            continue
        for path in sorted(top.rglob("*")):
            check_time()
            if path.is_symlink():
                raise ValueError("CAPTURE_TREE_SYMLINK")
            if path.is_dir():
                continue
            name = safe(path)
            if name in excluded or name in captured_objects or name.endswith("TASK_ENTERED_ONCE.lock"):
                continue
            paths[name] = path
            if len(paths) > count_cap:
                raise ValueError("CAPTURE_RECORD_COUNT")
    critical = ["evidence/OUTER_RESULT.json","evidence/BOUND_OWNER.json",
                "evidence/OWNER_RECORD.json","evidence/RUNTIME.json","driver/EXECUTION.json"]
    for name in critical:
        if name not in paths and name not in missing:
            missing.append(name)
    failed_logs = set()
    for stage in execution.get("stages",[]):
        if stage.get("status") != "EXIT_ZERO" and stage.get("log_path"):
            failed_logs.add(safe(Path(stage["log_path"])))
    if execution.get("status") != "ALL_39_NEW_PLUS_6_INHERITED_GATES_PASS_NOT_ADOPTED":
        stages = execution.get("stages",[])
        if stages and stages[-1].get("log_path"):
            failed_logs.add(safe(Path(stages[-1]["log_path"])))
    def priority(name):
        if name in failed_logs:
            return (0,name)
        if name in critical or name in ("evidence/native-driver.stdout","evidence/native-driver.stderr"):
            return (1,name)
        if name.startswith("driver/tracked/"):
            return (3,name)
        if name.startswith(("driver/targets/","driver/target_acks/","driver/capture/")):
            return (4,name)
        if name.startswith("driver/") and name.endswith(".json"):
            return (2,name)
        if name.startswith("evidence/blob-") or name.startswith("inputs/"):
            return (6,name)
        return (5,name)
    for name, path in sorted(paths.items(), key=lambda item:priority(item[0])):
        if name in completed:
            continue
        try:
            record(path, read_small(path), known)
        except TimeoutError:
            failures.append({"path":name,"error":"INLINE_CAPTURE_DEADLINE"})
            break
        except (OSError, ValueError) as error:
            failures.append({"path":name,"error":str(error)[:160]})
            if time.monotonic() < deadline - 0.5:
                frame("RECORD_NOT_CAPTURED",failures[-1])
            if wire >= wire_cap - 65536 or transport_total >= transport_cap:
                break
    for name, pin in captured_objects.items():
        dependencies = object_carrier_paths[name]
        if all(path in completed for path in dependencies):
            frame("OBJECT_CARRIER_CUSTODY", {"path":name,"identity":pin,
                  "original_record_paths":dependencies,"actual_current_bytes_matched":True})
            completed[name] = pin
        else:
            failures.append({"path":name,"error":"INCOMPLETE_ORIGINAL_OBJECT_CARRIERS"})
    runtime_path = root/"evidence/RUNTIME.json"
    runtime_verified = False
    if runtime_path.is_file():
        runtime = json.loads(read_small(runtime_path))
        checker = Path(runtime["checker_output"]["path"])
        safe(checker)
        expected = config["checker_output_identity"]
        if runtime["checker_output"]["identity"] != expected or checker.stat().st_size != expected["bytes"]:
            failures.append({"path":safe(checker),"error":"CHECKER_NOT_EQUAL_TO_ORIGINAL_CUSTODY"})
        else:
            digest = hashlib.sha256()
            git = hashlib.sha1(b"blob "+str(expected["bytes"]).encode()+b"\0")
            count = 0
            with checker.open("rb") as source:
                while True:
                    check_time()
                    block = source.read(1048576)
                    if not block:
                        break
                    count += len(block)
                    if count > expected["bytes"]:
                        raise ValueError("CHECKER_SIZE_CHANGED")
                    digest.update(block)
                    git.update(block)
            observed = {"bytes":count,"sha256":digest.hexdigest(),"git_blob":git.hexdigest()}
            if observed != expected:
                failures.append({"path":safe(checker),"error":"CHECKER_FINAL_HASH_MISMATCH"})
            else:
                frame("ORIGINAL_BINARY_CUSTODY_REFERENCE", {"path":safe(checker),"identity":observed,
                      "source":config["checker_binary_custody"],"actual_current_bytes_matched":True,
                      "fresh_build_logs_required":True,"duplicate_binary_upload":False})
                runtime_verified = True
    required_shared = ["evidence/OUTER_RESULT.json","evidence/BOUND_OWNER.json",
          "evidence/OWNER_RECORD.json","evidence/RUNTIME.json","driver/EXECUTION.json",
          "driver/PREFLIGHT.json","driver/COMBINED_PACKAGE.json","driver/PREFIX_RESTORED.json",
          "driver/PROVIDERS_VERIFIED.json","driver/MATERIALIZER_RESULT.json",
          "driver/RUNTIME_RECORD.json","driver/runtime_evidence/checker_build_stdout.log",
          "driver/runtime_evidence/checker_build_stderr.log"]
    required_shared += [name for name, row in required_records.items()
                        if any(reason.startswith("original_snapshot_event:") for reason in row["reasons"])]
    requirement_failures = list(requirement_errors)
    for name, required in required_records.items():
        if name not in completed:
            requirement_failures.append({"path":name,"error":"MISSING_REQUIRED_ORIGINAL_RECORD",
                                         "expected_identity":required["identity"]})
        elif required["identity"] is not None and completed[name] != required["identity"]:
            requirement_failures.append({"path":name,"error":"CHANGED_REQUIRED_ORIGINAL_RECORD",
                                         "expected_identity":required["identity"],
                                         "captured_identity":completed[name]})
    failures.extend(requirement_failures)
    invalid_required_paths = {item["path"] for item in requirement_failures}
    target_coverage = []
    for target in execution.get("targets",[]):
        if target.get("status") != "ALL_THREE_GATES_PASS_NOT_ADOPTED":
            continue
        module = target["module"]
        required = list(required_shared)
        required += [safe(Path(s["log_path"])) for s in execution["stages"] if s["module"] == module]
        required += [safe(Path(target["durable_ack"]["path"]))]
        capture = target.get("object_capture")
        if capture:
            object_name = safe(Path(capture["object_path"]))
            required += object_carrier_paths.get(object_name,[]) + [object_name]
        absent = [name for name in required if name not in completed or name in invalid_required_paths]
        target_coverage.append({"module":module,"order":target["order"],
             "inline_evidence_complete":not absent and capture is not None and runtime_verified,
             "missing":absent[:24],"missing_count":len(absent),"admission_granted":False})
    remaining = [name for name in paths if name not in completed]
    complete = (not remaining and not failures and not missing
                and all(item["inline_evidence_complete"] for item in target_coverage)
                and (not execution.get("targets") or runtime_verified))
    result = {"status":"INLINE_COMPLETE" if complete else "INLINE_INCOMPLETE",
              "complete":complete,"observed_original_paths":len(paths),
              "complete_original_paths":len(completed),"unique_emitted_bodies":len(emitted_bodies),
              "raw_unique_bytes":raw_total,"gzip_transport_bytes":transport_total,
              "wire_bytes_before_end":wire,"stream_sha256_before_end":stream_hash.hexdigest(),
              "missing_diagnostics":missing,"uncaptured_paths":remaining[:24],
              "uncaptured_count":len(remaining),"failures":failures[:24],"failure_count":len(failures),
              "target_coverage":target_coverage,"checker_runtime_verified":runtime_verified,
              "required_record_count":len(required_records),
              "required_record_failures":requirement_failures[:24],
              "required_record_failure_count":len(requirement_failures),
              "inherited_objects_excluded_as_existing_imports":2 if bundle else 0,
              "existing_provider_objects_excluded":250 if bundle else 0,
              "all_snapshot_files_required":True,"admission_granted":False,
              "capture_elapsed_seconds":time.monotonic()-now,
              "elapsed_from_original_entry_start":time.monotonic()-start}
    frame("SESSION_END",result)
    signal.setitimer(signal.ITIMER_REAL,0)
    return result
