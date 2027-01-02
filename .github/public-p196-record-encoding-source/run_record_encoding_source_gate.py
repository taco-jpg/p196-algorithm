#!/usr/bin/env python3
"""Bounded source-only record-codec gate; no repository or original endpoint writes."""
from __future__ import annotations
import argparse, base64, datetime as dt, hashlib, importlib.util, json, os
import resource, signal, stat, subprocess, sys, time, traceback
from pathlib import Path

DIR = ".github/public-p196-record-encoding-source"
WORKFLOW = ".github/workflows/public-p196-record-encoding-source.yml"
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "organization/physical-reorganization-checkpoint-35"
PHYSICAL = 100663296
AGGREGATE = 2147483648
LOG_DELIVERY = 16777216
LIMITS = {"cpu_seconds":1200,"wall_seconds":300,"address_space_bytes":8589934592,
          "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864,
          "object_bytes":100663296,"cleanup_seconds":5,"max_descendants":128,
          "max_tracked_processes":1024,"max_proc_entries":65536}

def need(ok, why):
    if not ok:
        raise ValueError(why)

def pin(raw):
    h = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0")
    h.update(raw)
    return {"bytes":len(raw), "git_blob":h.hexdigest(), "sha256":hashlib.sha256(raw).hexdigest()}

def unique(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate source-gate JSON key")
        out[key] = value
    return out

def parsed(raw):
    def invalid(value):
        raise ValueError("Nonfinite source-gate JSON: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2,
                       allow_nan=False) + "\n").encode()

def safe(name):
    need(type(name) is str and name and not name.startswith("/")
         and all(x not in ("", ".", "..") for x in name.split("/")), "Safe complete file role")
    return name

def read(root, name, expected=None):
    path = root
    for part in safe(name).split("/"):
        path = path / part
        need(not path.is_symlink(), "No source-gate symlinks")
    need(path.is_file() and stat.S_ISREG(path.stat().st_mode)
         and path.stat().st_size <= PHYSICAL, "Bounded regular complete source")
    raw = path.read_bytes()
    need(len(raw) <= PHYSICAL and (expected is None or pin(raw) == expected),
         "Whole source pin: " + name)
    return raw

def fresh(path, raw):
    need(type(raw) is bytes and len(raw) <= PHYSICAL and not path.exists()
         and not path.is_symlink(), "Fresh bounded output")
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    with path.open("xb") as stream:
        need(stream.write(raw) == len(raw), "Complete source-gate write")
        stream.flush()
        os.fsync(stream.fileno())
    need(path.read_bytes() == raw, "Whole source-gate readback")
    return pin(raw)

def timestamp(value):
    need(type(value) is str and value.endswith("Z"), "Exact UTC authorization time")
    return dt.datetime.fromisoformat(value[:-1] + "+00:00").timestamp()

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    need(spec is not None and spec.loader is not None, "Exact local source module")
    result = importlib.util.module_from_spec(spec)
    sys.modules[name] = result
    spec.loader.exec_module(result)
    return result

def apply(raw, spans):
    pieces, cursor = [], 0
    for row in spans:
        at = row["offset"]
        before, after = row["before"].encode("utf-8"), row["after"].encode("utf-8")
        need(type(at) is int and at >= cursor and raw[at:at+len(before)] == before,
             "Complete byte-coordinate splice preimage")
        pieces.extend((raw[cursor:at], after))
        cursor = at + len(before)
    return b"".join(pieces + [raw[cursor:]])

def report_pass(report, count, kind="ordinary"):
    need(report["status"] == "PASS", "Actual case report passed")
    if kind == "publisher":
        need(report["run"] == count and report["expected"] == count
             and report["failed"] == 0 and report["skipped"] == 0
             and len(report["cases"]) == count
             and all(row["status"] == "PASS" for row in report["cases"])
             and len({row["name"] for row in report["cases"]}) == count,
             "Every literal publisher method passed")
    elif kind == "origin":
        need(type(report["testsRun"]) is int and report["testsRun"] == count
             and len(report["expected_ids"]) == count
             and report["expected_ids"] == report["started_ids"] == report["passed_ids"]
             and all(report[k] == 0 for k in
                     ("errors","failures","skipped","expected_failures","unexpected_successes")),
             "Complete separate origin method domain")
    elif kind == "candidate":
        need(type(report["testsRun"]) is int and report["testsRun"] == count
             and len(report["expected"]) == count
             and report["expected"] == report["started"] == report["passed"]
             and all(report[k] == [] for k in
                     ("errors","failures","skipped","expectedFailures","unexpectedSuccesses"))
             and report["source_before"] == report["source_after"],
             "All exact candidate methods and source afterimages")
    else:
        need(type(report["testsRun"]) is int and report["testsRun"] == count
             and len(report["case_names"]) == count
             and report["case_names"] == report["started"] == report["passed"]
             and all(report[k] == [] for k in
                     ("errors","failures","skipped","expectedFailures","unexpectedSuccesses")),
             "Complete original finite method domain")

def delivery(output, selected):
    rows, total = [], 0
    for name in sorted(selected):
        path = output / safe(name)
        if not path.exists():
            continue
        raw = read(output, name)
        total += len(raw)
        need(total <= LOG_DELIVERY and len(rows) < 256, "Complete selected log delivery bound")
        rows.append({"path":name, "identity":pin(raw)})
    manifest = {"schema":"p196.manifest-record-encoding.complete-log-delivery.v1",
                "files":rows, "file_count":len(rows), "bytes":total,
                "selection":"Complete receipts, phase records and full stdout/stderr; no temporary fixtures.",
                "truncated":False, "archive_requests":0}
    raw_manifest = encoded(manifest)
    print("P196_RECORD_ENCODING_MANIFEST " + base64.b64encode(raw_manifest).decode(), flush=True)
    for row in rows:
        raw = read(output, row["path"], row["identity"])
        print("P196_RECORD_ENCODING_FILE_BEGIN " + json.dumps(row, sort_keys=True), flush=True)
        data = base64.b64encode(raw).decode()
        for at in range(0, len(data), 60000):
            print("P196_RECORD_ENCODING_DATA " + data[at:at+60000], flush=True)
        print("P196_RECORD_ENCODING_FILE_END " + json.dumps(row, sort_keys=True), flush=True)
    print("P196_RECORD_ENCODING_DELIVERY_COMPLETE " + json.dumps(
          {"manifest":pin(raw_manifest), "file_count":len(rows), "bytes":total,
           "truncated":False}, sort_keys=True), flush=True)
    return pin(raw_manifest)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-sha256", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    controls = Path(__file__).resolve(strict=True).parent
    repo = controls.parent.parent.resolve(strict=True)
    output = args.out.absolute()
    need(str(output) == str(output.resolve(strict=False)) and not output.exists()
         and not output.is_relative_to(repo), "Fresh external source-gate output")
    output.mkdir(mode=0o700, parents=True)
    state = {"schema":"p196.manifest-record-encoding.source-gate.v1",
             "status":"INCOMPLETE", "phases":[], "reports":{},
             "current_physical_source_executed":False,
             "production_encoding_selection":None, "full39_acceptance":False,
             "native_acceptance":False, "original_endpoint_requests":0,
             "archive_requests":0, "ref_updates":0,
             "expected_domains":{"old190":190,"separate200":12,"publisher":44,
                                 "candidate_legacy":158,"new_encoding":50}}
    selected = {"RESULT.json", "exception.txt"}
    protected = {}
    before = None
    begun = time.monotonic()
    try:
        for limit, value in ((resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8589934592),
                             (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_CORE,0),
                             (resource.RLIMIT_FSIZE,PHYSICAL)):
            resource.setrlimit(limit, (value,value))
            need(resource.getrlimit(limit) == (value,value), "Unchanged source gate resource bound")
        def expired(signum, frame):
            raise ValueError("Source gate aggregate deadline")
        signal.signal(signal.SIGALRM, expired)
        signal.alarm(2700)
        root_raw = read(controls, "Root-binding.json")
        need(hashlib.sha256(root_raw).hexdigest() == args.root_sha256,
             "Genuine externally selected Root binding")
        root = parsed(root_raw)
        source_raw = read(controls, "SOURCE_INPUT.json", root["source_input"])
        source = parsed(source_raw)
        need(root["schema"] == "p196.manifest-record-encoding.Root-source-gate.v1"
             and root["status"] == "ROOT_SELECTED_SOURCE_CASES_ONLY"
             and source["schema"] == "p196.manifest-record-encoding.source-input.v1"
             and root["repository"] == REPOSITORY and root["branch"] == BRANCH
             and root["ci_parent"] == source["ci_parent"]
             and root["candidate_pairs"] == source["candidate_pairs"]
             and root["source_files"] == source["static_files"]
             and root["limits"] == source["limits"] == LIMITS
             and root["decoded_document_byte_limit"] == AGGREGATE
             and root["complete_log_delivery_byte_limit"] == LOG_DELIVERY
             and root["production_encoding_selection"] is None
             and root["full39_acceptance"] is False and root["native_acceptance"] is False
             and root["original_endpoint_requests"] == 0 and root["ref_updates"] == 0,
             "Exact source-only Root scope, identities and unchanged limits")
        review = root["source_review"]
        need(type(review) is dict and set(review) == {"bytes","git_blob","sha256"}
             and type(review["bytes"]) is int and 0 < review["bytes"] <= PHYSICAL
             and len(review["git_blob"]) == 40 and len(review["sha256"]) == 64,
             "Separately pinned actual Root source review")
        now = time.time()
        issued, expires = timestamp(root["issued_at"]), timestamp(root["expires"])
        need(issued <= now < expires and 0 < expires-issued <= 604800,
             "Current finite Root source-case authorization")
        env = dict(os.environ)
        need(env.get("GITHUB_REPOSITORY") == REPOSITORY
             and env.get("GITHUB_REF") == "refs/heads/" + BRANCH
             and env.get("GITHUB_EVENT_NAME") == "push"
             and env.get("GITHUB_RUN_NUMBER") == str(root["run_number"])
             and env.get("GITHUB_RUN_ATTEMPT") == str(root["attempt"]) == "1"
             and env.get("GITHUB_JOB") == "source-gate", "Exact current Actions producer")
        head = env.get("GITHUB_SHA", "")
        need(len(head) == 40 and all(c in "0123456789abcdef" for c in head),
             "Actual current CI commit identity")
        git_env = {"PATH":os.defpath, "LANG":"C", "LC_ALL":"C",
                   "GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
                   "GIT_TERMINAL_PROMPT":"0","GIT_ALLOW_PROTOCOL":"",
                   "GIT_NO_REPLACE_OBJECTS":"1","GIT_NO_LAZY_FETCH":"1"}
        command = ["git","--no-replace-objects","--no-lazy-fetch","--no-optional-locks",
                   "-C",str(repo),"cat-file","commit",head]
        commit = subprocess.run(command, env=git_env, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, timeout=10, check=True).stdout
        need(len(commit) <= PHYSICAL, "Bounded complete current commit provider")
        commit_sha = hashlib.sha1(b"commit " + str(len(commit)).encode() + b"\0" + commit).hexdigest()
        header = commit.split(b"\n\n",1)[0].splitlines()
        parents = [line[7:].decode("ascii") for line in header if line.startswith(b"parent ")]
        need(commit_sha == head and parents == [root["ci_parent"]["commit"]],
             "Exact current checkpoint parent lease")
        event_path = Path(env["GITHUB_EVENT_PATH"]).resolve(strict=True)
        need(event_path.stat().st_size <= PHYSICAL, "Bounded actual push event")
        event = parsed(event_path.read_bytes())
        need(event.get("after") == head and event.get("before") == root["ci_parent"]["commit"]
             and event.get("ref") == "refs/heads/" + BRANCH, "Exact leased normal push event")
        protected[DIR+"/Root-binding.json"] = pin(root_raw)
        protected[DIR+"/SOURCE_INPUT.json"] = pin(source_raw)
        for name, expected in source["static_files"].items():
            protected[DIR+"/"+name] = pin(read(controls,name,expected))
        template = read(controls, "workflow.template.yml", source["static_files"]["workflow.template.yml"]).decode()
        expected_workflow = template.replace("@@ROOT_SHA256@@", pin(root_raw)["sha256"]).replace(
            "@@DRIVER_SHA256@@", source["static_files"]["run_record_encoding_source_gate.py"]["sha256"]).replace(
            "@@INPUT_SHA256@@", pin(source_raw)["sha256"])
        workflow_raw = read(repo, WORKFLOW)
        need(workflow_raw == expected_workflow.encode(), "Exact generated bounded workflow")
        protected[WORKFLOW] = pin(workflow_raw)
        inherited = repo / ".github/public-p196-format-inspection"
        old_raw = read(inherited,"operative-file-map.json",source["antecedent"]["operative_map"])
        old_map = parsed(old_raw)
        need(len(old_map["files"]) == 186 and old_map["full39_commands_unchanged"] == 39,
             "All literal operative controls")
        protected[".github/public-p196-format-inspection/operative-file-map.json"] = pin(old_raw)
        for row in old_map["files"]:
            need(row["mode"] == "100644", "Literal inherited control mode")
            protected[".github/public-p196-format-inspection/"+row["path"]] = pin(
                read(inherited,row["path"],row["identity"]))
        for row in source["fixture_files"]:
            need(row["mode"] == "100644", "Literal fixture mode")
            protected[row["path"]] = pin(read(repo,row["path"],row["identity"]))
        before = {name: pin(read(repo,name,p)) for name,p in protected.items()}
        need(sum(p["bytes"] for p in before.values()) <= AGGREGATE,
             "All complete inputs within original evidence envelope")
        config = parsed(read(inherited,"configuration.json",source["antecedent"]["configuration"]))
        extra = parsed(read(inherited,"origin200-configuration.json",source["antecedent"]["origin200_configuration"]))
        full = parsed(read(inherited,"final39-configuration.json",source["antecedent"]["final39_configuration"]))
        need(len(config["commands"]) == 7 and len(extra["commands"]) == 1
             and len(full["commands"]) == 39 and config["commands"] == source["original_seven_commands"]
             and extra["commands"] == source["original_separate200_commands"],
             "Every original seven/39/separate12 command retained")
        packet = parsed(read(controls,"PAIRS.json",source["candidate_pairs"]))
        need(len(packet["pairs"]) == 9 and len(packet["additions"]) == 2
             and packet["source_map"]["source_pin_count"] == 53
             and packet["source_map"]["predecessor"] == source["source51"]
             and packet["new_Root_encoding_selection"] is None
             and packet["actual_Python_result"] is None
             and packet["physical_source_installation"] is None,
             "Exact unadopted canonical predecessor/source53 packet")
        replacement = {}
        for pair in packet["pairs"]:
            prior, after = pair["before_utf8"].encode(), pair["after_utf8"].encode()
            need(pin(prior) == pair["before"] and pin(after) == pair["after"]
                 and apply(prior,pair["forward"]) == after
                 and apply(after,pair["inverse"]) == prior
                 and pair["coordinate_unit"] == "UTF8 bytes",
                 "All complete canonical source pairs and inverses")
            compile(prior, pair["path"]+"#before", "exec")
            compile(after, pair["path"]+"#after", "exec")
            replacement[Path(pair["path"]).name] = after
        for name, value in packet["additions"].items():
            raw = value["utf8"].encode()
            need(pin(raw) == value["identity"], "Whole candidate addition")
            compile(raw,name,"exec")
            replacement[Path(name).name] = raw
        candidate_tests = read(controls,"test_manifest_record_encoding.py",
                               source["static_files"]["test_manifest_record_encoding.py"])
        compile(candidate_tests,"test_manifest_record_encoding.py","exec")
        replacement["test_manifest_record_encoding.py"] = candidate_tests
        stage = output / "candidate-stage"
        stage.mkdir(mode=0o700)
        staged = {}
        for row in old_map["files"]:
            raw = read(inherited,row["path"],row["identity"])
            staged[row["path"]] = fresh(stage/row["path"],raw)
        for name, raw in replacement.items():
            if name in staged:
                (stage/name).unlink()
            staged[name] = fresh(stage/name,raw)
        specification = {"schema":"p196.manifest-record-encoding.stage.v1",
                         "files":staged,"encoding_case_domain":source["encoding_case_domain"],
                         "production_selection":None,
                         "qualification":"Canonical source successor on an external test stage; original CI fixtures are unchanged."}
        fresh(stage/"candidate-stage.json",encoded(specification))
        state.update(root_binding=pin(root_raw),source_input=pin(source_raw),
                     producer={"run_id":env["GITHUB_RUN_ID"],"run_number":root["run_number"],
                               "attempt":root["attempt"],"head":head,"job":"source-gate"},
                     commit_provider=pin(commit),source_before=before,
                     candidate_stage=staged,candidate_pairs=source["candidate_pairs"])

        R = module("record_encoding_process_runtime", inherited/"process_runtime.py")
        need(pin(read(inherited,"process_runtime.py")) == source["antecedent"]["process_runtime"],
             "Literal shared process recorder")
        R.enable_subreaper()
        phases = output/"phases"; phases.mkdir(mode=0o700)
        legacy_out = output/"legacy"; legacy_out.mkdir(mode=0o700)
        temporary = output/"temporary"; temporary.mkdir(mode=0o700)
        python = str(Path(sys.executable).resolve(strict=True))
        child_env = {"PATH":os.defpath,"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
                     "TMPDIR":str(temporary),"PYTHONNOUSERSITE":"1",
                     "PYTHONDONTWRITEBYTECODE":"1","PYTHONUNBUFFERED":"1",
                     "GITHUB_RUN_ID":env["GITHUB_RUN_ID"],
                     "GITHUB_RUN_ATTEMPT":env["GITHUB_RUN_ATTEMPT"],
                     "GITHUB_SHA":head,"GITHUB_JOB":"source-gate"}
        need(not ({"GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN","GITHUB_EVENT_PATH"}
                  & set(child_env)), "No case child credentials")
        def exact_argv(command):
            need(command["critical"] is True and command["argv"][0] == "python3",
                 "Original critical finite-case command")
            result = [part.replace("<public-controls>",str(inherited)).replace(
                "<external-evidence>",str(legacy_out)) for part in command["argv"]]
            result[0] = python
            return result
        jobs = [
            ("001-capacity8",exact_argv(config["commands"][0]),repo,
             "legacy/capacity/cases.json",8,"ordinary"),
            ("002-literal158",exact_argv(config["commands"][1]),repo,
             "legacy/format-cases/cases.json",158,"ordinary"),
            ("003-selector12",exact_argv(config["commands"][2]),repo,
             "legacy/selector-cases/cases.json",12,"ordinary"),
            ("004-origin75",exact_argv(config["commands"][3]),repo,
             "legacy/origin75-12.json",12,"origin"),
            ("005-origin200",exact_argv(extra["commands"][0]),repo,
             "legacy/origin200-12.json",12,"origin"),
            ("006-publisher44",[python,"-I","-B",str(inherited/"test_public_outputs.py"),
                 "--evidence",str(legacy_out/"publisher44")],repo,
             "legacy/publisher44/cases.json",44,"publisher"),
            ("007-candidate158",[python,"-I","-B",str(controls/"run_candidate_cases.py"),
                 "--stage",str(stage),"--out",str(output/"candidate-legacy158.json"),
                 "--mode","legacy158"],stage,"candidate-legacy158.json",158,"candidate"),
            ("008-encoding50",[python,"-I","-B",str(controls/"run_candidate_cases.py"),
                 "--stage",str(stage),"--out",str(output/"encoding50.json"),
                 "--mode","encoding50"],stage,"encoding50.json",50,"candidate")]
        for label, argv, cwd, report_name, count, kind in jobs:
            phase = R.run_process(label,argv,cwd,child_env,phases,LIMITS,
                                  min(os.sched_getaffinity(0)),begun+2600)
            state["phases"].append(phase)
            selected.add(report_name)
            for suffix in (".started.json",".result.json",".stdout",".stderr"):
                selected.add("phases/"+label+suffix)
            need(phase["status"] == "PASS" and type(phase["exit_code"]) is int
                 and phase["exit_code"] == 0 and phase["failure"] is None
                 and phase["overflow"] is False and phase["stream_complete"] is True
                 and phase["cleanup"]["complete"] is True
                 and not phase["cleanup"]["survivors"] and not phase["cleanup"]["errors"],
                 "Complete bounded actual finite-case process: "+label)
            report_raw = read(output,report_name)
            report_pass(parsed(report_raw),count,kind)
            state["reports"][report_name] = pin(report_raw)
            need(time.time() < expires,"Root authorization remains current")
        need(len(state["phases"]) == 8 and len(state["reports"]) == 8,
             "Every original and separate actual case phase entered and passed")
        stage_after = {name:pin(read(stage,name,expected)) for name,expected in staged.items()}
        need(stage_after == staged,"All complete candidate source afterimages literal")
        state["candidate_stage_after"] = stage_after
        state["source_after"] = {name:pin(read(repo,name,p)) for name,p in before.items()}
        need(state["source_after"] == before, "Every inherited control and fixture stays literal")
        need(sum(p["bytes"] for p in before.values())+sum(p["bytes"] for p in staged.values())
             +sum(phase["captured_bytes"] for phase in state["phases"]) <= AGGREGATE,
             "Complete staged inputs and captured streams in unchanged evidence envelope")
        state["status"] = "PASS_SOURCE_CASES_ONLY"
    except BaseException as error:
        state["status"] = "FAILED"
        state["error_type"] = type(error).__name__
        state["error"] = str(error)[:4096]
        fresh(output/"exception.txt",traceback.format_exc().encode("utf-8"))
    finally:
        signal.alarm(0)
        if before is not None and "source_after" not in state:
            try:
                state["source_after"] = {name:pin(read(repo,name,p)) for name,p in before.items()}
                need(state["source_after"] == before,"Literal original source after failure")
            except BaseException as error:
                state["status"] = "FAILED"
                state["source_after_error"] = type(error).__name__+": "+str(error)[:4096]
        for folder_name in ("phases","legacy/capacity/phases","legacy/format-cases/phases"):
            folder = output/folder_name
            if folder.exists():
                for path in folder.iterdir():
                    need(path.is_file() and not path.is_symlink(),"Complete phase file delivery")
                    selected.add(path.relative_to(output).as_posix())
        for name in ("legacy/capacity/cases.json","legacy/capacity/capacity-case-result.json",
                     "legacy/capacity/capacity-case-exception.txt",
                     "legacy/format-cases/cases.json","legacy/format-cases/row-format-case-result.json",
                     "legacy/format-cases/row-format-case-exception.txt",
                     "legacy/selector-cases/cases.json","legacy/origin75-12.json",
                     "legacy/origin200-12.json","legacy/publisher44/cases.json",
                     "candidate-legacy158.json","encoding50.json"):
            selected.add(name)
        state["elapsed_seconds"] = time.monotonic()-begun
        state["max_rss_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        state["qualification"] = "Actual finite source cases only; no production map, format grant, current-source/full39 or native acceptance."
        state["selected_delivery"] = sorted(name for name in selected if (output/name).exists() or name=="RESULT.json")
        fresh(output/"RESULT.json",encoded(state))
        try:
            delivery(output,selected)
        except BaseException as error:
            print("P196_RECORD_ENCODING_DELIVERY_REFUSED "+json.dumps(
                  {"error_type":type(error).__name__,"error":str(error)[:4096],
                   "result":pin(read(output,"RESULT.json")),"truncated":False},sort_keys=True),flush=True)
            return 1
    return 0 if state["status"] == "PASS_SOURCE_CASES_ONLY" else 1

if __name__ == "__main__":
    raise SystemExit(main())
