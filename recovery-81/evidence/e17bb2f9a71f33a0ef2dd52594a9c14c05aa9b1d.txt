#!/usr/bin/env python3
"""Bounded current-origin53 fixtures; no source, origin or format adoption."""
from __future__ import annotations
import argparse, base64, datetime as dt, hashlib, importlib.util, json, os
import resource, signal, stat, subprocess, sys, time, traceback
from pathlib import Path

DIR = ".github/public-p196-current-origin53-cases"
WORKFLOW = ".github/workflows/public-p196-current-origin53-cases.yml"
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
         and not output.is_relative_to(repo), "Fresh external source53 fixture output")
    output.mkdir(mode=0o700, parents=True)
    state = {"schema":"p196.current-origin53.source-gate.v1", "status":"INCOMPLETE",
             "phases":[], "reports":{}, "current_source":None,
             "current_measurement":None, "native_origin_result":None,
             "production_encoding_selection":None, "format_grant":None,
             "full39_acceptance":False, "native_acceptance":False,
             "original_endpoint_requests":0, "archive_requests":0, "ref_updates":0,
             "expected_domains":{"native32":32,"original48":48,"current52":52,"measurement20":20},
             "earlier454_rerun":False}
    selected = {"RESULT.json", "exception.txt"}
    before, stage_before, stages = None, {}, {}
    begun = time.monotonic()
    try:
        for limit, value in ((resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8589934592),
                             (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_CORE,0),
                             (resource.RLIMIT_FSIZE,PHYSICAL)):
            resource.setrlimit(limit, (value,value))
            need(resource.getrlimit(limit) == (value,value), "Unchanged source gate resource bound")
        def expired(signum, frame):
            raise ValueError("Source53 fixture aggregate deadline")
        signal.signal(signal.SIGALRM, expired)
        signal.alarm(2700)
        root_raw = read(controls, "Root-binding.json")
        need(hashlib.sha256(root_raw).hexdigest() == args.root_sha256,
             "Genuine externally selected Root binding")
        root = parsed(root_raw)
        source_raw = read(controls, "SOURCE_INPUT.json", root["source_input"])
        source = parsed(source_raw)
        need(root["schema"] == "p196.current-origin53.Root-source-gate.v1"
             and root["status"] == "ROOT_SELECTED_SOURCE_CASES_ONLY"
             and source["schema"] == "p196.current-origin53.source-input.v1"
             and root["repository"] == source["repository"] == REPOSITORY
             and root["branch"] == source["branch"] == BRANCH
             and root["source_files"] == source["static_files"]
             and root["case_domains"] == source["case_domains"] == state["expected_domains"]
             and root["limits"] == source["limits"] == LIMITS
             and root["decoded_document_byte_limit"] == source["decoded_document_byte_limit"] == AGGREGATE
             and root["complete_log_delivery_byte_limit"] == source["complete_log_delivery_byte_limit"] == LOG_DELIVERY
             and root["source_gate_receipt"] == source["accepted_454_source_gate_receipt"]
             and root["current_source"] is None and root["native_origin_result"] is None
             and root["production_encoding_selection"] is None and root["format_grant"] is None
             and root["full39_acceptance"] is False and root["native_acceptance"] is False
             and type(root["original_endpoint_requests"]) is int and root["original_endpoint_requests"] == 0
             and type(root["ref_updates"]) is int and root["ref_updates"] == 0,
             "Exact finite source-only Root scope and unchanged limits")
        for field in ("source_review", "workflow_counter_observation"):
            review = root[field]
            need(type(review) is dict and set(review) == {"bytes","git_blob","sha256"}
                 and type(review["bytes"]) is int and 0 < review["bytes"] <= PHYSICAL
                 and type(review["git_blob"]) is str and len(review["git_blob"]) == 40
                 and type(review["sha256"]) is str and len(review["sha256"]) == 64
                 and all(c in "0123456789abcdef" for c in review["git_blob"]+review["sha256"]),
                 "Separately pinned actual Root review and workflow-counter observation")
        need(type(root["run_number"]) is int and root["run_number"] > 0
             and type(root["attempt"]) is int and root["attempt"] == 1,
             "Externally observed prospective workflow run and attempt")
        now = time.time()
        issued, expires = timestamp(root["issued_at"]), timestamp(root["expires"])
        need(issued <= now < expires and 0 < expires-issued <= 604800,
             "Current finite Root source-case authorization")
        env = dict(os.environ)
        need(env.get("GITHUB_REPOSITORY") == REPOSITORY
             and env.get("GITHUB_REF") == "refs/heads/" + BRANCH
             and env.get("GITHUB_EVENT_NAME") == "push"
             and env.get("GITHUB_RUN_NUMBER") == str(root["run_number"])
             and env.get("GITHUB_RUN_ATTEMPT") == str(root["attempt"])
             and env.get("GITHUB_JOB") == "source53-gate", "Exact current Actions producer")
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
        parents = [line[7:].decode("ascii") for line in
                   commit.split(b"\n\n",1)[0].splitlines() if line.startswith(b"parent ")]
        need(commit_sha == head and parents == [root["ci_parent"]["commit"]],
             "Exact actual checkpoint parent lease")
        event_path = Path(env["GITHUB_EVENT_PATH"]).resolve(strict=True)
        need(event_path.stat().st_size <= PHYSICAL, "Bounded actual push event")
        event = parsed(event_path.read_bytes())
        need(event.get("after") == head and event.get("before") == root["ci_parent"]["commit"]
             and event.get("ref") == "refs/heads/" + BRANCH, "Exact leased normal push event")
        protected = {DIR+"/Root-binding.json":pin(root_raw),
                     DIR+"/SOURCE_INPUT.json":pin(source_raw)}
        for name, expected in source["static_files"].items():
            protected[DIR+"/"+name] = pin(read(controls,name,expected))
        template = read(controls,"workflow.template.yml",source["static_files"]["workflow.template.yml"]).decode()
        expected_workflow = template.replace("@@ROOT_SHA256@@",pin(root_raw)["sha256"]).replace(
            "@@DRIVER_SHA256@@",source["static_files"]["run_source53_gate.py"]["sha256"]).replace(
            "@@INPUT_SHA256@@",pin(source_raw)["sha256"])
        workflow_raw = read(repo,WORKFLOW)
        need(workflow_raw == expected_workflow.encode(),"Exact generated bounded workflow")
        protected[WORKFLOW] = pin(workflow_raw)
        before = {name:pin(read(repo,name,p)) for name,p in protected.items()}
        bundle_raw = read(controls,"STAGES.json",source["static_files"]["STAGES.json"])
        bundle = parsed(bundle_raw)
        need(bundle["schema"] == "p196.current-origin53.fixture-stage.v1"
             and bundle["case_executions"] == 152 and set(bundle["stages"]) == {"original","current"}
             and bundle["domains"] == source["domains"]
             and bundle["limits"] == LIMITS and bundle["production_encoding_selection"] is None
             and bundle["native_origin_result"] is None and bundle["actual_Python"] is None
             and pin(bundle["source_gate_receipt"]["utf8"].encode()) ==
                 bundle["source_gate_receipt"]["identity"] == source["accepted_454_source_gate_receipt"],
             "Complete exact staged fixture domain and actual predecessor source receipt")
        receipt = parsed(bundle["source_gate_receipt"]["utf8"].encode())
        need(receipt["status"] == "PASS_ACTUAL_SOURCE_CASES_ONLY"
             and receipt["case_executions"] == 454 and receipt["full39_acceptance"] is False
             and receipt["production_encoding_selection"] is None,
             "Prior454 receipt is antecedent source evidence only")
        fresh(output/"accepted-454-source-gate.json",bundle["source_gate_receipt"]["utf8"].encode())
        selected.add("accepted-454-source-gate.json")
        for sha, descriptor in bundle["bodies"].items():
            raw = descriptor["utf8"].encode()
            need(pin(raw) == descriptor["identity"] and pin(raw)["git_blob"] == sha,
                 "Every complete staged body is authenticated before any import")
        expected_body_keys = set()
        total_staged = 0
        for stage_name, files in bundle["stages"].items():
            stage = output/"projects"/stage_name
            stage.mkdir(mode=0o700,parents=True)
            for name, expected in files.items():
                raw = bundle["bodies"][expected["git_blob"]]["utf8"].encode()
                need(pin(raw) == expected,"Whole selected stage body")
                fresh(stage/safe(name),raw)
                total_staged += len(raw)
                need(total_staged <= AGGREGATE,"Complete original stage aggregate bound")
                expected_body_keys.add(expected["git_blob"])
                if name.endswith(".py"):
                    compile(raw,name,"exec")
            descriptor = {"schema":"p196.current-origin53.actual-stage.v1",
                          "files":files,"domains":{k:v for k,v in bundle["domains"].items()
                                                if v["stage"] == stage_name},
                          "production_selection":None}
            stage_pin = fresh(stage/"STAGE.json",encoded(descriptor))
            stages[stage_name] = {"root":stage,"manifest":stage_pin}
            stage_before[stage_name] = {name:pin(read(stage,name,p)) for name,p in files.items()}
        need(expected_body_keys == set(bundle["bodies"]),
             "Every embedded source has an explicit selected fixture role")
        need(sum(p["bytes"] for p in before.values())+total_staged <= AGGREGATE,
             "All complete source and stage bytes within unchanged evidence envelope")
        state.update(root_binding=pin(root_raw),source_input=pin(source_raw),
                     producer={"run_id":env["GITHUB_RUN_ID"],"run_number":root["run_number"],
                               "attempt":root["attempt"],"head":head,"job":"source53-gate"},
                     commit_provider=pin(commit),source_before=before,stage_before=stage_before,
                     accepted_source_gate_receipt=source["accepted_454_source_gate_receipt"],
                     stage_manifests={k:v["manifest"] for k,v in stages.items()})
        R = module("source53_process_runtime",controls/"process_runtime.py")
        need(pin(read(controls,"process_runtime.py")) == source["static_files"]["process_runtime.py"],
             "Literal shared process recorder")
        R.enable_subreaper()
        phases=output/"phases";phases.mkdir(mode=0o700)
        temporary=output/"temporary";temporary.mkdir(mode=0o700)
        python=str(Path(sys.executable).resolve(strict=True))
        child_env={"PATH":os.defpath,"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
                   "TMPDIR":str(temporary),"PYTHONNOUSERSITE":"1",
                   "PYTHONDONTWRITEBYTECODE":"1","PYTHONUNBUFFERED":"1",
                   "GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
                   "GIT_TERMINAL_PROMPT":"0","GIT_ALLOW_PROTOCOL":"",
                   "GIT_NO_REPLACE_OBJECTS":"1","GIT_NO_LAZY_FETCH":"1"}
        for index,domain_name in enumerate(("native32","original48","current52","measurement20"),1):
            domain=bundle["domains"][domain_name]
            chosen=stages[domain["stage"]]
            label="%03d-%s"%(index,domain_name)
            report_name=domain_name+".json"
            argv=[python,"-I","-B",str(controls/"run_source53_cases.py"),
                  "--stage",str(chosen["root"]),"--manifest-sha256",chosen["manifest"]["sha256"],
                  "--out",str(output/report_name),"--domain",domain_name]
            phase=R.run_process(label,argv,chosen["root"],child_env,phases,LIMITS,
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
                 "Complete bounded actual fixture process: "+domain_name)
            report_raw=read(output,report_name);report=parsed(report_raw)
            need(report["schema"] == "p196.current-origin53.actual-fixture-cases.v1"
                 and report["status"] == "PASS" and report["domain"] == domain_name
                 and type(report["testsRun"]) is int and report["testsRun"] == domain["count"]
                 and report["expected"] == report["started"] == report["passed"] == domain["ids"]
                 and all(report[k] == [] for k in
                         ("failures","errors","skipped","expectedFailures","unexpectedSuccesses"))
                 and report["source_before"] == report["source_after"] == bundle["stages"][domain["stage"]]
                 and report["fixture_manifest"] == chosen["manifest"]
                 and report["production_encoding_selection"] is None
                 and report["full39_acceptance"] is False and report["native_acceptance"] is False,
                 "Every exact original/current/measurement method passed")
            state["reports"][report_name]=pin(report_raw)
            need(time.time()<expires,"Root authorization remains current")
        need(len(state["phases"]) == len(state["reports"]) == 4,
             "Every separate original and current fixture phase entered and passed")
        state["stage_after"]={name:{p:pin(read(desc["root"],p,expected))
                             for p,expected in bundle["stages"][name].items()}
                              for name,desc in stages.items()}
        need(state["stage_after"] == stage_before,"All original and current fixture bytes stay literal")
        state["source_after"]={name:pin(read(repo,name,p)) for name,p in before.items()}
        need(state["source_after"] == before,"Every protected CI control stays literal")
        need(sum(p["bytes"] for p in before.values())+total_staged
             +sum(p["captured_bytes"] for p in state["phases"]) <= AGGREGATE,
             "Complete inputs and captured streams within unchanged envelope")
        state["case_executions"]=152
        state["status"]="PASS_SOURCE53_FIXTURES_ONLY"
    except BaseException as error:
        state["status"]="FAILED"
        state["error_type"]=type(error).__name__
        state["error"]=str(error)[:4096]
        fresh(output/"exception.txt",traceback.format_exc().encode("utf-8"))
    finally:
        signal.alarm(0)
        if before is not None and "source_after" not in state:
            try:
                state["source_after"]={name:pin(read(repo,name,p)) for name,p in before.items()}
                need(state["source_after"] == before,"Protected controls remain literal after failure")
            except BaseException as error:
                state["status"]="FAILED"
                state["source_after_error"]=type(error).__name__+": "+str(error)[:4096]
        if stages and "stage_after" not in state:
            try:
                state["stage_after"]={name:{p:pin(read(desc["root"],p,expected))
                     for p,expected in stage_before[name].items()} for name,desc in stages.items()}
                need(state["stage_after"] == stage_before,"Fixture sources remain literal after failure")
            except BaseException as error:
                state["status"]="FAILED"
                state["stage_after_error"]=type(error).__name__+": "+str(error)[:4096]
        phases=output/"phases"
        if phases.exists():
            for path in phases.iterdir():
                need(path.is_file() and not path.is_symlink(),"Complete phase stream delivery")
                selected.add(path.relative_to(output).as_posix())
        state["elapsed_seconds"]=time.monotonic()-begun
        state["max_rss_kib"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        state["qualification"]="Source53 fixture evidence only. No original acquisition, measured current origin, current capacity, production encoding, formatting, full39 or native acceptance."
        state["selected_delivery"]=sorted(name for name in selected if (output/name).exists() or name=="RESULT.json")
        fresh(output/"RESULT.json",encoded(state))
        try:
            delivery(output,selected)
        except BaseException as error:
            print("P196_RECORD_ENCODING_DELIVERY_REFUSED "+json.dumps(
                {"error_type":type(error).__name__,"error":str(error)[:4096],
                 "result":pin(read(output,"RESULT.json")),"truncated":False},sort_keys=True),flush=True)
            return 1
    return 0 if state["status"] == "PASS_SOURCE53_FIXTURES_ONLY" else 1

if __name__ == "__main__":
    raise SystemExit(main())
