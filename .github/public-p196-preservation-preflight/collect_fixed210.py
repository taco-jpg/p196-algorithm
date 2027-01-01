#!/usr/bin/env python3
"""Authenticate and close the exact separate fixed210 48-case preflight."""
import argparse
import ast
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

MAX_RECORD = 16777216
MAX_STREAM = 67108864
MAX_BLOB = 100663296
WORKFLOW = ".github/workflows/public-p196-preservation-preflight.yml"
ROOT_PLACEHOLDER = "__P196_PREFLIGHT_ROOT_SHA256__"
RUNTIME = {"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"}

def need(value, message):
    if not value:
        raise ValueError(message)

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate JSON field")
        result[key] = value
    return result

def parsed(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError("nonfinite JSON")))

def pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def plain(path, cap=MAX_BLOB):
    need(path.is_absolute() and str(path.resolve(strict=True)) == str(path), "canonical regular path")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= cap,
         "bounded unlinked regular file")
    raw = path.read_bytes()
    after = path.lstat()
    need((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)
         == (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
         and len(raw) == before.st_size, "unchanged complete file")
    return raw

def relative(name):
    need(isinstance(name,str) and name and not name.startswith("/") and "\\" not in name
         and "\0" not in name and all(p not in ("",".","..") for p in name.split("/")), "safe relative path")
    return name

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--controls", required=True, type=Path)
parser.add_argument("--repo", required=True, type=Path)
parser.add_argument("--evidence", required=True, type=Path)
parser.add_argument("--mode", choices=("authenticate","collect","diagnose"), required=True)
args = parser.parse_args()
controls = args.controls.resolve(strict=True)
source_root = args.repo.resolve(strict=True)
root_raw = plain(controls / "Root-input.json", MAX_RECORD)
root_input = parsed(root_raw)
root_sha = os.environ["P196_PREFLIGHT_ROOT_SHA256"]
need(pin(root_raw)["sha256"] == root_sha, "exact Root input")
need(root_input["schema"] == "p196.Root.fixed210-preflight.activation-input.v1", "Root input schema")
map_raw = plain(controls / "file-map.json", MAX_RECORD)
need(pin(map_raw) == root_input["file_map"], "complete file-map")
file_map = parsed(map_raw)
need(file_map["target"] == root_input["source"], "selected source identity")
expected_names = set()
for row in file_map["files"]:
    name = relative(row["path"])
    need(name not in expected_names and row["mode"] == "100644", "unique control tuple")
    expected_names.add(name)
    need(pin(plain(controls / name)) == row["identity"], "control pin " + name)
actual_names = {path.relative_to(controls).as_posix() for path in controls.rglob("*") if path.is_file()}
need(actual_names == expected_names | {"file-map.json","Root-input.json"}, "exact control file domain")
workflow_path = controls.parent / "workflows" / Path(WORKFLOW).name
workflow_raw = plain(workflow_path, MAX_RECORD)
need(workflow_raw.count(root_sha.encode("ascii")) == 1, "single workflow Root input slot")
template = workflow_raw.replace(root_sha.encode("ascii"), ROOT_PLACEHOLDER.encode("ascii"))
need(pin(template) == root_input["workflow_template"], "whole workflow template")
config_raw = plain(controls / "fixed210-preflight.json", MAX_RECORD)
need(pin(config_raw) == root_input["configuration"], "selected configuration")
config = parsed(config_raw)
need(config["target"] == root_input["source"] and config["mode"] == "inspect"
     and config["remote_writes"] is False, "read-only exact source preflight")
need(len(config["commands"]) == 1 and config["commands"][0] == {
    "stage":"fixed210-historical-manifest-48-cases",
    "argv":["python3","-I","-B","tools/tests/test_audit_fixed210_manifests.py",
            "--evidence","<external-evidence>/fixed210-48.json"],"critical":True},
    "single unchanged 48-case command")
need(len(config["control_pins"]) == 69 and len(config["source_pins"]) == 83, "exact input domains")
for name, identity in config["source_pins"].items():
    need(pin(plain(source_root / relative(name))) == identity, "complete source pin " + name)
for suffix, expected in (("HEAD",config["target"]["commit"]),("HEAD^{tree}",config["target"]["tree"])):
    observed = subprocess.run(["git","rev-parse",suffix], cwd=source_root, check=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout.decode("ascii").strip()
    need(observed == expected, "source checkout identity")
runtime_path = controls / "process_runtime.py"
need(pin(plain(runtime_path)) == RUNTIME, "literal runtime identity")
spec = importlib.util.spec_from_file_location("fixed210_exact_process_runtime", runtime_path)
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
R.need(R.pin(plain(runtime_path)) == RUNTIME, "runtime readback")
if args.mode == "authenticate":
    print("P196_PREFLIGHT_AUTHENTICATED " + json.dumps({
        "source":config["target"],"Root_input":pin(root_raw),"controls":69,"sources":83,
        "remote_writes":0,"native_acceptance":None},sort_keys=True))
    raise SystemExit(0)
root = args.evidence.resolve(strict=True)
if args.mode == "diagnose":
    paths = ["controller-exception.txt","after-accounting-exception.txt","result.json","fixed210-48.json"]
    paths.extend(path.relative_to(root).as_posix() for path in sorted((root / "phases").glob("*.stderr")))
    for name in paths:
        path = root / name
        if not path.exists():
            continue
        raw = R.read_beneath(root,name,MAX_STREAM,True)
        shown = raw if len(raw) <= 131072 else raw[:65536] + b"\n[bounded display]\n" + raw[-65536:]
        print("P196_PREFLIGHT_DIAGNOSTIC " + json.dumps({
            "path":name,"identity":R.pin(raw),"complete_display":len(raw)<=131072,
            "utf8":shown.decode("utf-8",errors="replace")},sort_keys=True))
    raise SystemExit(0)
raw_result = R.read_beneath(root,"result.json",MAX_RECORD,True)
result = R.parsed(raw_result)
R.need(result["schema"] == "p196.public.repository-maintenance.v1"
       and result["status"] == "PASS_SELECTED_PUBLIC_COMMANDS" and result["mode"] == "inspect"
       and result["configuration"] == R.pin(config_raw) and result["target"] == config["target"]
       and result["runtime"] == RUNTIME
       and result["driver"] == config["control_pins"]["public_maintenance.py"], "exact complete controller result")
R.need(result["failures"] == result["changed_paths"] == result["before_generated"]
       == result["after_generated"] == [] and result["checked_tree"] == config["target"]["tree"]
       and result["before_inventory"] == result["after_inventory"], "unchanged whole source tree")
for key in ("direct_native_commands","private_operations","remote_writes","complete_copied_body_bytes"):
    R.need(type(result[key]) is int and result[key] == 0, "zero unselected activity " + key)
R.need(result["native_acceptance"] is None and result["main_publication"] is False, "no native or publication claim")
labels = ["001-selected-head","002-selected-tree","003-initial-clean","004-before-tree-inventory",
          "005-fixed210-historical-manifest-48-cases","006-after-private-index",
          "007-after-stage-working-copy","008-after-write-tree","009-after-exact-diff",
          "010-after-tree-inventory"]
commands = result["commands"]
R.need(len(commands) == 10 and [p["label"] for p in commands] == labels, "all ten exact phases")
files = []
def capture(name,raw,export=True):
    identity = R.pin(raw)
    files.append({"path":name,"identity":identity,"complete_CI_read":True,
                  "Root_log_body_available":export and len(raw)<=262144})
    if export and len(raw)<=262144:
        print("P196_PREFLIGHT_WHOLE " + json.dumps({
            "path":name,"identity":identity,"encoding":"base64",
            "data":base64.b64encode(raw).decode("ascii")},sort_keys=True))
capture("result.json",raw_result)
phase_outputs = {}
for phase in commands:
    label = phase["label"]
    R.need(phase["status"] == "PASS" and type(phase["exit_code"]) is int and phase["exit_code"] == 0
           and phase["failure"] is None and phase["overflow"] is False and phase["stream_complete"] is True
           and phase["native_process_started"] is True and phase["spawn_outcome"] == "PROCESS_RETURNED"
           and phase["cleanup"]["complete"] is True and phase["cleanup"]["survivors"] == []
           and phase["cleanup"]["errors"] == [] and phase["scope"] == "ordinary-public-repository-maintenance",
           "complete zero exit and cleanup " + label)
    R.need(phase["limits"] == {"cpu_seconds":1200,"wall_seconds":1800,"address_space_bytes":8589934592,
                              "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":MAX_STREAM},
           "literal process limits " + label)
    receipt_name = "phases/" + label + ".result.json"
    receipt_raw = R.read_beneath(root,receipt_name,MAX_RECORD,True)
    phase_without_scope = {key:value for key,value in phase.items() if key != "scope"}
    R.need(R.encoded(R.parsed(receipt_raw)) == R.encoded(phase_without_scope), "whole receipt join " + label)
    capture(receipt_name,receipt_raw)
    R.need(set(phase["streams"]) == {"stdout","stderr"}, "complete paired stream domain " + label)
    total = 0
    for name in ("stdout","stderr"):
        relative_name = "phases/" + label + "." + name
        descriptor = phase["streams"][name]
        R.need(descriptor["path"] == str(root / relative_name), "exact stream path")
        raw = R.read_beneath(root,relative_name,MAX_STREAM,True)
        R.match(raw,descriptor["identity"],"whole stream")
        total += len(raw)
        capture(relative_name,raw)
        if name == "stdout":
            phase_outputs[label] = raw
    R.need(total == phase["captured_bytes"] <= MAX_STREAM, "complete captured bytes")
R.need(phase_outputs[labels[0]] == (config["target"]["commit"]+"\n").encode("ascii")
       and phase_outputs[labels[1]] == (config["target"]["tree"]+"\n").encode("ascii")
       and phase_outputs[labels[2]] == b"" and phase_outputs[labels[7]] == phase_outputs[labels[1]]
       and phase_outputs[labels[8]] == b"" and phase_outputs[labels[3]] == phase_outputs[labels[9]],
       "complete head tree clean inventory and inverse evidence")
R.need(R.pin(phase_outputs[labels[3]]) == result["before_inventory"], "actual inventory identity")
expected_argv = [str(Path(sys.executable).resolve(strict=True)),"-I","-B",
                 "tools/tests/test_audit_fixed210_manifests.py","--evidence",str(root/"fixed210-48.json")]
R.need(commands[4]["argv"] == expected_argv and commands[4]["cwd"] == str(source_root), "exact actual test invocation")

def read_fixed210_report():
    source_root = Path(os.environ["GITHUB_WORKSPACE"]) / "public-source"
    test_path = "tools/tests/test_audit_fixed210_manifests.py"
    test_raw = R.read_path(str(source_root / test_path), MAX_RECORD, True)
    R.match(test_raw, config["source_pins"][test_path], "FIXED210_WHOLE_TEST_SOURCE")
    classes = [node for node in ast.parse(test_raw.decode("utf-8")).body
               if isinstance(node, ast.ClassDef) and node.name == "Fixed210ManifestTests"]
    R.need(len(classes) == 1, "FIXED210_EXACT_CLASS")
    names = sorted(node.name for node in classes[0].body
                   if isinstance(node, ast.FunctionDef) and node.name.startswith("test"))
    R.need(len(names) == 48 and all(name.startswith("test%02d_" % n)
           for n, name in enumerate(names, 1)), "FIXED210_EXACT_48_METHOD_DOMAIN")
    expected_ids = ["__main__.Fixed210ManifestTests." + name for name in names]
    helper_path = "tools/audit_fixed210_manifests.py"
    helper_raw = R.read_path(str(source_root / helper_path), MAX_RECORD, True)
    R.match(helper_raw, config["source_pins"][helper_path], "FIXED210_WHOLE_HELPER_SOURCE")
    domains = {}
    for node in ast.parse(helper_raw.decode("utf-8")).body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id in ("EXPECTED", "LOCAL")):
            value = node.value
            R.need(node.targets[0].id not in domains and isinstance(value, ast.Call)
                   and isinstance(value.func, ast.Attribute)
                   and isinstance(value.func.value, ast.Name) and value.func.value.id == "json"
                   and value.func.attr == "loads" and len(value.args) == 1
                   and not value.keywords, "FIXED210_LITERAL_INPUT_DOMAIN")
            domains[node.targets[0].id] = json.loads(ast.literal_eval(value.args[0]))
    R.need(set(domains) == {"EXPECTED", "LOCAL"} and len(domains["EXPECTED"]) == 37
           and len(domains["LOCAL"]) == 10, "FIXED210_37_PLUS_10")
    inputs = {row["canonical_path"]: row["identity"]
              for group in domains.values() for row in group.values()}
    R.need(len(inputs) == 47 and sum(R.valid_pin(pin)["bytes"] for pin in inputs.values())
           == 21461913, "FIXED210_COMPLETE_ORIGINAL_BYTE_DOMAIN")
    for path, identity in inputs.items():
        R.need(R.encoded(config["source_pins"].get(path)) == R.encoded(identity),
               "FIXED210_INPUT_CONFIG_JOIN")
        R.match(R.read_path(str(source_root / path), MAX_RECORD, True),
                identity, "FIXED210_COMPLETE_CURRENT_PAYLOAD")
    raw = R.read_beneath(root, "fixed210-48.json", MAX_RECORD, True)
    report = R.parsed(raw)
    R.need(set(report) == {"schema", "status", "tests_expected", "tests_run", "methods",
           "expected_ids", "started_ids", "passed_ids", "failures", "errors", "skipped",
           "expected_failures", "unexpected_successes", "whole_original_bodies", "whole_original_bytes",
           "automatic_bodies", "automatic_original_roles", "nonautomatic_selection_bodies",
           "local_dependencies", "literal_prior_methods", "native_execution",
           "external_payload_acquisition", "current_authority"}, "FIXED210_REPORT_FIELD_DOMAIN")
    R.need(report["schema"] == "p196.fixed210-manifest-tests.v1"
           and report["status"] == "PASS" and type(report["tests_expected"]) is int
           and type(report["tests_run"]) is int
           and report["tests_expected"] == report["tests_run"] == 48
           and report["methods"] == names
           and report["expected_ids"] == report["started_ids"] == report["passed_ids"] == expected_ids,
           "FIXED210_ALL_48_ACTUAL_CASES")
    for key in ("failures", "errors", "skipped", "expected_failures", "unexpected_successes"):
        R.need(report[key] == [] and type(report[key]) is list, "FIXED210_ZERO_EXCEPTION_" + key)
    for key, value in (("whole_original_bodies", 47), ("whole_original_bytes", 21461913),
                       ("automatic_bodies", 37), ("automatic_original_roles", 40),
                       ("nonautomatic_selection_bodies", 18), ("local_dependencies", 10),
                       ("literal_prior_methods", 266)):
        R.need(type(report[key]) is int and report[key] == value, "FIXED210_EXACT_" + key)
    R.need(report["native_execution"] is False and report["external_payload_acquisition"] is False
           and report["current_authority"] is None, "FIXED210_NO_AUTHORITY_OR_NATIVE_CREDIT")
    phase = commands[4]
    R.need(phase["label"] == "005-fixed210-historical-manifest-48-cases"
           and set(phase.get("streams", {})) == {"stdout", "stderr"}
           and phase.get("limits", {}).get("stream_bytes_combined") == MAX_STREAM
           and sum(R.valid_pin(value["identity"])["bytes"] for value in phase["streams"].values())
               == phase.get("captured_bytes") <= MAX_STREAM, "FIXED210_COMPLETE_STREAM_DOMAIN")
    stdout = None
    for name in ("stdout", "stderr"):
        relative = "phases/" + phase["label"] + "." + name
        descriptor = phase["streams"][name]
        R.need(descriptor.get("path") == str(root / relative), "FIXED210_STREAM_PATH")
        stream = R.read_beneath(root, relative, MAX_STREAM, True)
        R.match(stream, descriptor["identity"], "FIXED210_COMPLETE_STREAM_IDENTITY")
        if name == "stdout":
            stdout = stream
    marker_prefix = "FIXED210_ACTUAL_CASES "
    markers = [line[len(marker_prefix):] for line in stdout.decode("utf-8").splitlines()
               if line.startswith(marker_prefix)]
    R.need(len(markers) == 1 and R.encoded(json.loads(markers[0])) == R.encoded(report),
           "FIXED210_WHOLE_MARKER_REPORT_JOIN")
    receipt = {"diagnostic": "FIXED210_ACTUAL48", "count": 48, "case_ids": expected_ids,
               "report": R.pin(raw), "complete_original_inputs": 47, "original_bytes": 21461913,
               "test_source": config["source_pins"][test_path], "helper": config["source_pins"][helper_path],
               "current_origin_selection": None, "native_acceptance": None}
    encoded = R.encoded(receipt)
    R.need(len(encoded) <= 32768, "FIXED210_BOUNDED_COMPLETE_CASE_PRINT")
    sys.stdout.buffer.write(b"FIXED210_ACTUAL48 " + encoded)
    return {"count": 48, "report": R.pin(raw), "complete_original_inputs": 47,
            "current_origin_selection": None, "native_acceptance": None}

fixed210 = read_fixed210_report()


report_raw = R.read_beneath(root,"fixed210-48.json",MAX_RECORD,True)
capture("fixed210-48.json",report_raw)
closure = {"schema":"p196.fixed210.separate-preflight.closed.v1",
           "status":"PASS_ACTUAL_48_AND_UNCHANGED_SOURCE_TREE",
           "target":config["target"],"Root_input":R.pin(root_raw),"configuration":R.pin(config_raw),
           "collector":R.pin(plain(Path(__file__).resolve(strict=True))),
           "result":R.pin(raw_result),"report":fixed210,"phases":10,"files":files,
           "prior_266_execution":False,"seven_command_inspection":False,"full39_execution":False,
           "current_capacity_selection":None,"current_origin_selection":None,
           "current_format_selection":None,"native_acceptance":None,"main_publication":False,
           "qualification":"All listed bytes were read by this exact CI collector. Only explicitly exported small bodies are directly available in its log; complete large streams remain in the artifact."}
closure_raw = R.encoded(closure)
R.write_new(root/"preflight-closure.json",closure_raw)
capture("preflight-closure.json",closure_raw)
print("P196_PREFLIGHT_CLOSED "+json.dumps({"status":closure["status"],"target":closure["target"],
      "phases":10,"actual_cases":48,"closure":R.pin(closure_raw),
      "native_acceptance":None,"main_publication":False},sort_keys=True))
