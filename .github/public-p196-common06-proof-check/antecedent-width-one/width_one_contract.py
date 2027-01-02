#!/usr/bin/env python3
"""Exact five-source WidthOne proof-script check; no whole-repository authority."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import re

COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}
SELECTION_PIN = {"bytes":9667,"sha256":"dbf2b541d7298bc6584205995445e23c0e0929f945d890335a0d9d99eca73b2d","git_blob":"5f5ce32f2f6a06611d8aa9f93bcd67bccbc5a69c"}
PACKAGE = Path(__file__).resolve().parent

def whole(path, expected):
    raw = Path(path).read_bytes()
    identity = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity != expected:
        raise ValueError("Exact WidthOne source control: "+str(path))
    return raw

raw = whole(PACKAGE/"public_common.py", COMMON_PIN)
spec = importlib.util.spec_from_file_location("width_one_common",PACKAGE/"public_common.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
EXPECTED = C.strict(whole(PACKAGE/"width_one_selection.json",SELECTION_PIN))
ROOT_FIELDS = {
    "schema","selection_status","issuer","repository","branch","selection","source",
    "expected_source_parents","source_actual","source_adoption","source_review",
    "source_correspondence","source_checker_result","independent_source_review",
    "ci_parent","ci_basis","expected_ci_parents","expected_run_number","expected_attempt",
    "workflow_name","issued_at","expires","resource_policy","historical_endpoint_requests",
    "historical_object_reuse","inherited_replay_credit","failed_common04_product_reuse",
    "private_restore","remote_ref_writes","whole_repository_native_acceptance","native_gate_review","gate_input","workflow_counter_observation"
}

def pin(value):
    return (type(value) is dict and set(value)=={"bytes","sha256","git_blob"}
            and type(value["bytes"]) is int and 0 <= value["bytes"] <= 2147483648
            and type(value["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",value["sha256"]) is not None
            and type(value["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None)

def commit(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{40}",value) is not None

def sources(selection):
    return {row["module"]:row for row in selection["modules"]}

def new_modules(selection):
    return [selection["target_module"]]

def dependency_modules(selection):
    return [m for m in selection["topological_order"] if m != selection["target_module"]]

def validate_selection(selection):
    C.need(selection == EXPECTED,"Whole fixed WidthOne selection")
    C.need(selection["schema"]=="p196.width-one.fresh-native-selection.v1"
           and selection["counts"]=={"modules":5,"changed_modules":1,"unchanged_dependencies":4,"public_queries":6}
           and all(type(v) is int for v in selection["counts"].values()),"Exact typed five-module domain")
    rows=sources(selection)
    C.need(len(rows)==5 and len(selection["modules"])==5 and selection["external_modules"]==["Std"],
           "Only the complete five project modules and Std")
    visited=set()
    for module in selection["topological_order"]:
        row=rows[module]
        C.need(C.MODULE.fullmatch(module) is not None
               and row["path"]=="lean/"+module.replace(".","/")+".lean"
               and pin(row["source"]) and len(row["imports"])==len(set(row["imports"])), "Exact source/module/import tuple")
        C.need(set(row["imports"])-{"Std"} <= visited,"All suppliers precede their consumer")
        visited.add(module)
    C.need(visited==set(rows) and len(selection["topological_order"])==5,"Exact acyclic complete closure")
    target=rows[selection["target_module"]]
    C.need(target["source"]==selection["source_after"] and len(target["public_declarations"])==6
           and len(set(target["public_declarations"]))==6 and len(target["public_headers"])==6,
           "Changed proof and all six public headers")
    C.need(selection["historical_endpoint_requests"]==selection["historical_object_reuse"]==
           selection["inherited_replay_credit"]==0 and selection["failed_common04_product_reuse"] is False
           and selection["Root_acceptance"] is None and selection["full_current_native_acceptance"] is False,
           "No failed or historical object/replay authority")
    return rows

def validate_binding(binding,selection):
    validate_selection(selection)
    C.need(type(binding) is dict and set(binding)==ROOT_FIELDS,"Exact external WidthOne Root field domain")
    C.need(binding["schema"]=="p196.width-one.Root-binding.v1"
           and binding["selection_status"]=="ROOT_SELECTED_FRESH_WIDTH_ONE_PROOF_CHECK"
           and binding["issuer"]=="Root" and binding["repository"]=="taco-jpg/p196-algorithm"
           and binding["branch"]=="organization/physical-reorganization-checkpoint-35"
           and binding["selection"]==SELECTION_PIN,"Genuine separately selected narrow native authority")
    source=binding["source"]
    C.need(type(source) is dict and set(source)=={"commit","tree","lean_tree","p196_tree","files"}
           and all(commit(source[k]) for k in ("commit","tree","lean_tree","p196_tree"))
           and type(source["files"]) is int and source["files"]>0,"Exact actual canonical source tuple")
    parent=binding["ci_parent"]
    C.need(type(parent) is dict and set(parent)=={"commit","tree","files"}
           and commit(parent["commit"]) and commit(parent["tree"])
           and type(parent["files"]) is int and parent["files"]>0,"Exact current checkpoint lease")
    C.need(binding["expected_ci_parents"]==[parent["commit"],source["commit"]]
           and type(binding["expected_source_parents"]) is list
           and len(binding["expected_source_parents"])==1
           and commit(binding["expected_source_parents"][0]),"Exact separate ordered CI/source parents")
    C.need(source==selection["actual_source"] and binding["expected_source_parents"]==[selection["source_parent"]["commit"]],
           "Only the actual repaired source114 and its exact parent")
    C.need(binding["source_actual"]==selection["actual_source_receipt"]
           and binding["source_review"]==selection["actual_source_review"],"Exact actual repair and Root source review")
    for name in ("source_actual","source_adoption","source_review","ci_basis","native_gate_review","gate_input","workflow_counter_observation"):
        C.need(pin(binding[name]),"Whole external current evidence: "+name)
    C.need(binding["source_correspondence"]==selection["source_pair"]
           and binding["source_checker_result"]==selection["source_checker_result"]
           and binding["independent_source_review"]==selection["independent_review"],
           "Exact complete proof inverse and separate source reviews")
    C.need(binding["workflow_name"]=="Width-one proof-script native check"
           and type(binding["expected_run_number"]) is int and binding["expected_run_number"]>0
           and type(binding["expected_attempt"]) is int and binding["expected_attempt"]==1,
           "Observed exact new workflow counter and attempt")
    C.need(binding["resource_policy"]==selection["resource_policy"],"Unchanged native process limits")
    for name in ("historical_endpoint_requests","historical_object_reuse","inherited_replay_credit"):
        C.need(type(binding[name]) is int and binding[name]==0,"Strict zero counter: "+name)
    C.need(binding["failed_common04_product_reuse"] is False and binding["private_restore"] is False
           and binding["remote_ref_writes"] is False and binding["whole_repository_native_acceptance"] is None,
           "No historical restore or full-repository authority")
    for name in ("issued_at","expires"):
        C.need(type(binding[name]) is str and re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z",binding[name]),
               "Finite external UTC authorization")
    issued=datetime.datetime.fromisoformat(binding["issued_at"].replace("Z","+00:00")).timestamp()
    expires=datetime.datetime.fromisoformat(binding["expires"].replace("Z","+00:00")).timestamp()
    C.need(0 < expires-issued <= 604800,"Bounded external Root authorization interval")
    return issued,expires

def validate_source_transition(delta,selection,binding):
    target=sources(selection)[selection["target_module"]]
    before,after=selection["source_before"],selection["source_after"]
    expected=(":100644 100644 "+before["git_blob"]+" "+after["git_blob"]+" M\0"+
              target["path"]+"\0").encode("utf-8")
    C.need(delta==expected,"Exact one-M proof-token source transition, no unrelated changes")
    return True

def validate_headers(body,selection):
    row=sources(selection)[selection["target_module"]]
    observed=[{"name":m.group(1),"header":m.group(0)}
              for m in re.finditer(r"^theorem ([A-Za-z0-9_]+)[\s\S]*?:= by",body,re.M)]
    C.need(observed==row["public_headers"],"All six whole public theorem headers literal")
    C.need(body.count("  all_goals solve\n")==1 and "  all_goals first\n" not in body,
           "Exact closing combinator in selected proof")
    C.need(C.pin(body.encode())==selection["source_after"],"Whole selected corrected module")
    return observed

def accept_calls(compilation,replays,objects,selection,runtime):
    rows=sources(selection)
    C.need(len(compilation)==5 and len({r["metadata"]["compilation_module"] for r in compilation})==5
           and set(objects)==set(replays)==set(rows),"Complete fresh five-object evidence domain")
    for call in compilation:
        C.successful(call);m=call["metadata"];module=m["compilation_module"]
        C.need(module in rows and m["kind"]=="lean" and m["native"]==runtime["compiler_native"]
               and m["compilation_source_before"]==m["compilation_source_after"]==rows[module]["source"],
               "One successful current-source compiler invocation per closure module")
    for module,calls in replays.items():
        C.need(len(calls)==1,"Exactly one successful official replay per closure module")
        call=calls[0];C.successful(call);m=call["metadata"]
        C.need(m["kind"]=="checker" and m["original_arguments"]==[module]
               and m["native"]==runtime["checker_native"]
               and m["object_before"]==m["object_after"]==objects[module] and objects[module]["trace"] is not None,
               "Fresh official replay of the same retained object and trace")
    return {"fresh_compiled":5,"fresh_official_replays":5,"changed_modules":1,
            "existing_dependency_modules":4,"inherited_replay_credit":0}


def validate_source_files(root,selection,lexical):
    root=Path(root)
    expected={r["path"]:r["source"] for r in selection["modules"]}
    expected.update(selection["fixed_inputs"])
    files={}
    for path,identity in expected.items():
        target=root/path
        C.need(not any(p.is_symlink() for p in [target,*target.parents] if p.is_relative_to(root)),
               "No selected-source symlink")
        C.match(target,identity)
        files[path]={"mode":"100644","identity":identity}
    actual={p.relative_to(root).as_posix() for p in (root/"lean/P196").rglob("*.lean")}
    C.need(actual=={r["path"] for r in selection["modules"]},"Only the five selected project source files")
    graph={}
    for row in selection["modules"]:
        body=(root/row["path"]).read_text("utf-8")
        C.need(lexical.imports(body)==row["imports"],"Complete current source imports")
        graph[row["module"]]=[m for m in row["imports"] if m!="Std"]
    C.need((root/"lean/lean-toolchain").read_text().strip()==selection["toolchain"]
           and C.strict((root/"lean/lake-manifest.json").read_bytes())["packages"]==[],
           "Literal official toolchain without external project packages")
    validate_headers((root/sources(selection)[selection["target_module"]]["path"]).read_text("utf-8"),selection)
    return files,graph

def verify_phase_streams(directory,record):
    C.successful(record)
    total=0
    for name in ("stdout","stderr"):
        row=record["streams"][name]
        C.need(row["path"]==name+".log","Exact complete phase stream name")
        identity={key:row[key] for key in ("bytes","sha256","git_blob")}
        C.match(Path(directory)/(name+".log"),identity,67108864)
        total+=identity["bytes"]
    C.need(total<=67108864,"Original complete phase bound")
    return True

def require_empty_native_cache(repo):
    lean=Path(repo)/"lean"
    ledger=lean/".lake/kernel-replay-ok.json"
    C.need(not ledger.exists() and not ledger.is_symlink(),"No inherited project replay ledger")
    build=lean/".lake/build"
    C.need(not build.is_symlink(),"No inherited build symlink")
    if build.exists():
        C.need(build.is_dir(),"Ordinary empty native build directory")
        for path in build.rglob("*"):
            C.need(path.is_dir() and not path.is_symlink(),"No inherited project object or generated file")
    return True

def type_audit(row):
    names=row["public_declarations"]
    C.need(C.MODULE.fullmatch(row["module"]) and len(names)==len(set(names)),"Exact public type query domain")
    header=("import "+row["module"]+"\nset_option pp.all true\nset_option pp.universes true\n"
            "set_option format.width 1000000\n")
    return (header+"".join("#check @"+name+"\n#print axioms "+name+"\n" for name in names)).encode("utf-8")
