#!/usr/bin/env python3
"""Exact54-source Common06 proof-local check; no whole-repository authority."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import re

COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}
SELECTION_PIN = {"bytes":41612,"sha256":"e00943ce7c4a24e035613c28a74cb916903b0371beb6fb4e042ecdb8f6a5e65f","git_blob":"65142f94b755df10a9159242efa6f132f324278b"}
PACKAGE = Path(__file__).resolve().parent

def whole(path, expected):
    raw = Path(path).read_bytes()
    identity = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity != expected:
        raise ValueError("Exact Common06 source control: "+str(path))
    return raw

raw = whole(PACKAGE/"public_common.py", COMMON_PIN)
spec = importlib.util.spec_from_file_location("common06_common",PACKAGE/"public_common.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
EXPECTED = C.strict(whole(PACKAGE/"common06_selection.json",SELECTION_PIN))
ROOT_FIELDS = {
    "schema","selection_status","issuer","repository","branch","selection","source",
    "expected_source_parents","source_actual","source_adoption","source_review",
    "source_correspondence","source_checker_result","independent_source_review",
    "ci_parent","ci_basis","expected_ci_parents","expected_run_number","expected_attempt",
    "workflow_name","issued_at","expires","resource_policy","historical_endpoint_requests",
    "historical_object_reuse","inherited_replay_credit","failed_common06_product_reuse",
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
    return list(selection["target_modules"])

def dependency_modules(selection):
    return [m for m in selection["topological_order"] if m not in selection["target_modules"]]

def validate_selection(selection):
    C.need(selection == EXPECTED,"Whole fixed two-proof selection")
    C.need(selection["schema"]=="p196.common06.fresh-native-selection.v1"
           and selection["counts"]=={"modules":54,"changed_modules":2,"unchanged_dependencies":52,"public_queries":23,"original_queries":3}
           and all(type(v) is int for v in selection["counts"].values()),"Exact typed54-module domain")
    rows=sources(selection)
    C.need(len(rows)==54 and len(selection["modules"])==54 and selection["external_modules"]==["Lean","Std"],
           "Only the exact54 project modules and official Lean/Std")
    visited=set()
    for module in selection["topological_order"]:
        row=rows[module]
        C.need(C.MODULE.fullmatch(module) is not None
               and row["path"]=="lean/"+module.replace(".","/")+".lean"
               and pin(row["source"]) and len(row["imports"])==len(set(row["imports"])),"Exact source/module/import tuple")
        C.need(set(row["imports"])-set(selection["external_modules"]) <= visited,"All suppliers precede their consumer")
        visited.add(module)
    C.need(visited==set(rows) and len(selection["topological_order"])==54,"Exact acyclic complete closure")
    targets=selection["target_modules"]
    C.need(len(targets)==2 and len(set(targets))==2 and set(targets)<=set(rows),"Both exact repaired roots")
    names=[];queries=[]
    for module in targets:
        row=rows[module]
        C.need(pin(row["source_before"]) and row["source_before"]["bytes"]+15==row["source"]["bytes"],
               "Exact original and15-byte proof insertion identities")
        C.need(len(row["public_headers"])==len(row["public_declarations"]),"Every written public header queried")
        names+=row["public_declarations"];queries+=row["original_queries"]
    C.need(len(names)==len(set(names))==23 and len(queries)==3,"Complete23 public names and three original queries")
    C.need(selection["historical_endpoint_requests"]==selection["historical_object_reuse"]==
           selection["inherited_replay_credit"]==0 and selection["failed_common06_product_reuse"] is False
           and selection["Root_acceptance"] is None and selection["full_current_native_acceptance"] is False,
           "No failed or historical object/replay authority")
    return rows

def validate_binding(binding,selection):
    validate_selection(selection)
    C.need(type(binding) is dict and set(binding)==ROOT_FIELDS,"Exact external Common06 Root field domain")
    C.need(binding["schema"]=="p196.common06.Root-binding.v1"
           and binding["selection_status"]=="ROOT_SELECTED_FRESH_COMMON06_PROOF_CHECK"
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
           "Only the exact isolated two-proof source and its sole parent")
    C.need(binding["source_actual"]==selection["actual_source_receipt"]
           and binding["source_review"]==selection["actual_source_review"],"Exact actual repair and Root source review")
    for name in ("source_actual","source_adoption","source_review","ci_basis","native_gate_review","gate_input","workflow_counter_observation"):
        C.need(pin(binding[name]),"Whole external current evidence: "+name)
    C.need(binding["source_correspondence"]==selection["source_pair"]
           and binding["source_checker_result"]==selection["source_checker_result"]
           and binding["independent_source_review"]==selection["independent_review"],
           "Exact complete proof inverse and separate source reviews")
    C.need(binding["workflow_name"]=="Common06 two-proof native check"
           and type(binding["expected_run_number"]) is int and binding["expected_run_number"]>0
           and type(binding["expected_attempt"]) is int and binding["expected_attempt"]==1,
           "Observed exact new workflow counter and attempt")
    C.need(binding["resource_policy"]==selection["resource_policy"],"Unchanged native process limits")
    for name in ("historical_endpoint_requests","historical_object_reuse","inherited_replay_credit"):
        C.need(type(binding[name]) is int and binding[name]==0,"Strict zero counter: "+name)
    C.need(binding["failed_common06_product_reuse"] is False and binding["private_restore"] is False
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
    rows=sources(selection);expected=b""
    for row in sorted((rows[m] for m in selection["target_modules"]),key=lambda r:r["path"]):
        before,after=row["source_before"],row["source"]
        expected+=(":100644 100644 "+before["git_blob"]+" "+after["git_blob"]+" M\0"+row["path"]+"\0").encode("utf-8")
    C.need(delta==expected,"Exact two-M proof-local source transition, no unrelated changes")
    return True

def validate_headers(body,selection,module):
    C.need(module in selection["target_modules"],"Only the two exact repaired modules")
    row=sources(selection)[module]
    starts=list(re.finditer(r"^(def|theorem) ([A-Za-z0-9_]+)\b",body,re.M))
    C.need([(m.group(1),m.group(2)) for m in starts]==
           [(r["kind"],r["name"]) for r in row["public_headers"]],"Exact written declaration domain")
    observed=[]
    for index,(match,expected) in enumerate(zip(starts,row["public_headers"])):
        end=starts[index+1].start() if index+1<len(starts) else len(body)
        section=body[match.start():end]
        delimiter=":= by" if match.group(1)=="theorem" else ":="
        C.need(delimiter in section,"Complete exact declaration header delimiter")
        header=section.split(delimiter,1)[0]+delimiter
        observed.append({"kind":match.group(1),"name":match.group(2),"header":header})
    C.need(observed==row["public_headers"],"Every complete written public declaration header literal")
    queries=[line for line in body.splitlines() if line.startswith("#print axioms ")]
    C.need(queries==row["original_queries"],"Every original query remains literal")
    C.need(C.pin(body.encode())==row["source"],"Whole selected corrected module")
    return observed

def accept_calls(compilation,replays,objects,selection,runtime):
    rows=sources(selection)
    C.need(len(compilation)==54 and len({r["metadata"]["compilation_module"] for r in compilation})==54
           and set(objects)==set(replays)==set(rows),"Complete fresh54-object evidence domain")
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
    return {"fresh_compiled":54,"fresh_official_replays":54,"changed_modules":2,
            "existing_dependency_modules":52,"inherited_replay_credit":0}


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
    C.need(actual=={r["path"] for r in selection["modules"]},"Only the54 selected project source files")
    graph={}
    for row in selection["modules"]:
        body=(root/row["path"]).read_text("utf-8")
        C.need(lexical.imports(body)==row["imports"],"Complete current source imports")
        graph[row["module"]]=[m for m in row["imports"] if m not in selection["external_modules"]]
    C.need((root/"lean/lean-toolchain").read_text().strip()==selection["toolchain"]
           and C.strict((root/"lean/lake-manifest.json").read_bytes())["packages"]==[],
           "Literal official toolchain without external project packages")
    for module in selection["target_modules"]:
        validate_headers((root/sources(selection)[module]["path"]).read_text("utf-8"),selection,module)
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

def replay_phase_bundle(root,phases,selection):
    """Losslessly group all54 already-validated replay phases within the original4MiB file cap."""
    import base64
    root=Path(root)
    rows=[row for row in phases if row["name"].startswith("fresh-replay-")]
    C.need(len(rows)==54 and [r["name"] for r in rows]==["fresh-replay-%02d"%i for i in range(54)],
           "All54 exact ordered official replay phases")
    files={};raw_bytes=0
    for row in rows:
        name=row["receipt"]
        C.need(re.fullmatch(r"phases/[0-9]{3,6}-fresh-replay-[0-9]{2}/receipt\.json",name) is not None,
               "Exact replay phase relative receipt path")
        path=root/name;C.match(path,row["identity"],1048576)
        receipt_raw=path.read_bytes();C.need(C.pin(receipt_raw)==row["identity"],"Stable complete replay receipt")
        receipt=C.strict(receipt_raw);verify_phase_streams(path.parent,receipt)
        selected=[(name,row["identity"])]
        for stream in ("stdout","stderr"):
            identity={k:receipt["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            selected.append((name.rsplit("/",1)[0]+"/"+stream+".log",identity))
        for relative,identity in selected:
            C.need(relative not in files and pin(identity) and identity["bytes"]<=4194304,
                   "Distinct bounded whole replay file before accumulation")
            raw_bytes+=identity["bytes"]
            C.need(raw_bytes<=4194304,"Bounded complete raw replay bundle")
            C.match(root/relative,identity,4194304);raw=(root/relative).read_bytes()
            C.need(C.pin(raw)==identity,"Complete original replay bytes")
            files[relative]={"identity":identity,"base64":base64.b64encode(raw).decode("ascii")}
    value={"schema":"p196.common06.complete-replay-phase-bundle.v1","modules":selection["topological_order"],
           "phases":rows,"files":files,"file_count":len(files),"whole_original_bytes":raw_bytes,
           "encoding":"base64","original_file_cap":4194304,"native_acceptance":False}
    C.need(len(files)==162 and len(C.encoded(value))<=4194304,"Complete54x3 replay files fit original4MiB export-file bound")
    return value
