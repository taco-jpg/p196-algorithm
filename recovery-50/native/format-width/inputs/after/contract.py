#!/usr/bin/env python3
"""Exact additive native scope; no inherited replay or whole-repository acceptance."""
from pathlib import PurePosixPath
import hashlib
import importlib.util
import re

COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}

def common():
    from pathlib import Path
    path=Path(__file__).with_name("public_common.py");raw=path.read_bytes()
    observed={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if observed!=COMMON_PIN:raise ValueError("Exact unchanged public utility source")
    spec=importlib.util.spec_from_file_location("canonical_delta_common",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
C=common()

COUNTS={"old_modules":7492,"new_modules":33,"dependency_modules":19,"closure_modules":52,
        "old_lean_leaves":8182,"new_lean_leaves":8218,"old_registry_fragments":685,
        "new_registry_fragments":688,"public_declarations":266,"new_registry_projects":3,
        "physical_additions":36}

def pin(value):
    return (isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
            and type(value["bytes"]) is int and 0<=value["bytes"]<=2147483648
            and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"]) is not None
            and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None)

def leaf(value):
    return (isinstance(value,dict) and set(value)=={"mode","type","git_blob","bytes"}
            and value["mode"]=="100644" and value["type"]=="blob"
            and type(value["bytes"]) is int and 0<=value["bytes"]<=2147483648
            and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None)

def path(value):
    return (isinstance(value,str) and value and not any(c in value for c in "\0\r\n\\")
            and not value.startswith("/") and PurePosixPath(value).as_posix()==value
            and all(x not in ("",".","..") for x in value.split("/")))

def sources(selection):
    return {r["module"]:r for r in selection["new_sources"]+selection["current_dependencies"]}

def new_modules(selection):
    return sorted(r["module"] for r in selection["new_sources"])

def dependency_modules(selection):
    return sorted(r["module"] for r in selection["current_dependencies"])

def validate_selection(selection):
    C.need(selection["schema"]=="p196.public-canonical-delta.selection.v1"
           and selection["counts"]==COUNTS
           and all(type(v) is int for v in selection["counts"].values()),"Exact typed 33/19/52 source domain")
    C.need(selection["baseline_lean_tree"]=="029e3ef7c974ed364520afa92b00bc7d40877398"
           and selection["target_lean_tree"]=="7f0e508bda0238332012da699e39e904f907c354",
           "Exact accepted source projection")
    C.need(selection["private_restore"] is False and selection["production_ledger_composition"] is False
           and selection["live7492_controls_changed"] is False
           and type(selection["original_Actions_endpoint_requests"]) is int
           and selection["original_Actions_endpoint_requests"]==0,"Public additive scope only")
    C.need(len(selection["new_sources"])==33 and len(selection["current_dependencies"])==19,
           "Complete new and existing dependency source lists")
    rows=sources(selection)
    C.need(len(rows)==52 and len(new_modules(selection))==len(set(new_modules(selection)))==33
           and set(new_modules(selection)).isdisjoint(dependency_modules(selection)),"Distinct exact source owners")
    for module,row in rows.items():
        C.need(isinstance(module,str) and C.MODULE.fullmatch(module)
               and row["path"]=="lean/"+module.replace(".","/")+".lean"
               and path(row["path"]) and pin(row["source"]),"Exact module/path/source identity")
        C.need(isinstance(row["imports"],list) and all(isinstance(x,str) for x in row["imports"])
               and all(x=="Std" or x in rows for x in row["imports"]),"Complete source-specific dependency closure")
    order=selection["topological_order"]
    C.need(isinstance(order,list) and len(order)==52 and set(order)==set(rows),"Complete topological order")
    visited=set()
    for module in order:
        C.need(set(rows[module]["imports"])-{"Std"}<=visited,"Every supplier precedes its dependent")
        visited.add(module)
    declarations=[n for row in selection["new_sources"] for n in row["public_declarations"]]
    C.need(len(declarations)==len(set(declarations))==266
           and all(isinstance(n,str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+",n)
                   for n in declarations),"Exact 266 explicit public declarations")
    C.need(len(selection["registry"])==3 and len({r["project"] for r in selection["registry"]})==3,
           "Three distinct registry additions")
    endpoints=[]
    for row in selection["registry"]:
        C.need(path(row["path"]) and row["path"].startswith("lean/registry.d/")
               and row["path"].endswith(".json") and pin(row["identity"])
               and isinstance(row["contract"],dict),"Exact complete new registry fragment")
        contract=row["contract"];endpoints.extend(contract["endpoints"])
        C.need(set(contract["modules"])<=set(new_modules(selection))
               and set(contract["endpoint_modules"])==set(contract["endpoints"])
               and set(contract["endpoint_modules"].values())<=set(contract["modules"]),
               "Source-owned explicit registry endpoints")
    C.need(len(endpoints)==len(set(endpoints))==266 and set(endpoints)==set(declarations)
           and {m for r in selection["registry"] for m in r["contract"]["modules"]}==set(new_modules(selection)),
           "Complete source/registry declaration correspondence")
    operations=selection["operations"]
    C.need(len(operations)==36 and len({r["path"] for r in operations})==36,"Exact 36 additive operations")
    expected={r["path"]:r["source"] for r in selection["new_sources"]}
    expected.update({r["path"]:r["identity"] for r in selection["registry"]})
    for row in operations:
        C.need(set(row)=={"operation","path","before","after"} and row["operation"]=="A"
               and row["before"] is None and row["path"] in expected and leaf(row["after"]),
               "Only exact four-key additive leaves")
        target=expected[row["path"]]
        C.need(row["after"]=={"mode":"100644","type":"blob","git_blob":target["git_blob"],"bytes":target["bytes"]},
               "Every operation binds its complete selected file")
    return rows

def validate_binding(binding,selection):
    C.need(isinstance(binding,dict) and set(binding)=={
        "schema","selection_status","repository","selection","baseline","target",
        "Root_source_adoption","physical_actual","private_restore","remote_ref_writes",
        "original_Actions_endpoint_requests","whole_repository_native_acceptance"},
        "Exact public binding fields")
    C.need(binding["schema"]=="p196.public-canonical-delta.binding.v1"
           and binding["selection_status"]=="ROOT_SELECTED_PUBLIC_CANONICAL_DELTA"
           and binding["repository"]=="taco-jpg/p196-algorithm"
           and pin(binding["selection"]) and pin(binding["Root_source_adoption"])
           and pin(binding["physical_actual"]),"Actual Root source and physical evidence required")
    for key in ("baseline","target"):
        row=binding[key]
        C.need(isinstance(row,dict) and set(row)=={"commit","tree","lean_tree","files"}
               and all(isinstance(row[k],str) and re.fullmatch("[0-9a-f]{40}",row[k])
                       for k in ("commit","tree","lean_tree"))
               and type(row["files"]) is int and 112010<=row["files"]<=120000,"Typed finite actual snapshot")
    C.need(binding["baseline"]["lean_tree"]==selection["baseline_lean_tree"]
           and binding["target"]["lean_tree"]==selection["target_lean_tree"]
           and binding["target"]["files"]==binding["baseline"]["files"]+36
           and binding["baseline"]["commit"]!=binding["target"]["commit"],"Exact rebasable additive source boundary")
    C.need(binding["private_restore"] is False and binding["remote_ref_writes"] is False
           and type(binding["original_Actions_endpoint_requests"]) is int
           and binding["original_Actions_endpoint_requests"]==0
           and binding["whole_repository_native_acceptance"] is None,"No inherited authority or acceptance")
    return binding

def tree_rows(raw):
    C.need(type(raw) is bytes and len(raw)<=16777216,"Finite complete native Git inventory")
    rows={}
    for item in raw.split(b"\0"):
        if not item:continue
        fields,name=item.split(b"\t",1);parts=fields.decode("ascii").split()
        C.need(len(parts)==4 and parts[3].isdigit(),"Typed whole native Git leaf")
        mode,kind,blob,size=parts;name=name.decode("utf-8")
        value={"mode":mode,"type":kind,"git_blob":blob,"bytes":int(size)}
        C.need(path(name) and name not in rows and leaf(value),"Unique ordinary native path")
        rows[name]=value
    return rows

def check_transition(before,after,selection):
    C.need(len(before)==8187 and len(after)==8223,"Complete old/new native input inventories")
    expected=dict(before)
    for operation in selection["operations"]:
        C.need(operation["path"] not in expected,"No existing native file may be overwritten")
        expected[operation["path"]]=operation["after"]
    C.need(after==expected,"All 7492 old source identities and all old native leaves remain literal")
    return {"old_native_inputs":len(before),"new_native_inputs":len(after),
            "additions":36,"modifications":0,"deletions":0,"old_modules":7492}

def check_graph(state,selection):
    rows=validate_selection(selection);graph=state["graph"]
    C.need(set(graph)==set(state["modules_sha256"]) and len(graph)==7525,
           "Complete current canonical import domain")
    for module,deps in graph.items():
        C.need(isinstance(deps,list) and deps==sorted(set(deps))
               and set(deps)<=set(graph),"No missing current canonical supplier")
    new=set(new_modules(selection))
    C.need(all(not(set(deps)&new) for module,deps in graph.items() if module not in new),
           "No old module acquires an added supplier")
    wanted=set(new);pending=list(new)
    while pending:
        for dep in graph[pending.pop()]:
            if dep not in wanted:wanted.add(dep);pending.append(dep)
    C.need(wanted==set(rows),"Exact 52-source transitive dependency closure")
    for module,row in rows.items():
        C.need(state["files"][row["path"]]=={"mode":"100644","identity":row["source"]}
               and graph[module]==sorted(set(row["imports"])-{"Std"}),"Current selected source and direct imports")
    for row in selection["registry"]:
        C.need(state["files"][row["path"]]=={"mode":"100644","identity":row["identity"]}
               and state["registry"]["projects"][row["project"]]==row["contract"],"Exact current registry contract")
    return {"closure":sorted(wanted),"new":sorted(new),"dependencies":dependency_modules(selection)}

def accept_report(report,state,selection,binding):
    C.need(report["status"]=="passed" and report["mode"]=="changed"
           and report["base"]==binding["baseline"]["commit"] and report["errors"]==[]
           and report["source_commit"]==binding["target"]["commit"]
           and report["toolchain"]==selection["toolchain"],"Complete exact changed-mode verifier result")
    C.need(report["source_modules_sha256"]==state["modules_sha256"]
           and report["source_tree_sha256"]==state["source_tree_sha256"]
           and report["registry_sha256"]==state["registry_sha256"],"Full current source/registry report identity")
    C.need(report["requested_build_modules"]==new_modules(selection)
           and report["requested_audit_projects"]==sorted(r["project"] for r in selection["registry"]),
           "Only the 33 additions and their three projects selected")
    C.need(report["verification_script_sha256"]==selection["fixed_native_inputs"]["tools/verify.py"]["sha256"]
           and report["verification_support_sha256"]=={
               n:selection["fixed_native_inputs"]["tools/"+n]["sha256"]
               for n in ("lean_source.py","registry_fragments.py")},"Literal verifier and support controls")
    phases=report["phases"]
    C.need(set(phases)=={"rules","build","kernel_replay","axioms"}
           and all(phases[k]["status"]=="passed" for k in phases),"Every current verifier phase passed")
    C.need(type(phases["build"]["returncode"]) is int and phases["build"]["returncode"]==0
           and type(phases["build"]["selected_module_count"]) is int
           and phases["build"]["selected_module_count"]==33,"Exact selected build result")
    replay=phases["kernel_replay"]
    C.need(all(type(replay[k]) is int for k in ("module_count","batch_size","accepted_unchanged_count",
                                              "requested_replay_count","incomplete_count"))
           and replay["module_count"]==replay["requested_replay_count"]==33
           and replay["batch_size"]==1 and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
           and replay["errors"]==[] and set(replay["accepted_module_keys"])==set(new_modules(selection))
           and all(re.fullmatch("[0-9a-f]{64}",v) for v in replay["accepted_module_keys"].values()),
           "All 33 current objects replayed freshly without inherited keys")
    C.need(type(phases["axioms"]["endpoint_entries_checked"]) is int
           and phases["axioms"]["endpoint_entries_checked"]==266 and phases["axioms"]["errors"]==[],
           "Complete 266-entry registry axiom audit")
    C.need(set(report["endpoint_audits"])=={r["project"] for r in selection["registry"]},"Exact audited projects")
    for row in selection["registry"]:
        audit=report["endpoint_audits"][row["project"]]
        C.need(audit["requested"]==row["contract"]["endpoints"]
               and set(audit["observed_axioms"])==set(audit["requested"])
               and all(isinstance(v,list) and all(isinstance(x,str) for x in v)
                       and set(v)<=C.ALLOWED_AXIOMS for v in audit["observed_axioms"].values()),
               "Exact named public axiom records")
    return replay["accepted_module_keys"]

def accept_calls(compilation,replays,objects,selection,runtime):
    rows=sources(selection)
    C.need(len(compilation)==52 and len({r["metadata"]["compilation_module"] for r in compilation})==52
           and set(objects)==set(replays)==set(rows),"Complete fresh 52-object evidence domain")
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
               and m["object_before"]==m["object_after"]==objects[module],
               "Fresh official replay of the same retained object and trace")
    return {"fresh_compiled":52,"fresh_official_replays":52,"new_modules":33,
            "existing_dependency_modules":19,"inherited_replay_credit":0}

def type_audit(row):
    names=row["public_declarations"]
    C.need(C.MODULE.fullmatch(row["module"]) and len(names)==len(set(names)),"Exact public type query domain")
    header=("import "+row["module"]+"\nset_option pp.all true\nset_option pp.universes true\n"
            "set_option format.width 1000000\n")
    return (header+"".join("#check @"+name+"\n#print axioms "+name+"\n" for name in names)).encode("utf-8")
