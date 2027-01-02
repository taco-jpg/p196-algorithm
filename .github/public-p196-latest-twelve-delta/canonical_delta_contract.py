#!/usr/bin/env python3
"""Fresh 12-module addition and its 1 current source dependencies only."""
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

COUNTS={'closure_modules': 13, 'dependency_modules': 1, 'new_lean_leaves': 8484, 'new_modules': 12, 'new_native_inputs': 8494, 'new_registry_fragments': 699, 'new_registry_projects': 5, 'old_lean_leaves': 8467, 'old_modules': 7768, 'old_native_inputs': 8477, 'old_registry_fragments': 694, 'original_axiom_queries': 51, 'physical_additions': 17, 'public_declarations': 288}
EXTERNALS={'Std'}
RESOURCE_POLICY={"address_space_bytes":8589934592,"cpu_seconds_per_native_call":1200,"wall_seconds_per_native_call":1200,"stack_bytes":67108864,"lean_threads":1,"replay_jobs":1,"replay_batch_size":1,"replay_chunk_size":1,"inherited_replay_keys":0,"job_wall_seconds":20880,"setup_wall_seconds":900,"verifier_wall_seconds":18480}
OBJECT_BOUNDS={"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736}
FIXED_INPUTS={"tools/verify.py":{"bytes":32413,"git_blob":"6c525c2261e20f137f513872d695d0040adf7200","sha256":"c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c"},"tools/lean_source.py":{"bytes":2359,"git_blob":"e5be91155c1263d12742047dee17bfc1a831b411","sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"},"tools/registry_fragments.py":{"bytes":3107,"git_blob":"cd0b524a26a276719bf060535b98af0982169029","sha256":"16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"},"lean/lean-toolchain":{"bytes":25,"sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea","git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74"},"lean/lakefile.toml":{"bytes":105,"sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647","git_blob":"c042d94099d3a864983ba27e588b25363f244414"},"lean/lake-manifest.json":{"bytes":110,"sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331","git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e"},"AGENTS.md":{"bytes":6353,"git_blob":"e592eaaa39c430cc2a705f5cf823cef16bd6695c","sha256":"26680a668613b6a950a02eabe8311a259dd861655e57ae261afde6c9eb050f73"},".gitattributes":{"bytes":390,"git_blob":"f5bbd814e78f0b5b1a056a7f1dcbda6b0a670b63","sha256":"14173dda5d00ac20f071d80d0a57c49d0cf4cfa940f194f497142dd118982623"},"reproduction/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/ImportedAudit.lean":{"bytes":3622,"git_blob":"4788923898e26d131e631844cb5717aeb750710a","sha256":"b3516acc29bb14aeea14c2566af2eab19f26fbc7e3037502f30a335aa644b798"},"reproduction/digit-carry/carry-profiles/one-low-two-back-boundary/ImportedAudit.lean":{"bytes":7078,"git_blob":"bc4686317db58b3802ab00761f16a46c8464cadb","sha256":"a541a57420bdfdda620543f261817b40cc4379eef909075f4e1ec3c9129c14ad"},"reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean":{"bytes":2160,"git_blob":"c126d9bf80fb9d2a39ebe2ae3f42a9369eb77237","sha256":"0e98743d506727bd78e94d2ab759f9d6b5baa082e99d80f07e2e0ea08b9fdb82"},"reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/fourteen-support/ImportedAudit.lean":{"bytes":5883,"git_blob":"0c1d77b0fddc7e5aef7ae2f4cfe0578688962c68","sha256":"d1ab25e998c6de014aa346b32ab44900d201a9e5f87e8cc4cc4e578311d05b6b"},"reproduction/orbit196/nongrowth-windows/outer-eleven/eight-seventeen/twelve-support/ImportedAudit.lean":{"bytes":4591,"git_blob":"7f942f39c0383fc3292b2deb15013e042dbde59f","sha256":"baca84416ef6a73d3382066f153ca093c0489bee664d57aa659604ccc8c4322d"}}
BASELINE={'commit': 'd6cea64d6f3f466234c2236de95b4c7b6167c208', 'tree': 'a5e1d50b59e1aece0b5e94ce84d51c82a350f16f', 'lean_tree': '2247c1bac936b3eceddfad0e57bf1cc12710bdce', 'files': 146904}
PROJECTION={'tree': '34061c692506907f1d88740b7062bf90a50e9d8e', 'lean_tree': '34d4ced76e7938799f1e94a9c9e3768a7a507a96', 'files': 146984}
TARGET={'commit': '93c5555ae92525d158e72c7896157c6dc6c7f19b', 'files': 146984, 'lean_tree': '34d4ced76e7938799f1e94a9c9e3768a7a507a96', 'tree': '34061c692506907f1d88740b7062bf90a50e9d8e'}
PHYSICAL_ACTUAL={'bytes': 143581, 'git_blob': '2a4e6b48c2d900217d62fbcfbeec42e659f9b96c', 'sha256': '3e07c58ec9b4f1544a35fcdc299351985e1d67678c3386e6163a95dbfe440c9e'}
SOURCE_ADOPTION={'bytes': 143581, 'git_blob': '2a4e6b48c2d900217d62fbcfbeec42e659f9b96c', 'sha256': '3e07c58ec9b4f1544a35fcdc299351985e1d67678c3386e6163a95dbfe440c9e'}

BASELINE_INPUT_PIN={'bytes': 2514400, 'git_blob': 'e584f0ff9f761211cf2c92c87c0913c1d318d6cd', 'sha256': '1c7629173132e4dcfb163c76b9ca92bf6db00c2accb01f27c4c12d3f4ca5b45d'}

SOURCE_PARENT={'commit': '1d484d6d417a324c2d348e50e4a1f93a6008832c', 'files': 146967, 'lean_tree': '2247c1bac936b3eceddfad0e57bf1cc12710bdce', 'tree': '8ec939f1b56cd0c9a7b0376d20cb54f9aa79c600'}
SOURCE_BRIDGE_ACTUAL={'bytes': 1954382, 'git_blob': '1e63eaff6905db147cf8bda21fa7991321d86b33', 'sha256': '09a8a2fa71882945319d225675eb3340ad45076addd3b6bd6bc9f20b0ea98948'}
SOURCE_PARENT_PARENTS=['d6cea64d6f3f466234c2236de95b4c7b6167c208', '9522ae77220675298c716b57aa6d9b3fd294fced']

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
    C.need(selection["schema"]=="p196.public-latest-twelve-delta.selection.v1"
           and selection["counts"]==COUNTS
           and all(type(v) is int for v in selection["counts"].values()),"Exact typed 12/1/13 source domain")
    C.need(selection["external_modules"]==sorted(EXTERNALS)
           and selection["resource_policy"]==RESOURCE_POLICY and selection["object_bounds"]==OBJECT_BOUNDS
           and selection["fixed_native_inputs"]==FIXED_INPUTS
           and selection["baseline"]==BASELINE and selection["target_projection"]==PROJECTION
           and selection["actual_source"]==TARGET and selection["physical_actual"]==PHYSICAL_ACTUAL
           and selection["Root_source_adoption"]==SOURCE_ADOPTION,
           "Exact source boundary, official inputs and unchanged resource policy")
    C.need(selection["preserved_literal_audit_paths"]==sorted(n for n in FIXED_INPUTS if n.startswith("reproduction/"))
           and len(selection["preserved_literal_audit_paths"])==5,
           "All five old audit sources remain input-bound with no delta execution credit")
    C.need(selection["baseline_lean_tree"]==BASELINE["lean_tree"]
           and selection["target_lean_tree"]==TARGET["lean_tree"],
           "Exact accepted source projection")
    C.need(selection["private_restore"] is False and selection["production_ledger_composition"] is False
           and selection["baseline7768_controls_changed"] is False
           and type(selection["original_Actions_endpoint_requests"]) is int
           and selection["original_Actions_endpoint_requests"]==0,"Public additive scope only")
    C.need(len(selection["new_sources"])==12 and len(selection["current_dependencies"])==1,
           "Complete new and existing dependency source lists")
    C.need(pin(selection["baseline_native_inventory"]) and selection["baseline_native_inventory"]==BASELINE_INPUT_PIN,
           "Whole exact source104 native inventory binding")
    C.need(selection["source_parent"]==SOURCE_PARENT and selection["source_bridge_actual"]==SOURCE_BRIDGE_ACTUAL
           and selection["source_parent_parents"]==SOURCE_PARENT_PARENTS,
           "Exact native-identical historical-addition parent bridge")
    rows=sources(selection)
    C.need(len(rows)==13 and len(new_modules(selection))==len(set(new_modules(selection)))==12
           and set(new_modules(selection)).isdisjoint(dependency_modules(selection)),"Distinct exact source owners")
    for module,row in rows.items():
        C.need(isinstance(module,str) and C.MODULE.fullmatch(module)
               and row["path"]=="lean/"+module.replace(".","/")+".lean"
               and path(row["path"]) and pin(row["source"]),"Exact module/path/source identity")
        C.need(isinstance(row["imports"],list) and all(isinstance(x,str) for x in row["imports"])
               and all(x in EXTERNALS or x in rows for x in row["imports"]),"Complete source-specific dependency closure")
    order=selection["topological_order"]
    C.need(isinstance(order,list) and len(order)==13 and set(order)==set(rows),"Complete topological order")
    visited=set()
    for module in order:
        C.need(set(rows[module]["imports"])-EXTERNALS<=visited,"Every supplier precedes its dependent")
        visited.add(module)
    declarations=[n for row in selection["new_sources"] for n in row["public_declarations"]]
    C.need(len(declarations)==len(set(declarations))==288
           and all(isinstance(n,str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+",n)
                   for n in declarations),"Exact 288 explicit public declarations")
    C.need(len(selection["registry"])==5 and len({r["project"] for r in selection["registry"]})==5,
           "Five exact complete registry additions")
    owner={name:row["module"] for row in selection["new_sources"] for name in row["public_declarations"]}
    C.need(selection["public_query_owners"]==owner,"Exact public declaration owners")
    original=[name for row in selection["new_sources"] for name in row["original_axiom_queries"]]
    C.need(len(original)==len(set(original))==51
           and all(set(row["original_axiom_queries"])<=set(row["public_declarations"])
                   for row in selection["new_sources"]),"All51 original queries preserved within288 public names")
    endpoints=[];covered=set()
    for row in selection["registry"]:
        C.need(path(row["path"]) and row["path"].startswith("lean/registry.d/")
               and row["path"].endswith(".json") and pin(row["identity"])
               and isinstance(row["contract"],dict),"Exact complete new registry fragment")
        contract=row["contract"];endpoints.extend(contract["endpoints"])
        covered.update(contract["modules"])
        C.need(set(contract["modules"])<=set(rows)
               and set(contract["roots"])<=set(new_modules(selection))
               and set(contract["endpoints"])<=set(owner)
               and all(owner[name] in contract["modules"] for name in contract["endpoints"]),
               "Source-owned public endpoints and exact closed-scope project roots")
    C.need(len(endpoints)==len(set(endpoints))==288 and set(endpoints)==set(declarations)
           and covered==set(rows),"Complete five-project/public-source/dependency correspondence")
    operations=selection["operations"]
    C.need(len(operations)==17 and len({r["path"] for r in operations})==17,"Exact 17 additive operations")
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
    fields={"schema","selection_status","repository","selection","baseline","target",
            "Root_source_adoption","physical_actual","source_review","issuer",
            "expected_ci_parents","expected_source_parents","expected_run_number","expected_attempt",
            "workflow_name","ci_parent","ci_tree","ci_files","private_restore","remote_ref_writes",
            "original_Actions_endpoint_requests","whole_repository_native_acceptance"}
    C.need(isinstance(binding,dict) and set(binding)==fields,"Exact public Root binding fields")
    C.need(binding["schema"]=="p196.public-latest-twelve-delta.binding.v1"
           and binding["selection_status"]=="ROOT_SELECTED_PUBLIC_LATEST_TWELVE_DELTA"
           and binding["issuer"]=="Root"
           and binding["repository"]=="taco-jpg/p196-algorithm"
           and all(pin(binding[k]) for k in ("selection","Root_source_adoption","physical_actual","source_review")),
           "Actual Root source, physical and independent source-review evidence required")
    for key in ("baseline","target"):
        row=binding[key]
        C.need(isinstance(row,dict) and set(row)=={"commit","tree","lean_tree","files"}
               and all(isinstance(row[k],str) and re.fullmatch("[0-9a-f]{40}",row[k])
                       for k in ("commit","tree","lean_tree"))
               and type(row["files"]) is int and row["files"]>0,"Typed exact actual snapshot")
    C.need(binding["baseline"]==BASELINE
           and binding["target"]==TARGET
           and binding["physical_actual"]==PHYSICAL_ACTUAL and binding["Root_source_adoption"]==SOURCE_ADOPTION
           and binding["target"]["files"]==SOURCE_PARENT["files"]+17
           and binding["baseline"]["commit"]!=binding["target"]["commit"],
           "Only the exact reviewed 17-addition source projection")
    for key in ("expected_ci_parents","expected_source_parents"):
        parents=binding[key]
        C.need(type(parents) is list and 1<=len(parents)<=2 and len(set(parents))==len(parents)
               and all(type(p) is str and re.fullmatch("[0-9a-f]{40}",p) for p in parents),
               "Explicit exact ordered native commit parents")
    C.need(all(type(binding[key]) is str and re.fullmatch("[0-9a-f]{40}",binding[key])
               for key in ("ci_parent","ci_tree"))
           and type(binding["ci_files"]) is int and binding["ci_files"]>0,
           "Exact complete current CI beforeimage descriptor")
    C.need(binding["expected_source_parents"]==[SOURCE_PARENT["commit"]]
           and binding["expected_ci_parents"]==[binding["ci_parent"],binding["target"]["commit"]],
           "Exact predecessor and separately selected verification lineage")
    C.need(type(binding["expected_run_number"]) is int and binding["expected_run_number"]>0
           and type(binding["expected_attempt"]) is int and binding["expected_attempt"]==1
           and binding["workflow_name"]=="Fresh latest twelve canonical additions",
           "One explicitly selected fresh workflow execution")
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
    C.need(len(before)==8477 and len(after)==8494,"Complete old/new native input inventories")
    expected=dict(before)
    for operation in selection["operations"]:
        C.need(operation["path"] not in expected,"No existing native file may be overwritten")
        expected[operation["path"]]=operation["after"]
    C.need(after==expected,"All 7768 old source identities and all old native leaves remain literal")
    return {"old_native_inputs":len(before),"new_native_inputs":len(after),
            "additions":17,"modifications":0,"deletions":0,"old_modules":7768}

def check_baseline_files(files,before,selection):
    C.need(type(files) is dict and type(before) is dict and len(before)==8477
           and set(before)<=set(files),"Complete retained baseline native-file domain")
    retained={name:files[name] for name in before}
    C.need(C.pin(C.encoded(retained))==BASELINE_INPUT_PIN==selection["baseline_native_inventory"],
           "Every8477 retained baseline mode and complete content identity remains exact")
    return {"files":8477,"modules":7768,"identity":BASELINE_INPUT_PIN}

def check_graph(state,selection):
    rows=validate_selection(selection);graph=state["graph"]
    C.need(set(graph)==set(state["modules_sha256"]) and len(graph)==7780,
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
    C.need(wanted==set(rows),"Exact 13-source transitive dependency closure")
    for module,row in rows.items():
        C.need(state["files"][row["path"]]=={"mode":"100644","identity":row["source"]}
               and graph[module]==sorted(set(row["imports"])-EXTERNALS),"Current selected source and direct imports")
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
           "Only the12 additions and all five exact new projects selected")
    C.need(report["verification_script_sha256"]==selection["fixed_native_inputs"]["tools/verify.py"]["sha256"]
           and report["verification_support_sha256"]=={
               n:selection["fixed_native_inputs"]["tools/"+n]["sha256"]
               for n in ("lean_source.py","registry_fragments.py")},"Literal verifier and support controls")
    phases=report["phases"]
    C.need(set(phases)=={"rules","build","kernel_replay","axioms"}
           and all(phases[k]["status"]=="passed" for k in phases),"Every current verifier phase passed")
    C.need(type(phases["build"]["returncode"]) is int and phases["build"]["returncode"]==0
           and type(phases["build"]["selected_module_count"]) is int
           and phases["build"]["selected_module_count"]==12,"Exact selected build result")
    replay=phases["kernel_replay"]
    C.need(all(type(replay[k]) is int for k in ("module_count","batch_size","accepted_unchanged_count",
                                              "requested_replay_count","incomplete_count"))
           and replay["module_count"]==replay["requested_replay_count"]==12
           and replay["batch_size"]==1 and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
           and replay["errors"]==[] and set(replay["accepted_module_keys"])==set(new_modules(selection))
           and all(re.fullmatch("[0-9a-f]{64}",v) for v in replay["accepted_module_keys"].values()),
           "All 12 current objects replayed freshly without inherited keys")
    C.need(type(phases["axioms"]["endpoint_entries_checked"]) is int
           and phases["axioms"]["endpoint_entries_checked"]==288 and phases["axioms"]["errors"]==[],
           "Complete 288-entry registry axiom audit")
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
    C.need(len(compilation)==13 and len({r["metadata"]["compilation_module"] for r in compilation})==13
           and set(objects)==set(replays)==set(rows),"Complete fresh 13-object evidence domain")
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
    return {"fresh_compiled":13,"fresh_official_replays":13,"new_modules":12,
            "existing_dependency_modules":1,"inherited_replay_credit":0}

def type_audit(row):
    names=row["public_declarations"]
    C.need(C.MODULE.fullmatch(row["module"]) and len(names)==len(set(names)),"Exact public type query domain")
    header=("import "+row["module"]+"\nset_option pp.all true\nset_option pp.universes true\n"
            "set_option format.width 1000000\n")
    return (header+"".join("#check @"+name+"\n#print axioms "+name+"\n" for name in names)).encode("utf-8")
