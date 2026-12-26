#!/usr/bin/env python3
"""Assemble the exact six-module/full15 copy-only native proposal."""
import argparse,ast,copy,json,platform
from pathlib import Path
import build_six as B
from build_six import *
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--output",type=Path,required=True)
    out=parser.parse_args().output.absolute()
    require(not out.exists(),"Fresh construction output required");out.mkdir(parents=True)
    baseline_raw=(ROOT/"inputs/BASELINE_PROPOSAL.json").read_bytes();baseline=json.loads(baseline_raw)
    check(pin(baseline_raw)=={"bytes":8375681,"sha256":"3cd799ca4453cffe01cdff68c530db1dc07076d11bc958332258b4d4948662bc","git_blob":"e0be7bfe73ebedf459e952455788462c3851478a"},"Exact Generic3 R1 proposal")
    prior_files={n:v["content"].encode() for n,v in baseline["files"].items() if "content" in v}
    for n,raw in prior_files.items():check(pin(raw)==shape(baseline["files"][n]),"Exact baseline inline body: "+n)
    prior=json.loads(prior_files["ACCEPTED_IMPORTS.json"])
    contracts=json.loads((ROOT/"inputs/NORMALIZED_CONTRACTS.json").read_bytes())
    modules=[r["module"] for r in contracts];old_modules=prior["semantic_order"][:-1]+[FIRST]
    check(len(modules)==6 and [r["full_endpoint_count"] for r in contracts]==COUNTS,"Six fixed full15 contracts")
    check(prior["semantic_order"][-1]==E17 and len(old_modules)==5,"Semantic old5 excludes E17")
    files={}
    def add(name,raw):
        check(name not in files,"Unique current payload path: "+name);files[name]=raw
    for n in prior["evidence"]:add(n,prior_files[n])
    add("PRIOR_ACCEPTED_IMPORTS.json",prior_files["ACCEPTED_IMPORTS.json"])
    source_spec={"schema":"p196-r91-mirrored-boundary-six-source-authorities-v1",
      "status":"EXACT_CURRENT_SOURCES_AND_FULL_AUDITS_WITH_INDEPENDENT_REVIEWS",
      "module_order":modules,"endpoint_counts":COUNTS,"modules":[]}
    rows=[];origins={};authority_constants={}
    for contract in contracts:
        tag=contract["name"];name=contract["module"];stem=name.rsplit(".",1)[-1]
        packet_raw=(ROOT/"inputs/sources"/(tag+".packet.json")).read_bytes()
        review_raw=(ROOT/"inputs/reviews"/(tag+".json")).read_bytes()
        check(pin(packet_raw)==contract["packet"],"Exact source packet: "+tag)
        check(pin(review_raw)==contract["independent_review"],"Exact independent source review: "+tag)
        packet=json.loads(packet_raw);review=json.loads(review_raw)
        sf=stem+".lean.txt";af="ImportedAudit.lean.txt";mf="ENDPOINTS.json"
        source=body(packet["files"][sf]).encode();audit=body(packet["files"][af]).encode()
        metadata_raw=body(packet["files"][mf]).encode();metadata=json.loads(metadata_raw)
        check(pin(source)==contract["source"] and pin(audit)==contract["audit"],"Original source/audit: "+tag)
        check(pin(metadata_raw)==contract["metadata_pin"],"Original complete metadata: "+tag)
        pf="source-packets/"+stem+".json";rf="source-reviews/"+stem+".json"
        sf_out="sources/"+sf;af_out="audits/"+sf;mf_out="metadata/"+stem+"/ENDPOINTS.json"
        for p,raw in ((pf,packet_raw),(rf,review_raw),(sf_out,source),(af_out,audit),(mf_out,metadata_raw)):add(p,raw)
        rp=pin(review_raw);pp=pin(packet_raw)
        origin={"packet_blob":pp["git_blob"],"packet_bytes":pp["bytes"],"packet_sha256":pp["sha256"],
          "source_blob":pin(source)["git_blob"],"audit_blob":pin(audit)["git_blob"],"review_blob":rp["git_blob"],
          "review_blobs":[rp["git_blob"]],"review_bytes":rp["bytes"],"review_sha256":rp["sha256"]}
        row={k:contract[k] for k in ("module","imports","endpoints","type_examples","audit_header")}
        row.update(audit_layout="batched",audit_query_order="examples_then_queries",source_bytes=len(source),
          source_sha256=pin(source)["sha256"],audit_bytes=len(audit),audit_sha256=pin(audit)["sha256"],
          audit_path=af_out,source_origin=origin,original_source_commit=None)
        def pointer(p):return ["files",p]+([] if isinstance(packet["files"][p],str) else ["content"])
        format_={"kind":"result_field","field":"result" if "result" in review["checks"][0] else "passed",
                 "value":"PASS" if "result" in review["checks"][0] else True}
        rev={"file":rf,"pin":rp,"status_pointer":["status"],"expected_status":review["status"],
          "identity_fields":{k:review[k] for k in ("reviewer","source_author") if k in review},
          "checks_pointer":["checks"],"findings_pointer":["mathematical_findings"],
          "declared_check_count":len(review["checks"]),"declared_finding_count":len(review["mathematical_findings"]),
          "checks_format":format_,"source_pin_pointers":[["source","sha256"]],"audit_pin_pointers":[["audit","sha256"]]}
        source_spec["modules"].append({"module":name,"canonical_row":row,"packet_file":pf,"packet":pp,
          "source_file":sf_out,"source":pin(source),"audit_file":af_out,"audit":pin(audit),
          "metadata_file":mf_out,"metadata":pin(metadata_raw),"source_packet_body_pointers":[pointer(sf)],
          "audit_packet_body_pointers":[pointer(af)],"metadata_packet_body_pointer":pointer(mf),
          "metadata_style":"full_contract" if "type_examples" in metadata else "endpoint_records",
          "argument_counts":contract["argument_counts"],"reviews":[rev]})
        rows.append(row);origins[name]=origin
        authority_constants[name]={k:origin[k] for k in ("packet_blob","review_blob","review_blobs")}
    add("SOURCE_AUTHORITIES.json",dump(source_spec))
    add("ROOT_SIX_MODULE_INVENTORY.json",(ROOT/"inputs/SIX_MODULE_INVENTORY.json").read_bytes())
    raw=(ROOT/"inputs/GENERIC3_ORIGINAL_TEXTS.json").read_bytes()
    check(pin(raw)["sha256"]=="32e14ba8608887913ebe6f1e1fadca624ac1c0d9efc20674601444149843a626","Exact original 57-text map")
    originals=json.loads(raw)["files"];context_files=copy.deepcopy(originals)
    for p,n in (("ROOT_ADMISSION.json","GENERIC3_ROOT_ADMISSION.json"),
      ("INDEPENDENT_ORIGINAL_REVIEW.json","GENERIC3_ORIGINAL_INDEPENDENT_REVIEW.json"),
      ("CONSOLE_MEMBER_MANIFEST.json","GENERIC3_ORIGINAL_MANIFEST.json")):
        raw=(ROOT/"inputs"/n).read_bytes();context_files[p]={**pin(raw),"content":raw.decode()}
    context={"schema":"p196-six-boundary-first-exit-original-copy-context-v1",
      "original_custody_commit":PRIMARY,
      "original_custody_prefix":"reports/research/Direct196Nongrowth/MirroredPairedTerminalThree/51990563882_1",
      "reuse_indices":[0],"validation_only_indices":[1,2],"files":context_files,
      "current_native_processes":0,"current_binary_reads":0,"provider_original_requests":0}
    context_raw=dump(context);add("FIRST_EXIT_ORIGINAL_CONTEXT.json",context_raw)
    root=json.loads(context_files["ROOT_ADMISSION.json"]["content"]);first=root["accepted_modules"][0]
    materials={n:copy.deepcopy(prior["materials"][n]) for n in old_modules[:-1]}
    deps={n:copy.deepcopy(prior["dependencies"][n]) for n in old_modules[:-1]}
    ident={"status":"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
      "source_sha256":first["source"]["sha256"],"object_sha256":first["object"]["sha256"],
      "acceptance_source_commit":BASELINE_CANDIDATE,"acceptance_workflow_run":"51990563882",
      "acceptance_result_sha256":first["result"]["sha256"],"acceptance_audit_sha256":first["audit"]["sha256"],
      "root_acceptance_sha256":pin(context_files["ROOT_ADMISSION.json"]["content"].encode())["sha256"],
      "original_batch_index":0,"original_batch_module_count":3,"original_batch_full_endpoint_count":4,
      "original_accepted_prefix_count":0,"dependency_compilations":0,"dependency_replays":0}
    deps[FIRST]=ident;materials[FIRST]={"module":FIRST,"identity":ident,
      "material":{".lean":dict(first["source"],encoding="raw"),".olean":dict(first["object"],encoding="raw")}}
    validation_only=list(dict.fromkeys(prior["validation_only_modules"]+[E17]+[x["module"] for x in root["accepted_modules"][1:]]))
    accepted={"schema":"p196-six-boundary-five-accepted-imports-v1","status":"FIVE_GENUINE_ROOT_ACCEPTED_IMPORTS_COPY_ONLY",
      "semantic_order":old_modules,"validation_only_modules":validation_only,
      "evidence":{n:pin(raw) for n,raw in files.items() if n in prior["evidence"] or n in ("PRIOR_ACCEPTED_IMPORTS.json","FIRST_EXIT_ORIGINAL_CONTEXT.json")},
      "materials":materials,"dependencies":deps,"toolchain":prior["toolchain"],"checker_commit":prior["checker_commit"],"runtime":prior["runtime"],
      "scope":{"semantic_old_count":5,"copied_file_count":11,"current_native_processes":0,"dependency_compilations":0,"dependency_replays":0},
      "qualifications":["Only Foundation, InletCore, FourNineInlet, SevenFiveReturn and PairedFirstExit are staged.",
        "Complete original Generic3/full4/old5 is validation-only provenance; E17 is not staged.",
        "Author tests use explicit binary descriptors. Hosted preparation must fetch and hash actual accepted bytes."]}
    add("ACCEPTED_IMPORTS.json",dump(accepted))
    bp={"accepted_imports":pin(files["ACCEPTED_IMPORTS.json"]),"source_authorities":pin(files["SOURCE_AUTHORITIES.json"])}
    spec={"schema":"p196-r91-mirrored-boundary-six-input-v1","status":"READY_WITH_6_REVIEWED_SOURCES_AND_5_EXACT_ACCEPTED_IMPORTS",
      "expected_branch":BRANCH,"modules":rows,"source_origins":origins,"scope":SCOPE,"semantic_old_order":old_modules,
      "accepted_imports":{"spec_file":"ACCEPTED_IMPORTS.json","spec":bp["accepted_imports"]},
      "source_authorities":{"spec_file":"SOURCE_AUTHORITIES.json","spec":bp["source_authorities"]},
      "toolchain":accepted["toolchain"],"checker_commit":accepted["checker_commit"],"runtime":accepted["runtime"],"dependencies":deps}
    add("input.json",dump(spec))
    for n in ("successor_gate.py","consumer_runtime_hydrate.py","lean_source.py",
              "accepted_context_binding.py","accepted_generic_contexts.py","e17_context_binding.py"):add(n,prior_files[n])
    add("source_authority_binding.py",source_adapter(prior_files["source_authority_binding.py"]))
    add("paired_terminal_gate.py",adapt_driver(prior_files["paired_terminal_gate.py"],modules,old_modules,authority_constants,bp))
    add("prepare_paired_terminal.py",adapt_preparer(prior_files["prepare_paired_terminal.py"],modules,old_modules))
    template=(ROOT/"templates/first_exit_context_binding.py.in").read_text()
    check(template.count("__FIRST_CONTEXT_PIN__")==1,"Single exact original-context pin placeholder")
    add("first_exit_context_binding.py",template.replace("__FIRST_CONTEXT_PIN__",repr(pin(context_raw))).encode())
    add("accepted_six_contexts.py",(ROOT/"templates/accepted_six_contexts.py.in").read_bytes())
    model_code=adapt_model((ROOT/"baseline_preparation_model.py").read_bytes())
    text_file(out,"preparation_model.py",model_code)
    sources=json.loads((ROOT/"inputs/OLD_SOURCE_TEXTS.json").read_bytes())
    original_model=load_module("baseline_preparation_model.py",(ROOT/"baseline_preparation_model.py").read_bytes()).make_model(prior_files,sources)
    check(original_model["control_pin"]==shape(baseline["prepared_control"]),"Actual Python reproduces genuine original control")
    sources={n:sources[n] for n in old_modules[:-1]}
    sources[FIRST]=originals["r91-mirrored-paired-terminal-run/work/"+FIRST.replace(".","/")+".lean"]["content"]
    text_file(out,"OLD_SOURCE_TEXTS.json",dump(sources))
    model=load_module("preparation_model.py",model_code).make_model(files,sources)
    check(model["import_closure"]==sorted(modules+old_modules),"Exact eleven-module import closure")
    for n in ("successor_gate.py","consumer_runtime_hydrate.py","lean_source.py",
              "accepted_context_binding.py","accepted_generic_contexts.py","e17_context_binding.py"):
        check(files[n]==prior_files[n],"Whole unchanged accepted helper: "+n)
    for n in ("paired_terminal_gate.py","prepare_paired_terminal.py","source_authority_binding.py",
              "first_exit_context_binding.py","accepted_six_contexts.py"):
        ast.parse(files[n].decode(),filename=n);check(True,"Actual Python AST: "+n)
    before=prior_files["paired_terminal_gate.py"].decode();after=files["paired_terminal_gate.py"].decode()
    start='            records.append(h.run_stage("compile",';end='            axioms = h.parse_axioms'
    native=before[before.index(start):before.index(end)]
    check(native==after[after.index(start):after.index(end)] and len(native.encode())==686,"Exact native 686-byte compile/replay/audit span")
    stage=spans(prior_files["successor_gate.py"])["run_stage"]
    check(len(stage)==2118,"Exact original 2118-byte run_stage")
    exporter=rewrite(prior_files["export_console_evidence.py"].decode(),"generic-three/full4","generic-six/full15")
    exporter=global_value(exporter,"PREFIX","P196_R91_MIRRORED_BOUNDARY_SIX_BYTES_V1")
    allow0=ast.literal_eval(next(n.value for n in ast.parse(exporter).body if isinstance(n,ast.Assign)
               and any(isinstance(t,ast.Name) and t.id=="ALLOWLIST" for t in n.targets)))
    allow=[(p.replace(OLD_PREFIX,PREFIX),lim) for p,lim in allow0[:13]]
    for index,name in enumerate(modules):
        stem=name.rsplit(".",1)[-1];mr=PREFIX+"run/modules/%02d-"%index+stem
        allow.extend([(PREFIX+"prepare/packet/work/"+name.replace(".","/")+".lean",131072),
          (PREFIX+"prepare/packet/audits/"+stem+".lean.txt",131072),(PREFIX+"run/work/"+name.replace(".","/")+".lean",131072),
          (mr+"/ImportedAudit.lean",131072),(mr+"/result.json",524288),(mr+"/evidence/control.json",262144),
          (mr+"/evidence/dependency-reuse.json",262144)])
        for st in ("compile","replay","audit"):allow.extend([(mr+"/evidence/"+st+".json",262144),(mr+"/evidence/"+st+".log",1048576)])
    allow.extend([(PREFIX+s,lim) for s,lim in (("prepare.log",1048576),("preflight.log",1048576),
      ("runtime.log",1048576),("gate.log",1048576),("job-outcomes.json",65536))])
    for n in modules:allow.extend([(PREFIX+"run/work/"+n.replace(".","/")+".olean",16777216),(PREFIX+"run/work/"+n.replace(".","/")+".trace",1048576)])
    add("export_console_evidence.py",global_value(exporter,"ALLOWLIST",tuple(allow)).encode())
    add("save_job_outcomes.py",rewrite(prior_files["save_job_outcomes.py"].decode(),
      "p196-mirrored-paired-terminal-original-job-outcomes-v1","p196-mirrored-boundary-six-original-job-outcomes-v1").encode())
    wf=prior_files["workflow.template.yml"].decode()
    for old,new in [("Serotine91 Mirrored Paired Terminal Three R1 Full4","Serotine91 Mirrored Boundary Six Full15"),
      (OLD_BRANCH,BRANCH),(OLD_DIRECTORY,DIRECTORY),(".github/workflows/serotine91-mirrored-paired-terminal-r1.yml",WORKFLOW_PATH),
      ("serotine91-mirrored-paired-terminal","serotine91-mirrored-boundary-six"),(OLD_PREFIX,PREFIX),
      ("timeout-minutes: 210","timeout-minutes: 360"),("prepare3 full4 targets","prepare6 full15 targets"),
      ("Compile3 new targets replay each same object and audit all4 complete endpoints",
       "Compile6 new targets replay each same object and audit all15 complete endpoints")]:
        check(old in wf,"Workflow derivation token: "+old);wf=wf.replace(old,new)
    add("workflow.template.yml",wf.encode());add("PREPARED_CONTROL.json",model["control_raw"].encode())
    recipes={}
    for n in ("source_authority_binding.py","paired_terminal_gate.py","prepare_paired_terminal.py",
              "export_console_evidence.py","save_job_outcomes.py","workflow.template.yml"):
        recipes[n]=inverse_recipe(prior_files[n],files[n]);add("history/generic3-r1/"+n,prior_files[n])
    retention={n:{"pin":shape(v),"origin":{"commit":BASELINE_CANDIDATE,"directory":OLD_DIRECTORY,"path":n},
                 "inline_body_in_reproduction":"content" in v} for n,v in baseline["files"].items()}
    add("BASELINE_RETENTION.json",dump({"schema":"p196-six-boundary-baseline-retention-v1","baseline":pin(baseline_raw),
      "original_payload_file_count":491,"files":retention,
      "scope":"Earlier candidate corpus remains at exact immutable original paths; current staging is separate."}))
    unchanged=[]
    for n,raw in files.items():
        if n.endswith(".py") and n in prior_files:
            old=spans(prior_files[n]);new=spans(raw)
            unchanged.extend({"file":n,"function":fn,"pin":pin(v)} for fn,v in old.items() if new.get(fn)==v)
    delta={"schema":"p196-six-boundary-complete-controller-derivation-v1","baseline":pin(baseline_raw),"recipes":recipes,
      "new_data_only_adapters":["accepted_six_contexts.py","first_exit_context_binding.py"],"unchanged_function_spans":unchanged,
      "native_block":pin(native.encode()),"run_stage":pin(stage),
      "fixed_native_limits":{"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"lean_jobs":1},
      "workflow_total_minutes":360,
      "metadata_normalization":"Raw ENDPOINTS unchanged. Five record-style metadata bodies bind exact full examples and original audit header; historical full-contract metadata remains literal.",
      "old_object_fixture_qualification":model["qualification"]}
    add("CONTROLLER_DELTA.json",dump(delta))
    expected={"schema":"p196-six-boundary-expected-original-acceptance-v1",
      "status":"EXPECTATIONS_ONLY_NO_NEW_NATIVE_OR_ACCEPTANCE","branch":BRANCH,"module_order":modules,
      "endpoint_counts":COUNTS,"modules":rows,"scope":SCOPE,"semantic_old_modules":old_modules,
      "validation_only_modules":validation_only,"dependencies":accepted["dependencies"],"material":accepted["materials"],
      "old_file_count":11,"old_native_processes":0,
      "original_contexts":{"prior_generic3_full3_full4_old5":pin(context_raw),
        "root_first_exit_admission":pin(context_files["ROOT_ADMISSION.json"]["content"].encode()),
        "prior_suffix_root_admission":model["accepted_context_validation"]["prior_original_context"]["suffix_context"]["root_admission"]},
      "prepared_control":model["control_pin"],
      "stage_contract":{"per_target":["compile","replay_same_object","complete_type_and_axiom_audit"],
        "per_target_native_processes":3,"total_new_native_processes":18,
        "memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"lean_jobs":1,
        "warning_as_error":True,"allowed_axioms":["propext","Classical.choice","Quot.sound"]},
      "new_admission_authority":"Root only after genuine original receipts",
      "candidate":None,"activation":False,"provider_original_acquisition_by_author":0}
    add("EXPECTED_ACCEPTANCE_CONTEXT.json",dump(expected))
    add("README.md",("Six new generic boundary modules, fifteen full endpoints, eighteen new stages.\n"
      "Five accepted imports are copied byte-exactly with zero old native work.\n"
      "Inactive author proposal. Root exclusively creates/activates the candidate and acquires original receipts.\n"
      "The original Generic3 context retains E17 and two other generic targets as validation history only; none are staged semantic imports.\n"
      "All source/audit bytes are original and independently source-reviewed. No new source proof was authored here.\n"
      "Standard helper, runtime, source policy and 8 GiB/1200 s/j1 native limits remain unchanged.\n"
      "The 360-minute job envelope may terminate before every worst-case stage cap; failure logs and completed prefix remain preserved.\n"
      "Descriptor-only binary fixtures validate serialization only. Hosted preparation must fetch/hash actual accepted material.\n").encode())
    manifest={"schema":"p196-mirrored-boundary-six-payload-v1","branch":BRANCH,"scope":SCOPE,
      "prepared_control":model["control_pin"],"source_authority":bp["source_authorities"],
      "accepted_context_authority":bp["accepted_imports"],
      "files":{n:{"bytes":len(raw),"sha256":pin(raw)["sha256"]} for n,raw in files.items()}}
    add("payload_manifest.json",dump(manifest))
    workflow=wf.replace("__PAYLOAD_MANIFEST_SHA256__",pin(files["payload_manifest.json"])["sha256"]).replace(
       "__PREPARED_CONTROL_SHA256__",model["control_pin"]["sha256"])
    check("__PAYLOAD_" not in workflow and "__PREPARED_" not in workflow,"Concrete rendered workflow pins")
    for n,raw in files.items():text_file(out/"payload",n,raw)
    for n,value in (("PREPARATION_MODEL.json",model),("BASELINE_MODEL.json",original_model),
      ("EXPECTED_ACCEPTANCE_CONTEXT.json",expected),("CONTROLLER_DELTA.json",delta)):text_file(out,n,dump(value))
    text_file(out,"WORKFLOW.yml",workflow.encode())
    entries={n:entry(raw) for n,raw in files.items()};t=tree(entries)
    proposal={"schema":"p196-mirrored-boundary-six-controller-ready-v1",
      "status":"AUTHOR_DATA_VALIDATED_INACTIVE_INDEPENDENT_REVIEW_REQUIRED",
      "scope":SCOPE,"branch":BRANCH,"directory":DIRECTORY,"workflow_path":WORKFLOW_PATH,"required_primary_parent":PRIMARY,
      "baseline":{"candidate":BASELINE_CANDIDATE,"directory":OLD_DIRECTORY,"proposal":pin(baseline_raw),
        "original_payload_file_count":491,"retention":"BASELINE_RETENTION.json"},
      "source_inventory":pin(files["ROOT_SIX_MODULE_INVENTORY.json"]),
      "source_authorities":bp["source_authorities"],"accepted_imports":bp["accepted_imports"],
      "files":entries,"payload_tree":t["sha"],"payload_tree_count":t["tree_count"],
      "payload_file_count":len(entries),"trees":t["trees"],
      "manifest":pin(files["payload_manifest.json"]),"prepared_control":model["control_pin"],
      "workflow":{"path":WORKFLOW_PATH,**pin(workflow.encode()),"content":workflow},
      "expected_acceptance_context":pin(files["EXPECTED_ACCEPTANCE_CONTEXT.json"]),
      "author_data_execution":{"native":0,"old_binary_reads":0,"provider_original_requests":0,"refs":0,
        "python":platform.python_version(),"descriptor_fixture_qualification":model["qualification"]},
      "publication":{"candidate":None,"ref_action":False,"activation":False,"review_metadata_outside_strict_payload":True}}
    text_file(out,"READY_PROPOSAL.json",dump(proposal))
    report={"schema":"p196-six-boundary-author-construction-report-v1","status":"PASS_DATA_ONLY_CONSTRUCTION",
      "check_count":len(B.checks),"checks":B.checks,"payload_file_count":len(files),"payload_tree":t,
      "prepared_control":model["control_pin"],"source_scope":SCOPE,"actual_python":platform.python_version(),
      "native_processes":0,"old_binary_reads":0,"provider_original_requests":0,"ref_actions":0,
      "positive_actual_binary_copy_claimed":False}
    text_file(out,"AUTHOR_CONSTRUCTION_REPORT.json",dump(report))
    print(json.dumps({"status":report["status"],"checks":len(B.checks),"files":len(files),
      "tree":t["sha"],"control":model["control_pin"],"proposal":pin(dump(proposal))},sort_keys=True))
if __name__=="__main__":main()



