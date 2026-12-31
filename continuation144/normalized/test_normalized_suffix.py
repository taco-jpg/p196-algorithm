#!/usr/bin/env python3
"""Owned normalized-suffix fixtures. Synthetic records never authorize production."""
from pathlib import Path
import argparse
import copy
import hashlib
import gzip
import importlib.util
import json
import tempfile
import unittest
from unittest import mock

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("owned_normalized_suffix",HERE/"continue_normalized_suffix.py")
S=importlib.util.module_from_spec(spec);spec.loader.exec_module(S)
A,I,E,L,C,B,M,R=S.load_libraries(HERE)
prior_spec=importlib.util.spec_from_file_location("owned_previous_suffix_fixtures",HERE/"test_fixed_suffix.py")
T=importlib.util.module_from_spec(prior_spec);prior_spec.loader.exec_module(T)
P=T.S
FIXTURES={}
typed=T.typed
whole=T.whole

def source_scope_fixture():
    s=I.parsed((HERE/"normalized-selection.json").read_bytes())
    producer=s["producer"];q=whole(b"OWNED fixture identity, not an authority")
    suites={name:{"count":len(row["methods"]),"source":row["source"],
                   "methods":list(row["methods"])} for name,row in producer["exact_case_suites"].items()}
    contract={"schema":S.PREDECESSOR_SCHEMA+".execution-contract","source":producer["SOURCE"],
        "helper":producer["program"],"selection":producer["selection"],"source_target":producer["source_target"],
        "output_files":sorted(S.INPUTS),"execution_authority":None,
        "wrapper_SOURCE":q,"wrapper_Root_SOURCE":q,"specification":q,
        "bundle_files":{"continue_fixed_suffix.py":producer["program"],"suffix-selection.json":producer["selection"],
             "test_fixed_suffix.py":suites["suffix"]["source"],
             "test_append_accepted_ledger.py":suites["literal_A"]["source"],
             "test_materialize_batch_inputs.py":suites["delivery"]["source"]},
        "case_suites":suites,"guard":producer["guard"],"owned_fixture_not_authority":True}
    source={"author":"/root","status":"ACCEPTED_SOURCE_ONLY","producer_SOURCE":producer["SOURCE"],
        "source_program":producer["program"],"selection":producer["selection"],
        "execution_contract":whole(S.encoded(contract)),"native_acceptance":None,"execution_authority":None,
        "qualification":"OWNED SYNTHETIC FIXTURE; never a genuine Root source approval."}
    files={name:whole(("owned "+name+"\n").encode()) for name in S.INPUTS}
    observations={"execution.json":q,"Root-controls.json":q,"candidate.json":q,"candidate-commit.raw":q,
                  "suffix-phase.json":q,"suffix-stdout.txt":q,"suffix-stderr.txt":q}
    for name in suites:
        observations.update({name+"-cases.json":q,name+"-cases-phase.json":q,
                             name+"-cases-stdout.txt":q,name+"-cases-stderr.txt":q})
    candidate={"commit":"a"*40,"tree":"b"*40};custody_tuple={"commit":"c"*40,"tree":"d"*40}
    expected={**files,**{"observations/"+name:pin for name,pin in observations.items()}}
    custody={"candidate":candidate,"custody":custody_tuple,"catalog":q,
        "catalog_files":len(expected),"catalog_parts":len(expected),
        "selected_files":{name:{"catalog_path":"owned/"+name,"identity":pin} for name,pin in expected.items()}}
    bridge={"schema":S.SCHEMA+".suffix-input","consumed_source":producer["SOURCE"],
        "selection":producer["selection"],"helper":producer["program"],"owned_cases_complete":True,
        "required_actual_cases":{name:row["count"] for name,row in suites.items()},"original_owner_category":"undeclared",
        "original_owner_established":False,"new_registration_performed":False,"original_four_M_reexecuted":False,
        "native_acceptance":None,"same_job":{"run_id":1,"run_attempt":1,"job_id":2,"activation_commit":"e"*40},
        "source_observations":observations,"git_custody":custody,"previous_DATA":q}
    bridge["guard_observation"]={"same_job":bridge["same_job"],"source":producer["guard"]["source"],
        "count":12,"passed":12,"successful":True,"methods":producer["guard"]["methods"],
        "failures":0,"errors":0,"skips":0,"evidence":q}
    data={"schema":"p196.Root-ledger-input-DATA.v1","status":"ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT",
        "author":"/root","input_kind":"exact-ledger-suffix","source_program":producer["program"],
        "producer_SOURCE":producer["SOURCE"],"producer_SOURCE_adoption":whole(S.encoded(source)),
        "producer_execution_contract":whole(S.encoded(contract)),"source_base":producer["source_base"],
        "source_target":s["source_base"],"actual_source_process_exit":0,"actual_source_process_complete":True,
        "native_acceptance":None,"execution_authority":None,"source_input_files":files,
        "current_successful_input":files["continued.manifest.json"],"suffix_input_custody":bridge,
        "actual_candidate":candidate,"actual_custody":custody_tuple,"previous_DATA":q,
        "qualification":"OWNED SYNTHETIC FIXTURE; never a genuine Root DATA decision."}
    binding={"schema":"p196.ledger-append.input-binding.v1","status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT",
        "input_kind":"exact-ledger-suffix","profile":whole(S.encoded(s)),"suffix_program":q,
        "source_base":s["source_base"],"source_target":s["source_target"],"execution_authority":None,
        "Root_DATA_adoption":whole(S.encoded(data)),"producer_SOURCE_adoption":whole(S.encoded(source)),
        "producer_execution_contract":whole(S.encoded(contract)),"source_input_files":files,
        "current_successful_input":files["continued.manifest.json"]}
    return {"selection":s,"self":q,"binding":binding,"data":data,"source":source,"contract":contract}

def check_source_scope(f):
    contract_raw=S.encoded(f["contract"])
    f["source"]["execution_contract"]=whole(contract_raw);source_raw=S.encoded(f["source"])
    f["data"]["producer_SOURCE_adoption"]=whole(source_raw)
    f["data"]["producer_execution_contract"]=whole(contract_raw);data_raw=S.encoded(f["data"])
    binding=copy.deepcopy(f["binding"])
    binding.update(Root_DATA_adoption=whole(data_raw),producer_SOURCE_adoption=whole(source_raw),
                   producer_execution_contract=whole(contract_raw))
    return S.root_input(A,I,f["selection"],whole(S.encoded(f["selection"])),f["self"],S.encoded(binding),
                        data_raw,source_raw,contract_raw)

def phase(label,stdout=b"owned stdout\n",stderr=b""):
    value={"label":label,"exit_code":0,"status":"PASS","failure":None,"spawn_outcome":"PROCESS_RETURNED",
           "stream_complete":True,"overflow":False,"cleanup":{"complete":True,"survivors":[],"errors":[]},
           "streams":{name:{"path":"/owned/phases/"+label+"."+name,"identity":whole(raw)}
                      for name,raw in (("stdout",stdout),("stderr",stderr))}}
    return I.encoded(value),stdout,stderr

def observation_fixture():
    f=source_scope_fixture();s=f["selection"];contract=f["contract"];bridge=f["data"]["suffix_input_custody"]
    custody=bridge["git_custody"];job=bridge["same_job"]
    candidate=dict(custody["candidate"])
    commit_raw=("tree "+candidate["tree"]+"\nparent "+s["source_base"]["commit"]+
        "\nauthor Owned <owned@example.invalid> 1 +0000\ncommitter Owned <owned@example.invalid> 1 +0000\n\nowned\n").encode()
    candidate["commit"]=hashlib.sha1(b"commit "+str(len(commit_raw)).encode()+b"\0"+commit_raw).hexdigest()
    custody["candidate"]=candidate;f["data"]["actual_candidate"]=candidate
    controls={"controller_source":contract["wrapper_SOURCE"],"root_source_review":contract["wrapper_Root_SOURCE"],
              "specification":contract["specification"],"bundle_files":contract["bundle_files"],
              "input_DATA_adoption":bridge["previous_DATA"],"owned_fixture_not_authority":True}
    records={"Root-controls.json":I.encoded(controls),"candidate.json":I.encoded(candidate),
             "candidate-commit.raw":commit_raw}
    phases=[]
    for name,fixed in contract["case_suites"].items():
        schemas={"suffix":S.PREDECESSOR_SCHEMA+".owned-fixtures",
                 "literal_A":"p196.ledger-append.owned-fixtures.v1",
                 "delivery":"p196.remaining-ledger-batch.input-pack.v1.owned-fixtures"}
        result={"schema":schemas[name],"status":"PASS","successful":True,"cases":fixed["count"],"ran":fixed["count"],
                "failures":0,"errors":0,"skipped":0,"native_commands":0,"fixture_names":fixed["methods"],
                "synthetic_DATA_is_not_genuine_admission":True,"production_DATA":None,"network_requests":0,
                "original_requests":0}
        records[name+"-cases.json"]=I.encoded(result)
        triple=phase("owned-cases-"+name);checked=M.metadata_phase(I,*triple,"-cases-"+name)
        phases.append(checked["complete_record"])
        for (suffix,ext),body in zip((("phase","result.json"),("stdout","stdout"),("stderr","stderr")),triple):
            key=name+"-cases-"+suffix+(".json" if suffix=="phase" else ".txt")
            records[key]=body
            custody["selected_files"]["observations/"+key]={"catalog_path":"phases/"+checked["complete_record"]["label"]+"."+ext,
                                                            "identity":whole(body)}
    triple=phase("owned-exact-ledger-suffix");checked=M.metadata_phase(I,*triple,"-exact-ledger-suffix")
    bridge["source_phase"]=checked;phases.append(checked["complete_record"])
    for (suffix,ext),body in zip((("phase","result.json"),("stdout","stdout"),("stderr","stderr")),triple):
        key="suffix-"+suffix+(".json" if suffix=="phase" else ".txt");records[key]=body
        custody["selected_files"]["observations/"+key]={"catalog_path":"phases/"+checked["complete_record"]["label"]+"."+ext,
                                                        "identity":whole(body)}
    gates={name:{"exit_code":0,"status":"PASS","scope":candidate} for name in ("physical-migration","preservation")}
    bridge["canonical_gates"]=gates
    execution={"schema":"p196.ledger-append.runtime.v1.execution","controller_event":{"run_id":job["run_id"],
        "attempt":job["run_attempt"],"controller":job["activation_commit"]},"controls":whole(records["Root-controls.json"]),
        "specification":contract["specification"],"fixed_source_target":s["source_base"],"candidate":candidate,
        "native_commands":0,"original_artifact_requests":0,"original_log_requests":0,
        "full_generation":None,"final_context_acceptance":None,"phases":phases,"canonical_gates":gates,
        "status":"EXACT_MAP_AND_CURRENT_TWO_GATES_PASS","suffix_export":{"actual_suffix_complete":True,
        "complete_original_outputs":f["data"]["source_input_files"],"terminal":f["data"]["source_input_files"]["terminal.json"],
        "report":f["data"]["source_input_files"]["continuation-report.json"],"source_process":checked["complete_record"]}}
    records["execution.json"]=I.encoded(execution)
    bridge["source_observations"]={name:whole(body) for name,body in records.items()}
    for name,body in records.items():
        old=custody["selected_files"].get("observations/"+name,{})
        custody["selected_files"]["observations/"+name]={"catalog_path":old.get("catalog_path","owned/observations/"+name),
                                                        "identity":whole(body)}
    return f,records

def rewrite_observation(f,records,name,transform):
    value=I.parsed(records[name]);transform(value);records[name]=I.encoded(value)
    bridge=f["data"]["suffix_input_custody"];bridge["source_observations"][name]=whole(records[name])
    bridge["git_custody"]["selected_files"]["observations/"+name]["identity"]=whole(records[name])

def verify_observations(f,records):
    bridge=f["data"]["suffix_input_custody"]
    return S.observations(A,I,M,f["selection"],f["contract"],bridge,bridge["git_custody"],records)

def gzip_fixture(corrupt=False):
    f,records=observation_fixture();bridge=f["data"]["suffix_input_custody"];custody=bridge["git_custody"]
    source={name:("owned "+name+"\n").encode() for name in S.INPUTS}
    source.update({"observations/"+name:body for name,body in records.items()})
    rows=[];objects={};first=True
    for number,(name,body) in enumerate(sorted(source.items())):
        wire=gzip.compress(body,mtime=0)
        if corrupt and first:
            wire=wire[:-8]+bytes([wire[-8]^1])+wire[-7:];first=False
        part={"path":"files/%04d/0000.gzpart"%number,"offset":0,"identity":whole(wire)}
        objects[whole(wire)["git_blob"]]=wire
        rows.append({"path":custody["selected_files"][name]["catalog_path"],"identity":whole(body),"compression":"gzip",
            "compressed_identity":whole(wire),"parts":[part],"whole_inverse_verified":True})
    catalog={"schema":"p196.ledger-append.runtime.v1.Git-custody","candidate":custody["candidate"],
        "source":f["contract"]["wrapper_SOURCE"],"Root_DATA":f["data"]["previous_DATA"],"files":rows,
        "canonical_gates":bridge["canonical_gates"],"full_generation":None,"native_acceptance":None}
    raw=I.encoded(catalog);custody["catalog"]=whole(raw);custody["catalog_files"]=len(rows);custody["catalog_parts"]=len(rows)
    typed={"catalog.json":typed_record(raw)}
    for row in rows:
        for part in row["parts"]:
            pin=part["identity"];typed[part["path"]]={"mode":"100644","git_blob":pin["git_blob"],"bytes":pin["bytes"]}
    tree=I.hierarchy_hash(typed)
    commit_raw=("tree "+tree+"\nparent "+custody["candidate"]["commit"]+
        "\nauthor Owned <owned@example.invalid> 1 +0000\ncommitter Owned <owned@example.invalid> 1 +0000\n\nowned custody\n").encode()
    commit=hashlib.sha1(b"commit "+str(len(commit_raw)).encode()+b"\0"+commit_raw).hexdigest()
    custody["custody"]={"commit":commit,"tree":tree};f["data"]["actual_custody"]=custody["custody"]
    tree_raw=b"".join(("%s blob %s %s\t%s\0"%(row["mode"],row["git_blob"],row["bytes"],path)).encode()
                      for path,row in sorted(typed.items()))
    objects[custody["catalog"]["git_blob"]]=raw
    def read(repo,argv,cap):
        if argv==["cat-file","commit",commit]:body=commit_raw
        elif argv==["ls-tree","-r","-l","-z","--full-tree",tree]:body=tree_raw
        elif argv[:2]==["cat-file","blob"] and len(argv)==3:body=objects[argv[2]]
        else:raise AssertionError("UNEXPECTED_OWNED_READ:"+repr(argv))
        if len(body)>cap:raise AssertionError("OWNED_READ_CAP")
        return body
    return f,raw,catalog,source,objects,read

def typed_record(raw):
    pin=whole(raw);return {"mode":"100644","git_blob":pin["git_blob"],"bytes":pin["bytes"]}

def restore_owned(f,read,repo,out):
    contract=S.encoded(f["contract"])
    f["source"]["execution_contract"]=whole(contract);source=S.encoded(f["source"])
    f["data"]["producer_SOURCE_adoption"]=whole(source);f["data"]["producer_execution_contract"]=whole(contract)
    data=S.encoded(f["data"]);binding=copy.deepcopy(f["binding"])
    binding.update(Root_DATA_adoption=whole(data),producer_SOURCE_adoption=whole(source),
                   producer_execution_contract=whole(contract))
    with mock.patch.object(R,"git_read",side_effect=read):
        return S.restore_input(A,I,M,R,repo,out,f["selection"],whole(S.encoded(f["selection"])),f["self"],
                               S.encoded(binding),data,source,contract)

def predecessor_fixture():
    f=T.suffix_fixture();s=f["selection"];oldrow=f["A"]["new_files"][0]
    middle=dict(f["trees"][s["after_additions"]["commit"]]);middle.pop(oldrow["path"])
    rows=[]
    for index in range(840):
        row=copy.deepcopy(oldrow);row["path"]="research/owned-suffix/%04d.txt"%index;rows.append(row)
        middle[row["path"]]={"mode":row["mode"],"git_blob":row["blob"],"bytes":row["bytes"]}
    mid={**s["after_additions"],"tree":I.hierarchy_hash(middle)}
    target={**middle,S.LANGUAGE:typed(f["after_body"])}
    end={**s["source_target"],"tree":I.hierarchy_hash(target)}
    s["after_additions"]=mid;s["source_target"]=end
    f["trees"][mid["commit"]]=middle;f["trees"][end["commit"]]=target
    f["A"]["new_files"]=rows;f["A"]["source_target"]=mid
    f["A"]["stages"][0].update(after_commit=mid["commit"],after_tree=mid["tree"],added=840)
    f["A"]["counts"].update(added=840,target_files=len(middle))
    s["A"]["table"]["identity"]=whole(S.encoded(f["A"]))
    f["M"]=T.metadata_table(middle,target,mid,end,s["M"],"owned-M240248")
    s["M"]["table"]["identity"]=whole(S.encoded(f["M"]))
    s["schema"]=P.SCHEMA+".selection";s["base_files"]=len(f["trees"][s["source_base"]["commit"]])
    s["final_files"]=len(target)
    f["profile"]=P.append_profile(A,s,f["A"])
    final,patches,accounts,pair,reading,owner,fit,key=T.compose_suffix_owned(f)
    pair.update({"plan":s["M"]["plan"]["identity"],
        "actual_owner":{"base":mid,"target":end},"new_registration_performed":False})
    selection_pin=whole(S.encoded(s));table_pin=s["A"]["table"]["identity"]
    current=I.parsed((HERE/"normalized-selection.json").read_bytes())
    current["source_base"]=end;current["base_files"]=len(target);current["M"]["before"]=whole(f["after_body"])
    current["producer"].update(source_base=s["source_base"],source_target=end,selection=selection_pin,
        addition_table=table_pin,language_table=s["M"]["table"]["identity"])
    candidate={"commit":"2"*40,"tree":I.hierarchy_hash({**target,S.MANIFEST:typed(final)})}
    plan={"schema":"p196.ledger-append.candidate-plan.v1","base_commit":end["commit"],"base_tree":end["tree"],
        "ordered_parents":[end["commit"]],"tree":candidate["tree"],
        "operation":{"path":S.MANIFEST,"action":"M","after":whole(final)},"actual_commit":None,"actual_tree_created":False}
    raws={"input.manifest.json":f["raw"],"continued.manifest.json":final,
        "continuation.patches.json":S.encoded({"schema":P.SCHEMA+".ordered-correspondence",
            "before":whole(f["raw"]),"after":whole(final),"selection":selection_pin,"whole_inverse":True,
            "exact_stage_order":["A","M","provenance"],"stages":patches}),
        "row-accounting.json":S.encoded({"schema":P.SCHEMA+".row-accounting","registration_performed":False,
            "original_four_M_reexecuted":False,"historical_approvals":227,"stages":accounts,"final_established_owner":owner}),
        "tree-proof.json":S.encoded({"schema":P.SCHEMA+".complete-tree-proof",
            "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},"source_base":s["source_base"],
            "source_target":end,"target_files":len(target),"all_before_after_leaf_domains_checked":True,
            "all_roots_rehashed":True,"A_stages":[{"owned":True}],"complete_historical_versions":[{
                "versions":4450,"predecessors":7,"all_exact_target_memberships":True,
                "complete_sidecar_read":True,"historical_status_and_occurrences_retained":True}],
            "native_acceptance":None}),
        "source-pairs.jsonl":S.compact_encoded(pair),"candidate-plan.json":S.encoded(plan)}
    files={name:whole(body) for name,body in raws.items()}
    report={"schema":P.SCHEMA+".report","status":"EXACT_SUFFIX_EXPORT_ONLY",
        "helper":current["producer"]["program"],"selection":selection_pin,"source_base":s["source_base"],
        "source_target":end,"before":whole(f["raw"]),"after":whole(final),"candidate_plan":files["candidate-plan.json"],
        "A_table":table_pin,"M_table":s["M"]["table"]["identity"],"A_additions":840,
        "physical_language_transitions":1,"source_pairs":1,"manifest_stages":3,"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":False,"only_declared_owner_replacements_and_insertions":True,
        "historical_approval_records":227,"unchanged_preservation_receipt":A.RECEIPT_PIN,
        "original_metadata_history_literal":True,"new_registration_performed":False,"original_four_M_reexecuted":False,
        "final_established_owner":owner,"continuation_key":key,"input_custody":f["context"],
        "output_identities_before_report":dict(files),"repository_mutated":False,"git_objects_created":False,
        "refs_changed":False,"native_commands":0,"actual_candidate":None,"current_Python_tests":None,
        "physical_migration_validate":None,"audit_preservation":None,"canonical_generation":None,"native_acceptance":None}
    raws["continuation-report.json"]=S.encoded(report);files["continuation-report.json"]=whole(raws["continuation-report.json"])
    raws["terminal.json"]=S.encoded({"schema":P.SCHEMA+".terminal","status":"SUCCESS","genuine_input_authenticated":True,
        "outputs":dict(files),"repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0})
    files["terminal.json"]=whole(raws["terminal.json"])
    return {"owned":f,"selection":current,"raws":raws,"files":files,"candidate":candidate,
        "prior_selection":s,"prior_metadata":f["M"],"source_tree":target}

def verify_predecessor(f):
    o=f["owned"]
    return S.verify_outputs(A,I,E,L,C,B,Path("."),f["selection"],f["raws"],f["files"],
        o["baseline"],f["source_tree"],f["candidate"],f["prior_selection"],f["prior_metadata"])

def change_output(f,name,transform):
    value=I.parsed(f["raws"][name]);transform(value);f["raws"][name]=S.encoded(value)
    f["files"][name]=whole(f["raws"][name])
    if name not in {"continuation-report.json","terminal.json"}:
        report=I.parsed(f["raws"]["continuation-report.json"])
        report["output_identities_before_report"][name]=f["files"][name]
        if name=="candidate-plan.json":report["candidate_plan"]=f["files"][name]
        f["raws"]["continuation-report.json"]=S.encoded(report)
        f["files"]["continuation-report.json"]=whole(f["raws"]["continuation-report.json"])
    terminal=I.parsed(f["raws"]["terminal.json"])
    terminal["outputs"]={k:v for k,v in f["files"].items() if k!="terminal.json"}
    f["raws"]["terminal.json"]=S.encoded(terminal);f["files"]["terminal.json"]=whole(f["raws"]["terminal.json"])

def current_fixture():
    prior=predecessor_fixture();initial,_,_=verify_predecessor(prior)
    pf=prior["owned"];base=copy.deepcopy(prior["source_tree"]);baseline=copy.deepcopy(pf["baseline"])
    bodies=dict(pf["bodies"]);before=pf["after_body"];rows=[];originals=[];companions=[]
    for number in range(249,257):
        path="research/normalized/owned-%d.md"%number;english=path[:-3]+".en.md"
        a=("owned conditional source%d\n"%number).encode();b=("owned English%d\n"%number).encode()
        for p,v in ((path,a),(english,b)):
            baseline[p]=typed(v);base[p]=typed(v);bodies[whole(v)["git_blob"]]=v
        rows.append({"path":path,"sha256":whole(a)["sha256"],"english_companion":english,"reason":"OWNED ONLY"})
        originals.append({"path":path,"identity":whole(a)});companions.append({"path":english,"identity":whole(b)})
    source={"commit":"3"*40,"tree":I.hierarchy_hash(base)}
    new_body=b"owned exact next addition\n";bodies[whole(new_body)["git_blob"]]=new_body
    middle={**base,"research/normalized/new.txt":typed(new_body)}
    mid={"commit":"4"*40,"tree":I.hierarchy_hash(middle)}
    insertion=",\n    "+",\n    ".join(E.row_text(r) for r in rows)
    patch={"offset":before.index(b"\n  ],"),"old":"","new":insertion};after=E.forward(before,[patch])
    bodies[whole(after)["git_blob"]]=after
    final={**middle,S.LANGUAGE:typed(after)};end={"commit":"5"*40,"tree":I.hierarchy_hash(final)}
    unit={"name":"M248-256","counts":{"before":248,"added":8,"after":256},"before":whole(before),
        "after":whole(after),"patch":patch,"exact_exception_additions":rows,"originals":originals,"companions":companions,
        "plan":{"file":"owned-plan.json","identity":whole(b"owned plan")},
        "table":{"file":"owned-M.json","identity":whole(b"owned M")},
        "Root_adoption":{"file":"owned-M-adoption.json","identity":whole(b"owned M not Root")}}
    metadata=T.metadata_table(middle,final,mid,end,unit,"owned-M248256")
    unit["table"]["identity"]=whole(S.encoded(metadata))
    row={"path":"research/normalized/new.txt","blob":whole(new_body)["git_blob"],"mode":"100644",
         "bytes":len(new_body),"sha256":whole(new_body)["sha256"],"reason":"OWNED A","post09c8_stage":"owned-normalized-A"}
    stage={"name":"owned-normalized-A","before_commit":source["commit"],"before_tree":source["tree"],
           "after_commit":mid["commit"],"after_tree":mid["tree"],"added":1}
    table={"schema":"p196.declared-post09c8-new-files.v1","source_base":source,"source_target":mid,
        "stages":[stage],"new_files":[row],"counts":{"added":1,"modified":0,"deleted":0,"base_files":len(base),
        "target_files":len(middle)},**{key:[] for key in B.ALIAS_KEYS}}
    pin=whole(S.encoded(table))
    s={"source_base":source,"after_additions":mid,"source_target":end,
       "A":{"table":{"file":"owned-A.json","identity":pin},
            "Root_adoption":{"file":"owned-adoption.json","identity":whole(b"owned A not Root")},
            "source":whole(b"owned source"),"actual":whole(b"owned actual")},
       "M":unit,"source_contract":{"file":"owned-contract.json","identity":whole(b"owned contract")},
       "producer":{"addition_table":prior["selection"]["producer"]["addition_table"],
           "SOURCE":whole(b"owned predecessor source"),"program":whole(b"owned predecessor helper")},
       "normalization":{"schema":"p196.json-byte-whitespace-inverse.v1","minimum_predecessor_whitespace_saving":0,
           "new_compact_A_rows":sum(len(b","+S.compact_encoded(x)[:-1]) for x in table["new_files"]),
           "maximum_new_compact_headers":131072,"conditional_final_bound":S.PUBLICATION_BLOB_CAP}}
    owner=T.owner_from_manifest(initial,whole(before));owner["source"]=source
    return {"selection":s,"raw":initial,"baseline":baseline,
        "trees":{source["commit"]:base,mid["commit"]:middle,end["commit"]:final},
        "A":table,"M":metadata,"profile":S.append_profile(A,s,table),"context":pf["context"],
        "owner":owner,"bodies":bodies,"before_body":before,"after_body":after}

def compose_owned_current(f):
    return S.compose_suffix(A,I,E,L,C,B,Path("."),f["raw"],f["baseline"],f["trees"],
        f["selection"],whole(S.encoded(f["selection"])),f["A"],f["profile"],[],f["M"],
        f["context"],f["owner"],lambda sha,size:f["bodies"][sha])

def history_fixture():
    before={"commit":"a"*40,"tree":"b"*40};after={"commit":"c"*40,"tree":"d"*40}
    values=[b"owned added\n",b"owned original before\n",b"owned original after\n"]
    blobs={whole(v)["git_blob"]:v for v in values}
    columns=["original_path","git_blob","bytes","sha256_or_null","occurrences","logical_subject_path",
        "canonical_path","preservation","alias_source_original_path","status_policy","subject_namespace",
        "historical_event_selectors","archive_record_correspondence"]
    def row(path,value,version,kind,canonical,preservation,sha=None):
        return [path,whole(value)["git_blob"],len(value),sha,[[version,kind]],canonical,canonical,
            preservation,None,"conditional",None,[],None]
    rows=[row("research/new.md",values[0],"after","A","docs/owned/new.md","physical_new_content",whole(values[0])["sha256"]),
        row("research/version.md",values[1],"before","M","docs/owned/before.md","existing_exact_alias"),
        row("research/version.md",values[2],"after","M","docs/owned/after.md","existing_exact_alias"),
        row("research/duplicate.md",values[0],"after","A","docs/owned/new.md","within_intake_exact_alias",whole(values[0])["sha256"])]
    manifest={"schema":"p196.fixed56e947-exact-path-matrix.v1","original_before":before,"original_after":after,
        "mode":"100644","type":"blob","columns":columns,"rows":rows,
        "counts":{"versions":4,"predecessors":1,"physical_new_content":1,"existing_exact_alias":2,"within_intake_exact_alias":1},
        "policies":{"conditional":{"status":"OWNED CONDITIONAL","hypotheses":["not discharged"],"native":False}},
        "historical_event_table":whole(b"owned history event map"),"qualification":"OWNED ONLY"}
    def alias(index):
        r=rows[index];identity={"git_blob":r[1],"bytes":r[2]}
        if r[3] is not None:identity["sha256"]=r[3]
        return {"stage":"owned-matrix","original_path":r[0],"canonical_path":r[6],"mode":"100644","identity":identity}
    coverage=[[0,[["new_files",rows[0][6]]]],[1,[["retained_predecessor_aliases",rows[1][0]]]],
        [2,[["opaque_content_aliases",rows[2][0]]]],[3,[["within_attachment_aliases",rows[3][0]]]]]
    history={"schema":"p196.fixed56e947-row-indexed-historical-provenance.v1",
        "status":"OWNED ONLY","manifest":whole(S.encoded(manifest)),"operations":whole(b"owned operations"),
        "existing_membership":whole(b"owned membership"),"matrix_columns":columns,
        "all_versions_count":4,"all_before_image_count":1,"selected_opaque_row_indices":[2],
        "selected_within_row_indices":[3],"selected_retained_row_indices":[1],
        "omitted_runtime_aliases":[{"matrix_row":1,"selected_same_kind_matrix_row":2,
            "kind":"opaque_content_aliases","reason":"Owned retained version remains explicit."}],
        "coverage_columns":["matrix_row","runtime_selectors"],"complete_obligation_coverage":coverage,
        "complete_before_versions":[{"matrix_row":1,"complete_matrix_row":copy.deepcopy(rows[1]),
                                    "before_occurrences":[["before","M"]]}],
        "inverse_columns":["original_path","mode","type","git_blob","bytes","occurrences_version_snapshot_kind"],
        "complete_original_version_inverse":[[r[0],"100644","blob",r[1],r[2],
            [[v,(before if v=="before" else after)["commit"],k] for v,k in r[4]]] for r in rows],
        "qualification":"OWNED exact schema; no acceptance"}
    table={"stages":[{"name":"owned-matrix"}],"new_files":[{"path":rows[0][6],"mode":"100644","blob":rows[0][1],"bytes":rows[0][2]}],
        "counts":{"original_path_versions":4,"preserved_predecessor_versions":1},
        "opaque_content_aliases":[alias(2)],"within_attachment_aliases":[alias(3)],"retained_predecessor_aliases":[alias(1)]}
    base={rows[i][6]:typed(values[i]) for i in (1,2)}
    target={**base,rows[0][6]:typed(values[0])}
    return {"manifest":manifest,"history":history,"table":table,"base":base,"target":target,"blobs":blobs}

def expand_owned(f,check_membership=True):
    mr=S.encoded(f["manifest"]);f["history"]["manifest"]=whole(mr);hr=S.encoded(f["history"])
    f["table"]["origin_manifest"]=whole(mr)
    f["table"]["historical_version_provenance"]={"identity":whole(hr)}
    view,side,proof=S.expand_indexed_history(A,I,B,f["table"],mr,hr)
    if check_membership:
        B.historical_rows(A,I,f["table"],view,side,f["base"],f["target"],lambda sha,size:f["blobs"][sha])
    return view,side,proof,mr,hr

def fixed_part_body(name):
    index=I.parsed((HERE/"owned-input-parts.json").read_bytes());row=index["records"][name]
    out=[];offset=0
    for number,part in enumerate(row["parts"]):
        raw=(HERE/part["file"]).read_bytes();A.authenticate(raw,part["identity"],"whole owned part")
        text=raw.decode("utf-8");units=len(text.encode("utf-16-le"))//2
        if part["index"]!=number or part["utf16_start"]!=offset or part["utf16_end"]!=offset+units:
            raise AssertionError("EXACT_OWNED_PART_COORDINATES")
        offset+=units;out.append(raw)
    raw=b"".join(out);A.authenticate(raw,row["identity"],"whole owned fixed input")
    return raw

class NormalizedSuffixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.selection=I.parsed((HERE/"normalized-selection.json").read_bytes())

    def prior(self):
        if "prior" not in FIXTURES:FIXTURES["prior"]=predecessor_fixture()
        return copy.deepcopy(FIXTURES["prior"])

    def current(self):
        if "current" not in FIXTURES:FIXTURES["current"]=current_fixture()
        return copy.deepcopy(FIXTURES["current"])

    def test01_exact_inert_selection_and_unchanged_limits(self):
        raw=(HERE/"normalized-selection.json").read_bytes()
        self.assertEqual(S.selected(A,I,raw),self.selection)
        self.assertEqual(S.PUBLICATION_BLOB_CAP,100663296)
        self.assertEqual(S.INPUT_MANIFEST_BOUND,98707651)
        self.assertEqual((S.FILE_CAP,S.TOTAL_CAP,S.INVENTORY_CAP),(201326592,805306368,100000))

    def test02_changed_current_selection_is_not_authenticated(self):
        changed=copy.deepcopy(self.selection);changed["source_target"]["commit"]="0"*40
        with self.assertRaises(Exception):S.selected(A,I,S.encoded(changed))

    def test03_owned_complete_suffix_input_has_nine_exact_outputs(self):
        f=source_scope_fixture();result=check_source_scope(f)
        self.assertEqual(result[1]["input_kind"],"exact-ledger-suffix")
        self.assertEqual(len(result[0]["source_input_files"]),9)

    def test04_old_batch_and_metadata_input_kinds_are_refused(self):
        for kind in ("remaining-ledger-batch","metadata-owner-composition","ledger-append"):
            f=source_scope_fixture();f["binding"]["input_kind"]=kind
            with self.assertRaisesRegex(Exception,"GENUINE_TYPED_SUFFIX_INPUT"):check_source_scope(f)

    def test05_bool_float_and_nonzero_exit_are_not_integer_zero(self):
        for value in (False,0.0,1):
            f=source_scope_fixture();f["data"]["actual_source_process_exit"]=value
            with self.assertRaisesRegex(Exception,"COMPLETE_SUCCESSFUL_TYPED_BATCH_DATA"):check_source_scope(f)

    def test06_missing_current_source_or_DATA_is_refused(self):
        f=source_scope_fixture()
        with self.assertRaises(Exception):
            S.root_input(A,I,f["selection"],whole(S.encoded(f["selection"])),f["self"],
                S.encoded(f["binding"]),b"null",S.encoded(f["source"]),S.encoded(f["contract"]))
        f["source"]["source_program"]=whole(b"another source")
        with self.assertRaisesRegex(Exception,"EXACT_FUTURE_BATCH_SOURCE_ADOPTION"):check_source_scope(f)

    def test07_suffix_case_source_and_all32_names_are_literal(self):
        f=source_scope_fixture();self.assertEqual(f["contract"]["case_suites"]["suffix"]["count"],32)
        selection_before=S.encoded(f["selection"])
        f["contract"]["case_suites"]["suffix"]["methods"][0]="test_changed"
        self.assertEqual(S.encoded(f["selection"]),selection_before)
        with self.assertRaisesRegex(Exception,"LITERAL_PREDECESSOR_SUITE_SOURCE_AND_NAMES"):check_source_scope(f)

    def test08_literal_A_suite_and_runtime_bundle_join_are_required(self):
        f=source_scope_fixture();f["contract"]["case_suites"].pop("literal_A")
        with self.assertRaisesRegex(Exception,"EXACT_BATCH_CASE_SUITE_DOMAIN"):check_source_scope(f)
        f=source_scope_fixture();f["contract"]["bundle_files"]["test_fixed_suffix.py"]=whole(b"changed")
        with self.assertRaisesRegex(Exception,"EXACT_CASE_SOURCE_IN_RUNTIME_BUNDLE"):check_source_scope(f)

    def test09_optional_delivery_suite_has_fixed_source_and_names(self):
        f=source_scope_fixture();self.assertEqual(check_source_scope(f)[2]["case_suites"]["delivery"]["count"],8)
        f["contract"]["case_suites"]["delivery"]["source"]=whole(b"changed delivery")
        with self.assertRaisesRegex(Exception,"LITERAL_PREDECESSOR_SUITE_SOURCE_AND_NAMES"):check_source_scope(f)

    def test10_unknown_suite_is_never_an_implicit_approval(self):
        f=source_scope_fixture();f["contract"]["case_suites"]["foreign"]=copy.deepcopy(f["contract"]["case_suites"]["suffix"])
        with self.assertRaisesRegex(Exception,"EXACT_BATCH_CASE_SUITE_DOMAIN"):check_source_scope(f)

    def test11_original_undeclared_owner_observation_stays_false(self):
        f=source_scope_fixture();f["data"]["suffix_input_custody"]["original_owner_established"]=True
        with self.assertRaisesRegex(Exception,"NO_INVENTED_OWNER_OR_NATIVE_CREDIT"):check_source_scope(f)

    def test12_future_authority_and_guessed_job_are_refused(self):
        f=source_scope_fixture();f["source"]["execution_authority"]={"owned":"not permitted"}
        with self.assertRaisesRegex(Exception,"EXACT_FUTURE_BATCH_SOURCE_ADOPTION"):check_source_scope(f)
        f=source_scope_fixture();f["data"]["suffix_input_custody"]["same_job"]["run_id"]=True
        with self.assertRaisesRegex(Exception,"EXACT_POSITIVE_SAME_JOB"):check_source_scope(f)

    def test13_complete_owned_same_job_source_observations(self):
        f,records=observation_fixture();observed=verify_observations(f,records)
        self.assertEqual(observed["cases"]["suffix"]["count"],32)
        self.assertEqual(observed["later_guard_cases"]["count"],12)

    def test14_stale_source_phase_or_other_job_is_refused(self):
        f,records=observation_fixture()
        rewrite_observation(f,records,"execution.json",lambda x:x["controller_event"].update(run_id=99))
        with self.assertRaisesRegex(Exception,"EXACT_PREDECESSOR_BATCH_EXECUTION"):verify_observations(f,records)

    def test15_nonzero_or_foreign_scope_canonical_gate_is_refused(self):
        f,records=observation_fixture()
        f["data"]["suffix_input_custody"]["canonical_gates"]["physical-migration"]["exit_code"]=1
        rewrite_observation(f,records,"execution.json",
            lambda x:x.update(canonical_gates=f["data"]["suffix_input_custody"]["canonical_gates"]))
        with self.assertRaisesRegex(Exception,"CURRENT_GATE_PASS"):verify_observations(f,records)

    def test16_skipped_suffix_case_is_not_a_complete_suite(self):
        f,records=observation_fixture()
        rewrite_observation(f,records,"suffix-cases.json",lambda x:x.update(skipped=1))
        with self.assertRaisesRegex(Exception,"ALL_REQUIRED_CASES_WITH_NO_FAILURES"):verify_observations(f,records)

    def test17_complete_owned_nine_output_gzip_restore(self):
        f,raw,catalog,source,objects,read=gzip_fixture()
        with tempfile.TemporaryDirectory() as tmp:
            repo=Path(tmp)/"repo";repo.mkdir();out=Path(tmp)/"restored"
            receipt=restore_owned(f,read,repo,out)
            self.assertEqual(receipt["status"],"RESTORED_EXACT_NINE_OUTPUT_SUFFIX")
            for name,body in source.items():self.assertEqual((out/"export"/name).read_bytes(),body)

    def test18_matching_compressed_identity_does_not_bypass_CRC(self):
        f,raw,catalog,source,objects,read=gzip_fixture(True)
        with tempfile.TemporaryDirectory() as tmp:
            repo=Path(tmp)/"repo";repo.mkdir()
            with self.assertRaises(Exception):restore_owned(f,read,repo,Path(tmp)/"restored")

    def test19_noncontiguous_gzip_parts_are_refused(self):
        f,raw,catalog,source,objects,read=gzip_fixture()
        catalog["files"][0]["parts"][0]["offset"]=1
        bridge=f["data"]["suffix_input_custody"];bridge["git_custody"]["catalog"]=whole(S.encoded(catalog))
        _,_,contract,_,custody,expected=check_source_scope(f)
        with self.assertRaisesRegex(Exception,"EXACT_GZIP_PART_PATH_OFFSET_AND_BOUND"):
            S.catalog_members(A,I,M,S.encoded(catalog),custody,expected,contract,f["data"])

    def test20_extra_actual_custody_leaf_is_refused(self):
        f,raw,catalog,source,objects,read=gzip_fixture()
        def extra(repo,argv,cap):
            if argv[0]=="ls-tree":
                value=read(repo,argv,cap)
                return value+("100644 blob %s 1\textra.txt\0"%whole(b"x")["git_blob"]).encode()
            return read(repo,argv,cap)
        with tempfile.TemporaryDirectory() as tmp:
            repo=Path(tmp)/"repo";repo.mkdir()
            with self.assertRaises(Exception):restore_owned(f,extra,repo,Path(tmp)/"restored")

    def test21_complete_prior_three_stage_and_source_body_inverse(self):
        f=self.prior();initial,owner,proof=verify_predecessor(f)
        self.assertEqual(initial,f["raws"]["continued.manifest.json"])
        self.assertTrue(proof["whole_three_stage_inverse"])
        self.assertFalse(owner["original_owner_established"])

    def test22_missing_ninth_predecessor_output_is_refused(self):
        f=self.prior();f["raws"].pop("tree-proof.json")
        with self.assertRaisesRegex(Exception,"COMPLETE_NINE_ORIGINAL_OUTPUT_DOMAIN"):verify_predecessor(f)

    def test23_predecessor_stage_order_cannot_be_relabelled(self):
        f=self.prior()
        change_output(f,"continuation.patches.json",lambda x:x["stages"].reverse())
        with self.assertRaisesRegex(Exception,"EXACT_PRIOR_THREE_STAGE_DOMAIN"):verify_predecessor(f)

    def test24_complete_prior_source_body_corruption_is_refused(self):
        f=self.prior()
        change_output(f,"source-pairs.jsonl",lambda x:x.update(complete_after_utf8=x["complete_after_utf8"]+" "))
        with self.assertRaises(Exception):verify_predecessor(f)

    def test25_prior_owner_raw_row_identity_is_required(self):
        f=self.prior();wrong=whole(b"wrong")
        change_output(f,"row-accounting.json",
            lambda x:x["final_established_owner"]["owners"]["new_files"][0].update(raw_row_identity=wrong))
        change_output(f,"continuation-report.json",
            lambda x:x["final_established_owner"]["owners"]["new_files"][0].update(raw_row_identity=wrong))
        with self.assertRaisesRegex(Exception,"COMPLETE_CURRENT_OWNER_RAW_BYTES"):verify_predecessor(f)

    def test26_prior_native_or_false_old_bytes_credit_is_refused(self):
        for field,value in (("native_acceptance",{"invalid":True}),("whole_old_bytes_preserved",True)):
            f=self.prior();change_output(f,"continuation-report.json",lambda x:x.update({field:value}))
            with self.assertRaises(Exception):verify_predecessor(f)

    def test27_prior_complete_historical_status_receipt_is_required(self):
        f=self.prior()
        change_output(f,"tree-proof.json",lambda x:x["complete_historical_versions"][0].update(predecessors=6))
        with self.assertRaisesRegex(Exception,"WHOLE_PRIOR_SUFFIX_HISTORY_DOMAIN"):verify_predecessor(f)

    def test28_current_actual_M256_full4362_byte_inverse(self):
        table=I.parsed((HERE/"tables/M248256.json").read_bytes())
        before=(HERE/"fixtures/M-before.json").read_bytes();after=(HERE/"fixtures/M-after.json").read_bytes()
        patch=S.language_inverse(A,I,E,L,C,table,before,after,self.selection["M"])
        self.assertEqual(len(patch["new"].encode("utf-8")),4362)
        self.assertEqual(L.restore_edits(after,[patch]),before)

    def test29_old_metadata_transition_cannot_run_as_M256(self):
        f=T.suffix_fixture()
        with self.assertRaisesRegex(Exception,"FINITE_PHYSICAL_LANGUAGE_STEP"):
            S.language_inverse(A,I,E,L,C,f["M"],f["before_body"],f["after_body"],f["selection"]["M"])

    def test30_complete_owned_A_M_format_and_whole_predecessor_inverse(self):
        f=self.current();final,stages,accounts,pair,readings,owner,fit,key,lexical=compose_owned_current(f)
        self.assertEqual([x["kind"] for x in stages],["A","M","provenance","format"])
        self.assertTrue(S.normalized_staged_inverse(A,I,E,L,B,f["raw"],final,stages))
        self.assertTrue(lexical["owner_values_literal"]);self.assertFalse(owner["new_registration_performed"])
        self.assertLessEqual(len(final),100663296)

    def test31_foreign_or_missing_established_owner_is_refused(self):
        f=self.current();f["owner"]["owner_category"]="baseline"
        with self.assertRaisesRegex(Exception,"ONLY_ESTABLISHED_NEW_OWNER_CONTINUES"):compose_owned_current(f)

    def test32_wrong_companion_whole_body_is_refused(self):
        f=self.current()
        with self.assertRaises(Exception):
            B.companion_membership(A,f["selection"]["M"],f["trees"][f["selection"]["after_additions"]["commit"]],
                f["trees"][f["selection"]["source_target"]["commit"]],lambda sha,size:b"wrong")

    def test33_changed_owner_replacement_growth_is_refused(self):
        f=self.current()
        needle=b'"path": "docs/audit/documentation_language_exceptions.json"'
        self.assertIn(needle,f["raw"])
        f["raw"]=f["raw"].replace(needle,b'"path" : "docs/audit/documentation_language_exceptions.json"',1)
        f["owner"]=T.owner_from_manifest(f["raw"],f["selection"]["M"]["before"])
        with self.assertRaisesRegex(Exception,"ZERO_GROWTH_ESTABLISHED_OWNER_REPLACEMENT"):compose_owned_current(f)

    def test34_insufficient_measured_predecessor_saving_is_refused(self):
        f=self.current();f["selection"]["normalization"]["minimum_predecessor_whitespace_saving"]=len(f["raw"])+1
        with self.assertRaisesRegex(Exception,"MEASURED_PREDECESSOR_SAVING_FLOOR"):compose_owned_current(f)

    def test35_measured_manifest_cap_is_exact96MiB(self):
        raw=b"x"*100663296
        self.assertEqual(B.publication_fit(raw)["remaining_blob_bytes"],0)
        with self.assertRaisesRegex(Exception,"FINAL_MANIFEST_MEASURED_96_MIB_LIMIT"):B.publication_fit(raw+b"x")

    def test36_complete_new_headers_share_one128KiB_bound(self):
        self.assertLess(S.compact_new_provenance_bytes({"a":"x"*65000,"b":"y"*65000},["a","b"]),131072)
        with self.assertRaisesRegex(Exception,"WHOLE_NEW_COMPACT_HEADERS_BOUNDED_128_KIB"):
            S.compact_new_provenance_bytes({"a":"x"*70000,"b":"y"*70000},["a","b"])

    def test37_format_keeps_string_whitespace_escapes_and_unicode(self):
        value={"a":" \t\r\n lambda \u03bb quote \" slash \\ ","n":[True,False,None,1,1.0,-0.0]}
        raw=S.encoded(value);after,inv=S.whitespace_normalize(A,I,raw)
        self.assertEqual(S.whitespace_restore(A,I,after,inv),raw)
        self.assertEqual(I.parsed(after),value)
        self.assertIn(b"lambda ",after)

    def test38_format_restores_leading_trailing_and_CRLF_bytes(self):
        raw=b"\r\n  "+S.encoded({"a":[1,2,3]}).replace(b"\n",b"\r\n")+b"\t "
        after,inv=S.whitespace_normalize(A,I,raw)
        self.assertEqual(S.whitespace_restore(A,I,after,inv),raw)

    def test39_inverse_gap_order_is_strict(self):
        after,inv=S.whitespace_normalize(A,I,S.encoded({"a":[1,2]}))
        self.assertGreater(len(inv["gaps"]),1)
        inv["gaps"][1][0]=inv["gaps"][0][0]
        with self.assertRaisesRegex(Exception,"ORDERED_FORMAT_GAPS"):S.whitespace_restore(A,I,after,inv)

    def test40_inverse_gap_cannot_split_UTF8(self):
        after,inv=S.whitespace_normalize(A,I,S.encoded({"a":"\u03bb"}))
        inv["gaps"]=[[after.index("\u03bb".encode())+1,0]]
        inv["dictionary"]=[" "]
        with self.assertRaisesRegex(Exception,"FORMAT_UTF8_BOUNDARY"):S.whitespace_restore(A,I,after,inv)

    def test41_inverse_dictionary_cannot_have_unused_entries(self):
        after,inv=S.whitespace_normalize(A,I,S.encoded({"a":1}))
        inv["dictionary"].append("\t\t\t")
        with self.assertRaisesRegex(Exception,"NO_UNUSED_FORMAT_DICTIONARY"):S.whitespace_restore(A,I,after,inv)

    def test42_inverse_whole_before_and_after_identities_are_checked(self):
        after,inv=S.whitespace_normalize(A,I,S.encoded({"a":1}))
        bad=copy.deepcopy(inv);bad["before"]["sha256"]="0"*64
        with self.assertRaises(Exception):S.whitespace_restore(A,I,after,bad)
        with self.assertRaises(Exception):S.whitespace_restore(A,I,after+b" ",inv)

    def test43_format_finite_file_and_gap_bounds(self):
        with mock.patch.object(S,"FILE_CAP",8):
            with self.assertRaisesRegex(Exception,"FORMAT_INPUT_FILE_CAP"):
                S.whitespace_normalize(A,I,b'{"owned":123}')
        after,inv=S.whitespace_normalize(A,I,b'{"a":1}')
        inv["gaps"]=[None]*4000001
        with self.assertRaisesRegex(Exception,"FINITE_FORMAT_GAP_DOMAIN"):S.whitespace_restore(A,I,after,inv)

    def test44_format_coordinates_are_integer_not_bool_or_float(self):
        after,inv=S.whitespace_normalize(A,I,S.encoded({"a":1}))
        for value in (False,0.0):
            bad=copy.deepcopy(inv);bad["gaps"][0][0]=value
            with self.assertRaisesRegex(Exception,"TYPED_FORMAT_GAP"):S.whitespace_restore(A,I,after,bad)

    def test45_format_never_repairs_invalid_or_duplicate_JSON(self):
        for raw in (b'{"a":1,"a":2}',b'{"a":NaN}',b'{"a":"unterminated}'):
            with self.assertRaises(Exception):S.whitespace_normalize(A,I,raw)

    def test46_owner_lexical_witnesses_use_actual_UTF8_offsets(self):
        f=self.current();final,stages,accounts,pair,readings,owner,fit,key,lexical=compose_owned_current(f)
        before=S.whitespace_restore(A,I,final,stages[-1]["inverse"])
        for witness,body in zip(lexical["witnesses"],(before,final)):
            raw=body[witness["utf8_start"]:witness["utf8_end"]]
            self.assertEqual(raw,witness["complete_utf8"].encode("utf-8"))
            self.assertEqual(whole(raw),witness["raw_row_identity"])
        self.assertEqual(owner["input_ledger"],whole(final))

    def test47_stale_owner_raw_witness_cannot_survive_format(self):
        f=self.current();after,inv=S.whitespace_normalize(A,I,f["raw"])
        f["owner"]["owners"]["new_files"][0]["raw_row_identity"]=whole(b"stale")
        with self.assertRaisesRegex(Exception,"EXACT_PRIOR_OWNER_RAW_ROW"):
            S.lexical_owner(A,I,E,L,C,Path("."),f["raw"],after,f["owner"],f["selection"]["M"]["before"],
                            f["selection"]["source_base"])

    def test48_all_real11495_matrix_rows_and38_before_images_invert(self):
        table=I.parsed(fixed_part_body("table"));mr=fixed_part_body("manifest");hr=fixed_part_body("history")
        view,side,proof=S.expand_indexed_history(A,I,B,table,mr,hr)
        self.assertEqual((len(view["rows"]),len(view["retained_predecessor_versions"]),len(side["omitted_runtime_aliases"])),(11495,38,3))
        self.assertEqual(S.restore_indexed_history(A,I,view,side,proof),(mr,hr))
        self.assertEqual(len(table["new_files"]),3296)

    def test49_wrong_matrix_columns_are_refused(self):
        f=history_fixture();f["manifest"]["columns"][0]="renamed_original"
        with self.assertRaisesRegex(Exception,"EXACT_ORIGINAL_MATRIX_SCHEMA"):expand_owned(f)

    def test50_missing_matrix_cell_is_refused(self):
        f=history_fixture();f["manifest"]["rows"][0].pop()
        with self.assertRaisesRegex(Exception,"COMPLETE_TYPED_MATRIX_ROW"):expand_owned(f)

    def test51_missing_complete_before_version_is_refused(self):
        f=history_fixture();f["history"]["complete_before_versions"]=[]
        with self.assertRaisesRegex(Exception,"ALL_COMPLETE_BEFORE_ROWS"):expand_owned(f)

    def test52_omitted_or_reordered_coverage_index_is_refused(self):
        f=history_fixture();f["history"]["complete_obligation_coverage"][1][0]=2
        with self.assertRaisesRegex(Exception,"EVERY_ORDERED_COVERAGE_INDEX"):expand_owned(f)

    def test53_wrong_runtime_alias_selector_is_refused(self):
        f=history_fixture();f["history"]["complete_obligation_coverage"][1][1][0][0]="opaque_content_aliases"
        with self.assertRaisesRegex(Exception,"EXACT_HISTORICAL_RUNTIME_SELECTORS"):expand_owned(f)

    def test54_original_snapshot_occurrence_inverse_is_required(self):
        f=history_fixture();f["history"]["complete_original_version_inverse"][1][-1][0][1]="0"*40
        with self.assertRaisesRegex(Exception,"ALL_ORIGINAL_PATH_MODE_SIZE_SNAPSHOT_INVERSES"):expand_owned(f)

    def test55_omitted_and_selected_versions_cannot_be_the_same(self):
        f=history_fixture();f["history"]["omitted_runtime_aliases"][0]["selected_same_kind_matrix_row"]=1
        with self.assertRaisesRegex(Exception,"EXACT_OMITTED_AND_SELECTED_INDICES"):expand_owned(f)

    def test56_opaque_null_SHA_never_becomes_measured_SHA(self):
        f=history_fixture();view,side,proof,mr,hr=expand_owned(f)
        self.assertNotIn("sha256",view["rows"][1]["original_identity"])
        self.assertEqual(view["rows"][0]["original_identity"]["sha256"],whole(b"owned added\n")["sha256"])
        f["manifest"]["rows"][0][3]="not-a-SHA"
        with self.assertRaisesRegex(Exception,"EXACT_MATRIX_IDENTITY"):expand_owned(f)

    def test57_all_status_policies_and_hypotheses_remain_literal(self):
        f=history_fixture();view,side,proof,mr,hr=expand_owned(f)
        self.assertEqual(view["compact_metadata"]["policies"],f["manifest"]["policies"])
        self.assertEqual(view["rows"][1]["status_policy"],"conditional")
        self.assertFalse(proof["legacy_dictionary_acceptance_inferred"])
        self.assertIsNone(proof["native_acceptance"])

    def test58_whole_history_inverse_refuses_changed_original_bytes(self):
        f=history_fixture();view,side,proof,mr,hr=expand_owned(f)
        proof["original_compact_bodies"]["history_utf8"]+=" "
        with self.assertRaises(Exception):S.restore_indexed_history(A,I,view,side,proof)

    def test59_current_real_sidecar_and_language_boundaries_are_explicit(self):
        self.assertEqual(self.selection["A_additions"],3296)
        self.assertEqual(self.selection["M"]["counts"],{"before":248,"added":8,"after":256})
        self.assertEqual(self.selection["producer"]["manifest_stages"],["A","M","provenance"])
        self.assertIsNone(self.selection["Root_DATA"]);self.assertIsNone(self.selection["execution_authority"])

    def test60_regular_input_fresh_output_and_exact_domain_guards(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/"ordinary").write_bytes(b"owned");(root/"link").symlink_to(root/"ordinary")
            with self.assertRaisesRegex(Exception,"SYMLINK_INPUT"):S.read_file(root/"link")
            with mock.patch.dict(S.STATE,{"outputs":{}},clear=True):
                S.emit(A,root,"input.manifest.json",b"owned")
                with self.assertRaisesRegex(Exception,"EXACT_UNIQUE_OUTPUT"):
                    S.emit(A,root,"input.manifest.json",b"again")

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--result",required=True);args=parser.parse_args()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(NormalizedSuffixTests)
    if suite.countTestCases()!=60:raise RuntimeError("EXACT60_NORMALIZED_SUFFIX_BOUNDARY_CASES")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":S.SCHEMA+".owned-fixtures","status":"PASS" if result.wasSuccessful() else "FAIL",
        "cases":60,"ran":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
        "skipped":len(result.skipped),"fixture_names":unittest.defaultTestLoader.getTestCaseNames(NormalizedSuffixTests),
        "synthetic_DATA_is_not_genuine_admission":True,"current_production_input_admitted":False,
        "original_requests":0,"native_commands":0}
    with Path(args.result).open("xb") as stream:stream.write(I.encoded(record))
    return 0 if result.wasSuccessful() and result.testsRun==60 and not result.skipped else 1

if __name__=="__main__":
    raise SystemExit(main())
