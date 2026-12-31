#!/usr/bin/env python3
"""Owned suffix boundary fixtures. No synthetic record is a genuine Root approval."""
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
spec=importlib.util.spec_from_file_location("owned_fixed_suffix",HERE/"continue_fixed_suffix.py")
S=importlib.util.module_from_spec(spec);spec.loader.exec_module(S)
A,I,E,L,C,B,M,R=S.load_libraries(HERE)

def typed(raw):
    pin=A.identity(raw)
    return {"mode":"100644","git_blob":pin["git_blob"],"bytes":pin["bytes"]}

def whole(raw):
    return A.identity(raw)

def language_fixture():
    original={"schema":1,"exceptions":[{"owned":i} for i in range(225)],
              "embedded_evidence":{"status":"OWNED CONDITIONAL FIXTURE","text":"literal lambda \u03bb"}}
    current=I.encoded(original);plans=[];bodies={whole(current)["git_blob"]:current}
    all_readings={}
    for number,(before,added,after) in enumerate(((225,1,226),(226,4,230),(230,5,235),(235,5,240))):
        rows=[];originals=[];companions=[]
        for index in range(before+1,after+1):
            path="research/owned/source-%03d.md"%index
            companion="research/owned/source-%03d.en.md"%index
            raw=("owned source %d conditional\n"%index).encode()
            english=("owned complete English reading %d\n"%index).encode()
            all_readings[path]=raw;all_readings[companion]=english
            bodies[whole(raw)["git_blob"]]=raw;bodies[whole(english)["git_blob"]]=english
            rows.append({"path":path,"sha256":whole(raw)["sha256"],"english_companion":companion,
                         "reason":"OWNED FIXTURE; no research claim."})
            originals.append({"path":path,"identity":whole(raw)})
            companions.append({"path":companion,"identity":whole(english)})
        offset=current.index(b"\n  ],")
        inserted=",\n    "+",\n    ".join(E.row_text(row) for row in rows)
        patch={"offset":offset,"old":"","new":inserted}
        newer=E.forward(current,[patch])
        plan={"name":"M%d-%d"%(before,after),"counts":{"before":before,"added":added,"after":after},
              "before":whole(current),"after":whole(newer),"patch":patch,
              "exact_exception_additions":rows,"originals":originals,"companions":companions,
              "plan":{"file":"owned-plan-%d.json"%number,"identity":whole(("owned-plan-%d"%number).encode())}}
        plans.append(plan);bodies[whole(newer)["git_blob"]]=newer;current=newer
    return plans,bodies,all_readings

def metadata_table(before_tree,after_tree,source_base,source_target,unit,name):
    bp,ap=unit["before"],unit["after"]
    return {"schema":"p196.declared-exact-metadata-transition.v1","stage":name,
        "source_base":source_base,"source_target":source_target,"ordered_parents":[source_base["commit"]],
        "new_files":[],"removed_files":[],"modified_files":[{"path":B.LANGUAGE,"status":"M",
            "before":{"mode":"100644","type":"blob","sha":bp["git_blob"],"size":bp["bytes"]},
            "after":{"mode":"100644","type":"blob","sha":ap["git_blob"],"size":ap["bytes"]},
            "before_identity":bp,"after_identity":ap}],
        "counts":{"added":0,"modified":1,"deleted":0,"base_files":len(before_tree),"target_files":len(after_tree)},
        "whole_before":bp,"whole_after":ap,
        "whole_byte_inverse":{"utf8_offset":unit["patch"]["offset"],"insert_utf8":unit["patch"]["new"],
                             "insert_identity":whole(unit["patch"]["new"].encode())},
        "exact_exception_additions":unit["exact_exception_additions"],
        "exception_counts":copy.deepcopy(unit["counts"])}

def owner_from_manifest(raw,subject):
    text,doc,locations,_,_=E.parse_manifest(raw)
    migration=L.PhysicalMigration(Path("."),doc)
    selected=C.selected_rows(doc,locations,text,migration,B.LANGUAGE)
    return {"owner_category":"new_files","owner_established":True,"original_path":B.LANGUAGE,
            "current_subject":subject,"source":{"commit":"a"*40,"tree":"b"*40},"input_ledger":whole(raw),
            "owners":{key:[{"pointer":r["pointer"],"row":r["row"],
                            "raw_row_identity":whole(r["raw"])} for r in rows]
                      for key,rows in selected.items()},
            "original_owner_category":"undeclared","original_owner_established":False,
            "new_registration_performed":False}

def batch_fixture():
    plans,bodies,readings=language_fixture()
    language=plans[0]["before"]
    original_body=b"owned baseline\n";bodies[whole(original_body)["git_blob"]]=original_body
    baseline={"research/original.txt":typed(original_body),**{p:typed(v) for p,v in readings.items()}}
    row={"path":B.LANGUAGE,"mode":"100644","blob":language["git_blob"],"bytes":language["bytes"],
         "sha256":language["sha256"],"reason":"OWNED previously established metadata row."}
    document={"schema_version":1,"base_commit":A.BASELINE,
        "moves":[{"old_path":"research/original.txt","new_path":"research/canonical.txt",
                  "old_blob":whole(original_body)["git_blob"],"new_blob":whole(original_body)["git_blob"],
                  "old_mode":"100644","new_mode":"100644","reason":"Owned unchanged move."}],
        "edits":[],"new_files":[row],B.PRESERVED:{"status":"OWNED_227_HISTORY_NOT_AN_APPROVAL"},
        B.OLD_METADATA_KEY:{"status":"OWNED_PREVIOUS_FOUR_M_NOT_EXECUTED"},
        "other_evidence":{"failed_attempt":True,"hypotheses":["owned only"],"text":"lambda \u03bb"}}
    raw=I.encoded(document)
    base={**{p:typed(v) for p,v in readings.items()},"research/canonical.txt":typed(original_body),
          B.LANGUAGE:typed(bodies[language["git_blob"]]),B.MANIFEST:typed(raw)}
    sources=[{"commit":c*40} for c in ("a","b","c","d")]
    sources[0]["tree"]=I.hierarchy_hash(base)
    first={**base,B.LANGUAGE:typed(bodies[plans[0]["after"]["git_blob"]])}
    sources[1]["tree"]=I.hierarchy_hash(first)
    added_body=b"owned added proof status\n";bodies[whole(added_body)["git_blob"]]=added_body
    atarget={**first,"research/new.txt":typed(added_body)}
    sources[2]["tree"]=I.hierarchy_hash(atarget)
    final={**atarget,B.LANGUAGE:typed(bodies[plans[-1]["after"]["git_blob"]])}
    sources[3]["tree"]=I.hierarchy_hash(final)
    tail={"name":"M226-240","counts":{"before":226,"added":14,"after":240},
          "before":plans[1]["before"],"after":plans[-1]["after"],
          "patch":{"offset":plans[1]["patch"]["offset"],"old":"","new":"".join(p["patch"]["new"] for p in plans[1:])},
          "exact_exception_additions":[r for p in plans[1:] for r in p["exact_exception_additions"]],
          "originals":[r for p in plans[1:] for r in p["originals"]],
          "companions":[r for p in plans[1:] for r in p["companions"]]}
    t0=metadata_table(base,first,sources[0],sources[1],plans[0],"owned-M5")
    t1=metadata_table(atarget,final,sources[2],sources[3],tail,"owned-tail")
    # Exercise the existing M5 count shape, which omits a redundant added field.
    del t0["exception_counts"]["added"]
    addition={"path":"research/new.txt","blob":whole(added_body)["git_blob"],"mode":"100644",
              "bytes":len(added_body),"sha256":whole(added_body)["sha256"],
              "reason":"Owned exact A addition.","post09c8_stage":"owned-A"}
    stage={"name":"owned-A","before_commit":sources[1]["commit"],"before_tree":sources[1]["tree"],
           "after_commit":sources[2]["commit"],"after_tree":sources[2]["tree"],"added":1}
    combined={"schema":"p196.declared-post09c8-new-files.v1","source_base":sources[1],"source_target":sources[2],
              "stages":[stage],"new_files":[addition],
              "counts":{"added":1,"modified":0,"deleted":0,"base_files":len(first),"target_files":len(atarget)},
              **{key:[] for key in B.ALIAS_KEYS}}
    table_pin=whole(I.encoded(combined))
    profile=B.source_profile(A,combined,table_pin,whole(b"owned contract"),[])
    selection={"source_base":sources[0],"source_target":sources[3],"language_plans":plans,
               "combined_table":{"file":"owned-table.json","identity":table_pin}}
    table_items=[]
    for number,(unit,table) in enumerate(((plans[0],t0),(tail,t1))):
        selected={"table":{"file":"owned-M%d.json"%number,"identity":whole(I.encoded(table))},
                  "Root_adoption":{"file":"owned-adoption%d.json"%number,"identity":whole(b"owned synthetic adoption")}}
        table_items.append({"selection":unit,"owner_selection":selected,"table":table})
    trees={sources[0]["commit"]:base,sources[1]["commit"]:first,
           sources[2]["commit"]:atarget,sources[3]["commit"]:final}
    return {"plans":plans,"bodies":bodies,"baseline":baseline,"raw":raw,"document":document,
        "trees":trees,"sources":sources,"components":[{"table_pin":table_pin,"Root_adoption":whole(b"owned A adoption")}],
        "combined":combined,"profile":profile,"language":table_items,"selection":selection,
        "owner":owner_from_manifest(raw,language),
        "context":{"Root_DATA_adoption":whole(b"OWNED DATA; not genuine"),"owned_fixture":True}}

def compose_owned(f):
    with mock.patch.dict(B.CONFIG,{"language_steps":f["plans"]}):
        return B.compose_batch(A,I,E,L,C,Path("."),f["raw"],f["baseline"],f["trees"],
            f["selection"],f["components"],f["combined"],f["profile"],[],
            f["language"],f["context"],f["owner"],lambda sha,size:f["bodies"][sha])

def phase(label,stdout=b"owned stdout\n",stderr=b""):
    value={"label":label,"exit_code":0,"status":"PASS","failure":None,"spawn_outcome":"PROCESS_RETURNED",
           "stream_complete":True,"overflow":False,"cleanup":{"complete":True,"survivors":[],"errors":[]},
           "streams":{name:{"path":"/owned/phases/"+label+"."+name,"identity":whole(raw)}
                      for name,raw in (("stdout",stdout),("stderr",stderr))}}
    return I.encoded(value),stdout,stderr



def source_scope_fixture():
    s=I.parsed((HERE/"suffix-selection.json").read_bytes())
    producer=s["producer"];q=whole(b"OWNED fixture identity, not an authority")
    suites={name:{"count":producer["required_actual_cases"][name],"source":row["source"],
                   "methods":row["methods"]} for name,row in producer["exact_case_suites"].items()}
    contract={"schema":S.PREDECESSOR_SCHEMA+".execution-contract","source":producer["SOURCE"],
        "helper":producer["program"],"selection":producer["selection"],"source_target":producer["source_target"],
        "output_files":sorted(S.INPUTS),"execution_authority":None,
        "wrapper_SOURCE":q,"wrapper_Root_SOURCE":q,"specification":q,
        "bundle_files":{"batch_ledger.py":producer["program"],"selection.json":producer["selection"],
             "test_batch_ledger.py":suites["batch"]["source"],
             "test_append_accepted_ledger.py":suites["literal_A"]["source"],
             "test_materialize_batch_inputs.py":suites["delivery"]["source"]},
        "case_suites":suites,"guard":producer["guard"],"owned_fixture_not_authority":True}
    source={"author":"/root","status":"ACCEPTED_SOURCE_ONLY","producer_SOURCE":producer["SOURCE"],
        "source_program":producer["program"],"selection":producer["selection"],
        "execution_contract":whole(S.encoded(contract)),"native_acceptance":None,"execution_authority":None,
        "qualification":"OWNED SYNTHETIC FIXTURE; never a genuine Root source approval."}
    files={name:whole(("owned "+name+"\n").encode()) for name in S.INPUTS}
    observations={"execution.json":q,"Root-controls.json":q,"candidate.json":q,"candidate-commit.raw":q,
                  "batch-phase.json":q,"batch-stdout.txt":q,"batch-stderr.txt":q}
    for name in suites:
        observations.update({name+"-cases.json":q,name+"-cases-phase.json":q,
                             name+"-cases-stdout.txt":q,name+"-cases-stderr.txt":q})
    candidate={"commit":"a"*40,"tree":"b"*40};custody_tuple={"commit":"c"*40,"tree":"d"*40}
    expected={**files,**{"observations/"+name:pin for name,pin in observations.items()}}
    custody={"candidate":candidate,"custody":custody_tuple,"catalog":q,
        "catalog_files":len(expected),"catalog_parts":len(expected),
        "selected_files":{name:{"catalog_path":"owned/"+name,"identity":pin} for name,pin in expected.items()}}
    bridge={"schema":S.SCHEMA+".batch-input","consumed_source":producer["SOURCE"],
        "selection":producer["selection"],"helper":producer["program"],"owned_cases_complete":True,
        "required_actual_cases":producer["required_actual_cases"],"original_owner_category":"undeclared",
        "original_owner_established":False,"new_registration_performed":False,"original_four_M_reexecuted":False,
        "native_acceptance":None,"same_job":{"run_id":1,"run_attempt":1,"job_id":2,"activation_commit":"e"*40},
        "source_observations":observations,"git_custody":custody,"previous_DATA":q}
    bridge["guard_observation"]={"same_job":bridge["same_job"],"source":producer["guard"]["source"],
        "count":12,"passed":12,"successful":True,"methods":producer["guard"]["methods"],
        "failures":0,"errors":0,"skips":0,"evidence":q}
    data={"schema":"p196.Root-ledger-input-DATA.v1","status":"ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT",
        "author":"/root","input_kind":"remaining-ledger-batch","source_program":producer["program"],
        "producer_SOURCE":producer["SOURCE"],"producer_SOURCE_adoption":whole(S.encoded(source)),
        "producer_execution_contract":whole(S.encoded(contract)),"source_base":producer["source_base"],
        "source_target":s["source_base"],"actual_source_process_exit":0,"actual_source_process_complete":True,
        "native_acceptance":None,"execution_authority":None,"source_input_files":files,
        "current_successful_input":files["batched.manifest.json"],"batch_input_custody":bridge,
        "actual_candidate":candidate,"actual_custody":custody_tuple,"previous_DATA":q,
        "qualification":"OWNED SYNTHETIC FIXTURE; never a genuine Root DATA decision."}
    binding={"schema":"p196.ledger-append.input-binding.v1","status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT",
        "input_kind":"remaining-ledger-batch","profile":whole(S.encoded(s)),"suffix_program":q,
        "source_base":s["source_base"],"source_target":s["source_target"],"execution_authority":None,
        "Root_DATA_adoption":whole(S.encoded(data)),"producer_SOURCE_adoption":whole(S.encoded(source)),
        "producer_execution_contract":whole(S.encoded(contract)),"source_input_files":files,
        "current_successful_input":files["batched.manifest.json"]}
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

def suffix_fixture():
    old=batch_fixture()
    final,_,_,_,_,owner,_,_=compose_owned(old)
    source=copy.deepcopy(old["sources"][-1]);base=copy.deepcopy(old["trees"][source["commit"]])
    language_before=old["bodies"][old["plans"][-1]["after"]["git_blob"]]
    rows=[];originals=[];companions=[];bodies=dict(old["bodies"])
    for number in range(241,249):
        path="research/suffix/owned-%d.md"%number;english=path[:-3]+".en.md"
        first=("owned conditional original%d\n"%number).encode();second=("owned complete English%d\n"%number).encode()
        bodies[whole(first)["git_blob"]]=first;bodies[whole(second)["git_blob"]]=second
        base[path]=typed(first);base[english]=typed(second)
        rows.append({"path":path,"sha256":whole(first)["sha256"],"english_companion":english,"reason":"OWNED ONLY"})
        originals.append({"path":path,"identity":whole(first)});companions.append({"path":english,"identity":whole(second)})
    source["tree"]=I.hierarchy_hash(base)
    # Reading witnesses are present at both suffix trees and in the owned baseline;
    # they introduce no undeclared ledger addition.
    baseline=dict(old["baseline"])
    for row in originals+companions:
        baseline[row["path"]]=base[row["path"]]
    add_raw=b"owned suffix addition\n";bodies[whole(add_raw)["git_blob"]]=add_raw
    middle={**base,"research/suffix/new.txt":typed(add_raw)}
    mid={"commit":"8"*40,"tree":I.hierarchy_hash(middle)}
    offset=language_before.index(b"\n  ],")
    insertion=",\n    "+",\n    ".join(E.row_text(x) for x in rows)
    patch={"offset":offset,"old":"","new":insertion}
    language_after=E.forward(language_before,[patch]);bodies[whole(language_after)["git_blob"]]=language_after
    target={**middle,S.LANGUAGE:typed(language_after)}
    end={"commit":"9"*40,"tree":I.hierarchy_hash(target)}
    unit={"name":"M240-248","counts":{"before":240,"added":8,"after":248},
        "before":whole(language_before),"after":whole(language_after),"patch":patch,
        "exact_exception_additions":rows,"originals":originals,"companions":companions,
        "plan":{"file":"owned-plan.json","identity":whole(b"owned M plan")}}
    table=metadata_table(middle,target,mid,end,unit,"owned-M240248")
    added={"path":"research/suffix/new.txt","mode":"100644","blob":whole(add_raw)["git_blob"],
           "bytes":len(add_raw),"sha256":whole(add_raw)["sha256"],
           "reason":"Owned exact A addition.","post09c8_stage":"owned-suffix-A"}
    stage={"name":"owned-suffix-A","before_commit":source["commit"],"before_tree":source["tree"],
           "after_commit":mid["commit"],"after_tree":mid["tree"],"added":1}
    a={"schema":"p196.declared-post09c8-new-files.v1","source_base":source,"source_target":mid,
       "stages":[stage],"new_files":[added],"counts":{"added":1,"modified":0,"deleted":0,
        "base_files":len(base),"target_files":len(middle)},**{key:[] for key in B.ALIAS_KEYS}}
    apin=whole(S.encoded(a));unit["table"]={"file":"owned-M.json","identity":whole(S.encoded(table))}
    unit["Root_adoption"]={"file":"owned-M-Root.json","identity":whole(b"owned M, not Root")}
    s={"source_base":source,"after_additions":mid,"source_target":end,
       "A":{"table":{"file":"owned-A.json","identity":apin},
            "Root_adoption":{"file":"owned-A-Root.json","identity":whole(b"owned A, not Root")},
            "source":whole(b"owned source"),"actual":whole(b"owned actual")},
       "M":unit,"source_contract":{"file":"owned-contract.json","identity":whole(b"owned contract")},
       "producer":{"combined_table":old["profile"]["table"],"SOURCE":whole(b"owned batch SOURCE"),
                   "program":whole(b"owned batch program")}}
    owner=owner_from_manifest(final,whole(language_before));owner["source"]=source
    profile=S.append_profile(A,s,a)
    context={"Root_DATA_adoption":whole(b"OWNED DATA not a real decision"),
             "binding":whole(b"OWNED binding not an authority"),"owned_fixture":True}
    return {"selection":s,"raw":final,"baseline":baseline,"trees":{source["commit"]:base,mid["commit"]:middle,end["commit"]:target},
        "A":a,"M":table,"profile":profile,"context":context,"owner":owner,"bodies":bodies,
        "before_body":language_before,"after_body":language_after}

def compose_suffix_owned(f):
    return S.compose_suffix(A,I,E,L,C,B,Path("."),f["raw"],f["baseline"],f["trees"],
        f["selection"],whole(S.encoded(f["selection"])),f["A"],f["profile"],[],f["M"],
        f["context"],f["owner"],lambda sha,size:f["bodies"][sha])


def observation_fixture():
    f=source_scope_fixture();s=f["selection"];contract=f["contract"];bridge=f["data"]["batch_input_custody"]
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
        schemas={"batch":S.PREDECESSOR_SCHEMA+".owned-fixtures",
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
    triple=phase("owned-remaining-ledger-batch");checked=M.metadata_phase(I,*triple,"-remaining-ledger-batch")
    bridge["source_phase"]=checked;phases.append(checked["complete_record"])
    for (suffix,ext),body in zip((("phase","result.json"),("stdout","stdout"),("stderr","stderr")),triple):
        key="batch-"+suffix+(".json" if suffix=="phase" else ".txt");records[key]=body
        custody["selected_files"]["observations/"+key]={"catalog_path":"phases/"+checked["complete_record"]["label"]+"."+ext,
                                                        "identity":whole(body)}
    gates={name:{"exit_code":0,"status":"PASS","scope":candidate} for name in ("physical-migration","preservation")}
    bridge["canonical_gates"]=gates
    execution={"schema":"p196.ledger-append.runtime.v1.execution","controller_event":{"run_id":job["run_id"],
        "attempt":job["run_attempt"],"controller":job["activation_commit"]},"controls":whole(records["Root-controls.json"]),
        "specification":contract["specification"],"fixed_source_target":s["source_base"],"candidate":candidate,
        "native_commands":0,"original_artifact_requests":0,"original_log_requests":0,
        "full_generation":None,"final_context_acceptance":None,"phases":phases,"canonical_gates":gates,
        "status":"EXACT_MAP_AND_CURRENT_TWO_GATES_PASS","batch_export":{"actual_batch_complete":True,
        "complete_original_outputs":f["data"]["source_input_files"],"terminal":f["data"]["source_input_files"]["terminal.json"],
        "report":f["data"]["source_input_files"]["batch-report.json"],"source_process":checked["complete_record"]}}
    records["execution.json"]=I.encoded(execution)
    bridge["source_observations"]={name:whole(body) for name,body in records.items()}
    for name,body in records.items():
        old=custody["selected_files"].get("observations/"+name,{})
        custody["selected_files"]["observations/"+name]={"catalog_path":old.get("catalog_path","owned/observations/"+name),
                                                        "identity":whole(body)}
    return f,records

def rewrite_observation(f,records,name,transform):
    value=I.parsed(records[name]);transform(value);records[name]=I.encoded(value)
    bridge=f["data"]["batch_input_custody"];bridge["source_observations"][name]=whole(records[name])
    bridge["git_custody"]["selected_files"]["observations/"+name]["identity"]=whole(records[name])

def verify_observations(f,records):
    bridge=f["data"]["batch_input_custody"]
    return S.observations(A,I,M,f["selection"],f["contract"],bridge,bridge["git_custody"],records)

def prior_output_fixture():
    f=batch_fixture();original=f["combined"]["new_files"][0]
    rows=[]
    for index in range(4125):
        row=copy.deepcopy(original);row["path"]="research/owned-prior/%04d.txt"%index
        row["post09c8_stage"]="owned-A%d"%(next(i for i,end in enumerate((1538,2287,2905,4125)) if index<end))
        rows.append(row)
    bodies=f["bodies"];base=f["trees"][f["sources"][1]["commit"]];current=dict(base)
    stages=[];previous=copy.deepcopy(f["sources"][1]);offset=0
    for number,count in enumerate((1538,749,618,1220)):
        for row in rows[offset:offset+count]:
            current[row["path"]]={"mode":row["mode"],"git_blob":row["blob"],"bytes":row["bytes"]}
        target={"commit":("e","f","1","c")[number]*40,"tree":I.hierarchy_hash(current)}
        stages.append({"name":"owned-A%d"%number,"before_commit":previous["commit"],"before_tree":previous["tree"],
                       "after_commit":target["commit"],"after_tree":target["tree"],"added":count})
        previous=target;offset+=count
    mid=previous;end_tree={**current,B.LANGUAGE:typed(bodies[f["plans"][-1]["after"]["git_blob"]])}
    end={"commit":"d"*40,"tree":I.hierarchy_hash(end_tree)}
    f["sources"][2]=mid;f["sources"][3]=end;f["trees"][mid["commit"]]=current;f["trees"][end["commit"]]=end_tree
    combined={"schema":"p196.declared-post09c8-new-files.v1","source_base":f["sources"][1],"source_target":mid,
        "stages":stages,"new_files":rows,"counts":{"added":4125,"modified":0,"deleted":0,
        "base_files":len(base),"target_files":len(current)},**{key:[] for key in B.ALIAS_KEYS}}
    table_pin=whole(S.encoded(combined));f["combined"]=combined
    f["profile"]=B.source_profile(A,combined,table_pin,whole(b"owned contract"),[])
    f["selection"]["source_target"]=end;f["selection"]["combined_table"]["identity"]=table_pin
    f["components"]=[{"table_pin":whole(("owned table%d"%i).encode()),"Root_adoption":whole(b"owned A not Root")} for i in range(4)]
    t=f["language"][1]["selection"];f["language"][1]["table"]=metadata_table(current,end_tree,mid,end,t,"owned-tail")
    f["language"][1]["owner_selection"]["table"]["identity"]=whole(S.encoded(f["language"][1]["table"]))
    final,patches,accounts,pairs,readings,owner,fit,key=compose_owned(f)
    selection_pin=whole(S.encoded(f["selection"]))
    s=I.parsed((HERE/"suffix-selection.json").read_bytes());s["source_base"]=end;s["base_files"]=len(end_tree)
    s["producer"].update(source_base=f["sources"][0],source_target=end,selection=selection_pin,combined_table=table_pin)
    s["M"]["before"]=f["plans"][-1]["after"]
    candidate={"commit":"2"*40,"tree":I.hierarchy_hash({**end_tree,B.MANIFEST:typed(final)})}
    plan={"schema":"p196.ledger-append.candidate-plan.v1","base_commit":end["commit"],"base_tree":end["tree"],
        "ordered_parents":[end["commit"]],"tree":candidate["tree"],
        "operation":{"path":B.MANIFEST,"action":"M","after":whole(final)},"actual_commit":None,"actual_tree_created":False}
    raws={"input.manifest.json":f["raw"],"batched.manifest.json":final,
        "batch.patches.json":S.encoded({"schema":B.SCHEMA+".ordered-correspondence","before":whole(f["raw"]),"after":whole(final),
            "selection":selection_pin,"whole_inverse":True,"exact_stage_order":["M","A","M","provenance"],"stages":patches}),
        "row-accounting.json":S.encoded({"schema":B.SCHEMA+".row-accounting","registration_performed":False,
            "original_four_M_reexecuted":False,"historical_approvals":227,"stages":accounts,"final_established_owner":owner}),
        "tree-proof.json":S.encoded({"schema":B.SCHEMA+".complete-tree-proof",
            "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},"source_base":f["sources"][0],"source_target":end,
            "target_files":len(end_tree),"all_before_after_leaf_domains_checked":True,"all_roots_rehashed":True,
            "A_stages":[{"owned":i} for i in range(4)],"complete_historical_versions":[{"owned":i} for i in range(4)],
            "native_acceptance":None}),
        "source-pairs.jsonl":b"".join(S.encoded(pair).replace(b"\n",b"")+b"\n" for pair in pairs),
        "candidate-plan.json":S.encoded(plan)}
    files={name:whole(body) for name,body in raws.items()}
    report={"schema":B.SCHEMA+".report","status":"EXACT_ORDERED_BATCH_EXPORT_ONLY","helper":s["producer"]["program"],
        "selection":selection_pin,"source_base":f["sources"][0],"source_target":end,"before":whole(f["raw"]),"after":whole(final),
        "candidate_plan":files["candidate-plan.json"],"A_table":table_pin,"A_stages":4,"A_additions":4125,
        "physical_language_transitions":2,"constituent_language_steps":4,"source_pairs":4,"manifest_stages":4,
        "whole_manifest_inverse":True,"whole_old_bytes_preserved":False,"only_declared_owner_replacements_and_insertions":True,
        "historical_approval_records":227,"unchanged_preservation_receipt":A.RECEIPT_PIN,"original_metadata_history_literal":True,
        "new_registration_performed":False,"original_four_M_reexecuted":False,"output_identities_before_report":dict(files),
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0,
        "actual_candidate":None,"current_Python_tests":None,"physical_migration_validate":None,
        "audit_preservation":None,"canonical_generation":None,"native_acceptance":None,
        "continuation_key":key,"final_established_owner":owner,"input_custody":f["context"]}
    raws["batch-report.json"]=S.encoded(report);files["batch-report.json"]=whole(raws["batch-report.json"])
    raws["terminal.json"]=S.encoded({"schema":B.SCHEMA+".terminal","status":"SUCCESS","genuine_input_authenticated":True,
        "outputs":dict(files),"repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0})
    files["terminal.json"]=whole(raws["terminal.json"])
    prior={"language_plans":f["plans"],"A_components":[{"source_target":mid}]}
    return {"owned":f,"selection":s,"raws":raws,"files":files,"candidate":candidate,"prior_selection":prior}

def verify_prior(f):
    o=f["owned"]
    with mock.patch.dict(B.CONFIG,{"language_steps":o["plans"],"M5_target":o["sources"][1]}):
        return S.verify_outputs(A,I,E,L,C,B,Path("."),f["selection"],f["raws"],f["files"],
            o["baseline"],o["trees"][o["sources"][-1]["commit"]],f["candidate"],f["prior_selection"])

def replace_original(f,name,transform):
    value=I.parsed(f["raws"][name]);transform(value);f["raws"][name]=S.encoded(value)
    f["files"][name]=whole(f["raws"][name])
    if name not in {"batch-report.json","terminal.json"}:
        report=I.parsed(f["raws"]["batch-report.json"]);report["output_identities_before_report"][name]=f["files"][name]
        if name=="candidate-plan.json":report["candidate_plan"]=f["files"][name]
        f["raws"]["batch-report.json"]=S.encoded(report);f["files"]["batch-report.json"]=whole(f["raws"]["batch-report.json"])
    terminal=I.parsed(f["raws"]["terminal.json"]);terminal["outputs"]={k:v for k,v in f["files"].items() if k!="terminal.json"}
    f["raws"]["terminal.json"]=S.encoded(terminal);f["files"]["terminal.json"]=whole(f["raws"]["terminal.json"])


def gzip_fixture(corrupt=False):
    f,records=observation_fixture();bridge=f["data"]["batch_input_custody"];custody=bridge["git_custody"]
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



class SuffixTests(unittest.TestCase):
    def test01_current_selection_and_all_future_slots_are_inert(self):
        raw=(HERE/"suffix-selection.json").read_bytes()
        selected=S.selected(A,I,raw)
        self.assertEqual(selected["ordered_kinds"],["A","M"])
        self.assertEqual(selected["M"]["counts"],{"before":240,"added":8,"after":248})
        for field in ("Root_DATA","execution_authority","actual_candidate","current_runtime"):
            self.assertIsNone(selected[field])

    def test02_changed_selection_cannot_retarget_the_fixed_suffix(self):
        raw=(HERE/"suffix-selection.json").read_bytes()
        with self.assertRaises(Exception):
            S.selected(A,I,raw.replace(b'82385',b'82386',1))

    def test03_owned_complete_nine_output_scope_is_typed(self):
        f=source_scope_fixture()
        values=check_source_scope(f)
        self.assertEqual(set(values[-1]),S.INPUTS|{"observations/"+x for x in f["data"]["batch_input_custody"]["source_observations"]})
        self.assertIn("OWNED",f["data"]["qualification"])

    def test04_old_append_or_metadata_input_kind_refuses(self):
        for kind in ("ledger-append","metadata-owner-composition","post14d"):
            f=source_scope_fixture();f["binding"]["input_kind"]=kind;f["data"]["input_kind"]=kind
            with self.assertRaisesRegex(Exception,"GENUINE_TYPED_SUFFIX_INPUT"):
                check_source_scope(f)

    def test05_missing_or_extra_ninth_output_refuses(self):
        for change in ("missing","extra"):
            f=source_scope_fixture();files=f["data"]["source_input_files"]
            if change=="missing":files.pop("tree-proof.json")
            else:files["unknown.json"]=whole(b"owned")
            with self.assertRaisesRegex(Exception,"NINE_BATCH_OUTPUTS"):
                check_source_scope(f)

    def test06_false_or_float_exit_is_not_integer_zero(self):
        for value in (False,0.0,1,None):
            f=source_scope_fixture();f["data"]["actual_source_process_exit"]=value
            with self.assertRaisesRegex(Exception,"COMPLETE_SUCCESSFUL_TYPED_BATCH_DATA"):
                check_source_scope(f)

    def test07_missing_or_stale_batch_source_approval_refuses(self):
        f=source_scope_fixture();f["source"]["producer_SOURCE"]=whole(b"stale owned SOURCE")
        with self.assertRaisesRegex(Exception,"EXACT_FUTURE_BATCH_SOURCE_ADOPTION"):
            check_source_scope(f)

    def test08_unchanged_batch_cases_require_exact_names_and_bodies(self):
        for field in ("methods","source"):
            f=source_scope_fixture();row=f["contract"]["case_suites"]["batch"]
            if field=="methods":row["methods"]=row["methods"][:-1]+["test_owned_wrong"]
            else:row["source"]=whole(b"wrong owned tests")
            with self.assertRaisesRegex(Exception,"LITERAL_PREDECESSOR_SUITE_SOURCE_AND_NAMES"):
                check_source_scope(f)

    def test09_case_source_must_be_in_exact_runtime_bundle(self):
        f=source_scope_fixture();f["contract"]["bundle_files"]["test_batch_ledger.py"]=whole(b"wrong fixture body")
        with self.assertRaisesRegex(Exception,"EXACT_CASE_SOURCE_IN_RUNTIME_BUNDLE"):
            check_source_scope(f)

    def test10_original_undeclared_observation_is_not_reclassified(self):
        f=source_scope_fixture();f["data"]["batch_input_custody"]["original_owner_established"]=True
        with self.assertRaisesRegex(Exception,"NO_INVENTED_OWNER_OR_NATIVE_CREDIT"):
            check_source_scope(f)

    def test11_same_job_and_catalog_counts_are_strict_integers(self):
        f=source_scope_fixture();f["data"]["batch_input_custody"]["same_job"]["run_attempt"]=True
        with self.assertRaisesRegex(Exception,"EXACT_POSITIVE_SAME_JOB"):check_source_scope(f)
        f=source_scope_fixture();f["data"]["batch_input_custody"]["git_custody"]["catalog_parts"]=True
        with self.assertRaisesRegex(Exception,"TYPED_FINITE_CATALOG_COUNTS"):check_source_scope(f)

        f=source_scope_fixture();f["data"]["batch_input_custody"]["guard_observation"]["passed"]=True
        with self.assertRaisesRegex(Exception,"GENUINE_LATER_TWELVE_GUARD_CASES"):check_source_scope(f)

    def test12_complete_owned_same_job_observations_join(self):
        f,records=observation_fixture();result=verify_observations(f,records)
        self.assertEqual(set(result["cases"]),{"batch","literal_A","delivery"})
        self.assertFalse(result["native_acceptance_transferred"])

    def test13_failed_or_skipped_original_case_report_refuses(self):
        f,records=observation_fixture()
        rewrite_observation(f,records,"batch-cases.json",lambda x:x.update(skipped=1))
        with self.assertRaisesRegex(Exception,"ALL_REQUIRED_CASES_WITH_NO_FAILURES"):
            verify_observations(f,records)

    def test14_other_job_or_nonzero_gate_refuses(self):
        f,records=observation_fixture()
        rewrite_observation(f,records,"execution.json",lambda x:x["controller_event"].update(run_id=999))
        with self.assertRaisesRegex(Exception,"EXACT_PREDECESSOR_BATCH_EXECUTION"):verify_observations(f,records)
        f,records=observation_fixture()
        rewrite_observation(f,records,"execution.json",lambda x:x["canonical_gates"]["preservation"].update(exit_code=1))
        with self.assertRaisesRegex(Exception,"EXACT_TWO_CURRENT_GATES|CURRENT_GATE_PASS"):verify_observations(f,records)

    def test15_whole_typed_gzip_restore_uses_all_nine_outputs(self):
        f,raw,catalog,source,objects,read=gzip_fixture()
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary);repo=root/"repo";repo.mkdir()
            receipt=restore_owned(f,read,repo,root/"restore")
            self.assertEqual(set(receipt["selected_gzip_members"]),set(source))
            self.assertEqual({p.name for p in (root/"restore"/"export").iterdir()},
                             S.INPUTS|{"observations","transport.json","transport-catalog.json"})
            self.assertEqual(receipt["original_requests"],0)

    def test16_matching_compressed_hash_does_not_bypass_gzip_CRC(self):
        f,raw,catalog,source,objects,read=gzip_fixture(corrupt=True)
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary);repo=root/"repo";repo.mkdir()
            with self.assertRaises(Exception):
                restore_owned(f,read,repo,root/"restore")

    def test17_complete_four_stage_prior_export_and_four_pairs_replay(self):
        f=prior_output_fixture();raw,owner,proof=verify_prior(f)
        self.assertEqual(raw,f["raws"]["batched.manifest.json"])
        self.assertEqual(owner["current_subject"],f["selection"]["M"]["before"])
        self.assertTrue(proof["whole_four_stage_inverse"])
        self.assertFalse(proof["new_registration_performed"])

    def test18_prior_stage_order_and_whole_inverse_are_required(self):
        f=prior_output_fixture()
        replace_original(f,"batch.patches.json",lambda x:x["stages"].reverse())
        with self.assertRaisesRegex(Exception,"EXACT_PRIOR_FOUR_STAGE_DOMAIN"):
            verify_prior(f)

    def test19_prior_final_owner_raw_identity_cannot_be_substituted(self):
        f=prior_output_fixture()
        changed=copy.deepcopy(I.parsed(f["raws"]["row-accounting.json"])["final_established_owner"])
        changed["owners"]["new_files"][0]["raw_row_identity"]=whole(b"wrong raw owner")
        replace_original(f,"row-accounting.json",lambda x:x.update(final_established_owner=changed))
        replace_original(f,"batch-report.json",lambda x:x.update(final_established_owner=changed))
        with self.assertRaisesRegex(Exception,"COMPLETE_CURRENT_OWNER_RAW_BYTES"):
            verify_prior(f)

    def test20_prior_native_or_old_bytes_claim_cannot_be_inherited(self):
        for field,value in (("native_acceptance",{"owned":True}),("whole_old_bytes_preserved",True)):
            f=prior_output_fixture()
            replace_original(f,"batch-report.json",lambda x:x.update({field:value}))
            with self.assertRaises(Exception):
                verify_prior(f)

    def test21_whole_current_language240248_inverse(self):
        f=suffix_fixture();s=f["selection"]["M"]
        patch=S.language_inverse(A,I,E,L,C,f["M"],f["before_body"],f["after_body"],s)
        self.assertEqual(E.forward(f["before_body"],[patch]),f["after_body"])
        self.assertEqual(L.restore_edits(f["after_body"],[patch]),f["before_body"])

    def test22_no_reexecution_of_old_language_transition(self):
        f=suffix_fixture();unit=copy.deepcopy(f["selection"]["M"])
        unit["counts"]={"before":225,"added":1,"after":226}
        with self.assertRaisesRegex(Exception,"FINITE_PHYSICAL_LANGUAGE_STEP"):
            S.language_inverse(A,I,E,L,C,f["M"],f["before_body"],f["after_body"],unit)

    def test23_complete_A_then_M_suffix_has_one_owner_and_whole_inverse(self):
        f=suffix_fixture();final,stages,accounts,pair,readings,owner,fit,key=compose_suffix_owned(f)
        self.assertEqual([x["kind"] for x in stages],["A","M","provenance"])
        self.assertTrue(B.staged_inverse(A,E,L,f["raw"],final,stages))
        old,new=I.parsed(f["raw"]),I.parsed(final)
        self.assertEqual(new[B.PRESERVED],old[B.PRESERVED])
        self.assertEqual(new[B.OLD_METADATA_KEY],old[B.OLD_METADATA_KEY])
        self.assertEqual(len(new["new_files"]),len(old["new_files"])+1)
        self.assertFalse(owner["new_registration_performed"])
        self.assertEqual(owner["current_subject"],f["selection"]["M"]["after"])
        self.assertFalse(fit["publication_authorized"])

    def test24_undeclared_A_leaf_or_existing_change_refuses(self):
        f=suffix_fixture();mid=f["selection"]["after_additions"]["commit"]
        f["trees"][mid]["research/undeclared.txt"]=typed(b"hidden")
        with self.assertRaises(Exception):compose_suffix_owned(f)
        f=suffix_fixture();mid=f["selection"]["after_additions"]["commit"]
        f["trees"][mid]["research/canonical.txt"]=typed(b"changed old proof")
        with self.assertRaises(Exception):compose_suffix_owned(f)

    def test25_missing_original_or_English_companion_refuses(self):
        f=suffix_fixture();selected=f["selection"]["M"]
        before=copy.deepcopy(f["trees"][f["selection"]["after_additions"]["commit"]])
        after=f["trees"][f["selection"]["source_target"]["commit"]]
        before.pop(selected["companions"][0]["path"])
        with self.assertRaisesRegex(Exception,"WHOLE_ORIGINAL_AND_ENGLISH_IN_BOTH_TREES"):
            B.companion_membership(A,selected,before,after,lambda sha,size:f["bodies"][sha])

    def test26_owner_byte_growth_is_a_hard_refusal(self):
        f=suffix_fixture()
        needle=b'"path": "docs/audit/documentation_language_exceptions.json"'
        self.assertIn(needle,f["raw"])
        f["raw"]=f["raw"].replace(needle,b'"path" : "docs/audit/documentation_language_exceptions.json"',1)
        f["owner"]=owner_from_manifest(f["raw"],f["selection"]["M"]["before"])
        with self.assertRaisesRegex(Exception,"ZERO_GROWTH_ESTABLISHED_OWNER_REPLACEMENT"):
            compose_suffix_owned(f)

    def test27_repeat_suffix_or_foreign_owner_refuses(self):
        f=suffix_fixture();key="accepted_exact_suffix_"+whole(S.encoded(f["selection"]))["git_blob"]
        document=I.parsed(f["raw"]);document[key]={"owned":True};f["raw"]=I.encoded(document)
        with self.assertRaisesRegex(Exception,"SUFFIX_NOT_ALREADY_APPLIED"):compose_suffix_owned(f)
        f=suffix_fixture();f["owner"]["owner_category"]="undeclared"
        with self.assertRaisesRegex(Exception,"ONLY_ESTABLISHED_NEW_OWNER_CONTINUES"):compose_suffix_owned(f)

    def test28_context_bound_and_fixed96MiB_cap_remain(self):
        for size,accepted in ((131071,True),(131072,True),(131073,False)):
            value={"owned":""};empty=len(B.encoded(value));value["owned"]="x"*(size-empty)
            self.assertEqual(len(B.encoded(value)),size)
            if accepted:self.assertEqual(B.bounded_provenance_context(value),value)
            else:
                with self.assertRaisesRegex(Exception,"CURRENT_INPUT_PROVENANCE_BOUNDED_128_KIB"):
                    B.bounded_provenance_context(value)
        self.assertEqual(B.publication_fit(b"x"*100663296)["remaining_blob_bytes"],0)
        with self.assertRaisesRegex(Exception,"FINAL_MANIFEST_MEASURED_96_MIB_LIMIT"):
            B.publication_fit(b"x"*100663297)

    def test29_regular_file_and_fresh_destination_guards_remain(self):
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary);file=root/"data";file.write_bytes(b"owned")
            link=root/"link";link.symlink_to(file)
            with self.assertRaises(Exception):S.read_file(link,10)
            with self.assertRaises(Exception):S.read_file(file,4)
            output=root/"out";output.mkdir()
            with mock.patch.dict(S.STATE,{"outputs":{}},clear=True):
                S.emit(A,output,"input.manifest.json",b"owned")
                with self.assertRaisesRegex(Exception,"EXACT_UNIQUE_OUTPUT"):
                    S.emit(A,output,"input.manifest.json",b"again")

    def test30_missing_current_DATA_or_source_acceptance_refuses(self):
        f=source_scope_fixture()
        with self.assertRaises(Exception):
            S.root_input(A,I,f["selection"],whole(S.encoded(f["selection"])),f["self"],
                         S.encoded(f["binding"]),b"null",S.encoded(f["source"]),S.encoded(f["contract"]))
        f=source_scope_fixture();f["source"]["execution_authority"]={"owned":"not allowed"}
        with self.assertRaisesRegex(Exception,"EXACT_FUTURE_BATCH_SOURCE_ADOPTION"):check_source_scope(f)

    def test31_current_companion_body_hash_is_required(self):
        f=suffix_fixture();selected=f["selection"]["M"]
        with self.assertRaises(Exception):
            B.companion_membership(A,selected,f["trees"][f["selection"]["after_additions"]["commit"]],
                f["trees"][f["selection"]["source_target"]["commit"]],lambda sha,size:b"wrong original")

    def test32_execution_contract_cannot_drop_any_prior_case_suite(self):
        f=source_scope_fixture();f["contract"]["case_suites"].pop("delivery")
        with self.assertRaisesRegex(Exception,"EXACT_BATCH_CASE_SUITE_DOMAIN"):check_source_scope(f)

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--result",required=True);args=parser.parse_args()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(SuffixTests)
    if suite.countTestCases()!=32:raise RuntimeError("EXACT32_SUFFIX_BOUNDARY_CASES")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":S.SCHEMA+".owned-fixtures","status":"PASS" if result.wasSuccessful() else "FAIL",
        "cases":32,"ran":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
        "skipped":len(result.skipped),"fixture_names":unittest.defaultTestLoader.getTestCaseNames(SuffixTests),
        "synthetic_DATA_is_not_genuine_admission":True,"current_production_input_admitted":False,
        "original_requests":0,"native_commands":0}
    with Path(args.result).open("xb") as stream:stream.write(I.encoded(record))
    return 0 if result.wasSuccessful() and result.testsRun==32 and not result.skipped else 1

if __name__=="__main__":
    raise SystemExit(main())
