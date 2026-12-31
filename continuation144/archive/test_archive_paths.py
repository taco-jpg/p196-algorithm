#!/usr/bin/env python3
"""Owned typed archive-path fixtures. All synthetic approvals are explicitly nonproduction."""
from pathlib import Path
import argparse, copy, gzip, hashlib, importlib.util, json, tempfile, unittest, zlib
from unittest import mock

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("owned_archive_paths",HERE/"continue_archive_paths.py")
S=importlib.util.module_from_spec(spec);spec.loader.exec_module(S)
A,I,E,L,C,B,M,R=S.load_libraries(HERE)
N=S.N
whole=A.identity
def typed(raw):
    return {"mode":"100644","git_blob":whole(raw)["git_blob"],"bytes":len(raw)}

def source_scope_fixture():
    s=I.parsed((HERE/"archive-path-selection.json").read_bytes())
    producer=s["producer"];q=whole(b"OWNED fixture identity, not an authority")
    actual_source=whole(b"OWNED future normalized producer SOURCE, not a genuine approval")
    suites={name:{"count":len(row["methods"]),"source":row["source"],
                   "methods":list(row["methods"])} for name,row in producer["exact_case_suites"].items()}
    contract={"schema":S.PREDECESSOR_SCHEMA+".execution-contract","source":actual_source,
        "helper":producer["program"],"selection":producer["selection"],"source_target":producer["source_target"],
        "output_files":sorted(S.INPUTS),"execution_authority":None,
        "mechanism_SOURCE":producer["mechanism_SOURCE"],"test_repair_SOURCE":producer["test_repair_SOURCE"],
        "wrapper_SOURCE":q,"wrapper_Root_SOURCE":q,"specification":q,
        "bundle_files":{"continue_normalized_suffix.py":producer["program"],"normalized-selection.json":producer["selection"],
             "test_normalized_suffix.py":suites["normalized"]["source"],
             "test_append_accepted_ledger.py":suites["literal_A"]["source"]},
        "case_suites":suites,"guard":producer["guard"],"owned_fixture_not_authority":True}
    source={"author":"/root","status":"ACCEPTED_SOURCE_ONLY","producer_SOURCE":actual_source,
        "source_program":producer["program"],"selection":producer["selection"],
        "mechanism_SOURCE":producer["mechanism_SOURCE"],"test_repair_SOURCE":producer["test_repair_SOURCE"],
        "execution_contract":whole(S.encoded(contract)),"native_acceptance":None,"execution_authority":None,
        "qualification":"OWNED SYNTHETIC FIXTURE; never a genuine Root source approval."}
    files={name:whole(("owned "+name+"\n").encode()) for name in S.INPUTS}
    observations={"execution.json":q,"Root-controls.json":q,"candidate.json":q,"candidate-commit.raw":q,
                  "normalized-phase.json":q,"normalized-stdout.txt":q,"normalized-stderr.txt":q}
    for name in suites:
        observations.update({name+"-cases.json":q,name+"-cases-phase.json":q,
                             name+"-cases-stdout.txt":q,name+"-cases-stderr.txt":q})
    candidate={"commit":"a"*40,"tree":"b"*40};custody_tuple={"commit":"c"*40,"tree":"d"*40}
    expected={**files,**{"observations/"+name:pin for name,pin in observations.items()}}
    custody={"candidate":candidate,"custody":custody_tuple,"catalog":q,
        "catalog_files":len(expected),"catalog_parts":len(expected),
        "selected_files":{name:{"catalog_path":"owned/"+name,"identity":pin} for name,pin in expected.items()}}
    bridge={"schema":S.SCHEMA+".normalized-input","consumed_source":actual_source,
        "selection":producer["selection"],"helper":producer["program"],"owned_cases_complete":True,
        "required_actual_cases":{name:row["count"] for name,row in suites.items()},"original_owner_category":"undeclared",
        "original_owner_established":False,"new_registration_performed":False,"original_four_M_reexecuted":False,
        "native_acceptance":None,"same_job":{"run_id":1,"run_attempt":1,"job_id":2,"activation_commit":"e"*40},
        "source_observations":observations,"git_custody":custody,"previous_DATA":q}
    bridge["guard_observation"]={"same_job":bridge["same_job"],"source":producer["guard"]["source"],
        "count":12,"passed":12,"successful":True,"methods":producer["guard"]["methods"],
        "failures":0,"errors":0,"skips":0,"evidence":q}
    data={"schema":"p196.Root-ledger-input-DATA.v1","status":"ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT",
        "author":"/root","input_kind":"normalized-ledger-suffix","source_program":producer["program"],
        "producer_SOURCE":actual_source,"producer_SOURCE_adoption":whole(S.encoded(source)),
        "producer_execution_contract":whole(S.encoded(contract)),"source_base":producer["source_base"],
        "source_target":s["source_base"],"actual_source_process_exit":0,"actual_source_process_complete":True,
        "native_acceptance":None,"execution_authority":None,"source_input_files":files,
        "current_successful_input":files["continued.manifest.json"],"normalized_input_custody":bridge,
        "actual_candidate":candidate,"actual_custody":custody_tuple,"previous_DATA":q,
        "qualification":"OWNED SYNTHETIC FIXTURE; never a genuine Root DATA decision."}
    binding={"schema":"p196.ledger-append.input-binding.v1","status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT",
        "input_kind":"normalized-ledger-suffix","profile":whole(S.encoded(s)),"suffix_program":q,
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
    f=source_scope_fixture();s=f["selection"];contract=f["contract"];bridge=f["data"]["normalized_input_custody"]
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
        schemas={"normalized":S.PREDECESSOR_SCHEMA+".owned-fixtures",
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
    triple=phase("owned-normalized-ledger-suffix");checked=M.metadata_phase(I,*triple,"-normalized-ledger-suffix")
    bridge["source_phase"]=checked;phases.append(checked["complete_record"])
    for (suffix,ext),body in zip((("phase","result.json"),("stdout","stdout"),("stderr","stderr")),triple):
        key="normalized-"+suffix+(".json" if suffix=="phase" else ".txt");records[key]=body
        custody["selected_files"]["observations/"+key]={"catalog_path":"phases/"+checked["complete_record"]["label"]+"."+ext,
                                                        "identity":whole(body)}
    gates={name:{"exit_code":0,"status":"PASS","scope":candidate} for name in ("physical-migration","preservation")}
    bridge["canonical_gates"]=gates
    execution={"schema":"p196.ledger-append.runtime.v1.execution","controller_event":{"run_id":job["run_id"],
        "attempt":job["run_attempt"],"controller":job["activation_commit"]},"controls":whole(records["Root-controls.json"]),
        "specification":contract["specification"],"fixed_source_target":s["source_base"],"candidate":candidate,
        "native_commands":0,"original_artifact_requests":0,"original_log_requests":0,
        "full_generation":None,"final_context_acceptance":None,"phases":phases,"canonical_gates":gates,
        "status":"EXACT_MAP_AND_CURRENT_TWO_GATES_PASS","normalized_export":{"actual_normalized_complete":True,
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
    bridge=f["data"]["normalized_input_custody"];bridge["source_observations"][name]=whole(records[name])
    bridge["git_custody"]["selected_files"]["observations/"+name]["identity"]=whole(records[name])

def verify_observations(f,records):
    bridge=f["data"]["normalized_input_custody"]
    return S.observations(A,I,M,f["selection"],f["contract"],bridge,bridge["git_custody"],records)

def gzip_fixture(corrupt=False):
    f,records=observation_fixture();bridge=f["data"]["normalized_input_custody"];custody=bridge["git_custody"]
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

def body(name):
    return (HERE/name).read_bytes()


def actual():
    s=I.parsed(body("archive-path-selection.json"))
    return s,I.parsed(body("tables/A2544.json")),I.parsed(body("tables/M256258.json")),I.parsed(body("tables/R7.json"))


def owner_from_manifest(raw,pin,source):
    text,doc,locations,_,_=E.parse_manifest(raw)
    rows=C.selected_rows(doc,locations,text,L.PhysicalMigration(HERE,doc),S.LANGUAGE)
    return {"owner_category":"new_files","owner_established":True,"original_path":S.LANGUAGE,
        "current_subject":pin,"source":source,"input_ledger":whole(raw),
        "owners":{k:[{"pointer":r["pointer"],"row":r["row"],"raw_row_identity":whole(r["raw"])}
                      for r in values] for k,values in rows.items()},
        "original_owner_category":"undeclared","original_owner_established":False,
        "new_registration_performed":False}


def current_fixture():
    s,table,metadata,rename=actual()
    before=body("bodies/M258-before.json");after=body("bodies/M258-after.json")
    lang={"path":S.LANGUAGE,"blob":whole(before)["git_blob"],"mode":"100644","bytes":len(before),
          "sha256":whole(before)["sha256"],"reason":"OWNED already established registration"}
    raw=S.encoded({"schema_version":1,"base_commit":A.BASELINE,"moves":[],"edits":[],"new_files":[lang],
        S.PRESERVED:{"owned":True},S.OLD_METADATA_KEY:{"owned":True},"prior_value":{"literal":[False,0,0.0]}})
    base={S.LANGUAGE:typed(before)}
    middle={**base,**{r["path"]:{"mode":r["mode"],"git_blob":r["blob"],"bytes":r["bytes"]}
                     for r in table["new_files"]}}
    metatree={**middle,S.LANGUAGE:typed(after)};final=dict(metatree)
    for op in rename["operations"]:
        if op["after"] is None:del final[op["path"]]
        else:final[op["path"]]=S.operation_tuple(op["after"])
    tuples=[{"commit":c*40,"tree":I.hierarchy_hash(t)}
            for c,t in zip(("1","2","3","4"),(base,middle,metatree,final))]
    s.update(source_base=tuples[0],after_additions=tuples[1],after_metadata=tuples[2],source_target=tuples[3])
    table.update(source_base=tuples[0],source_target=tuples[1])
    table["stages"][0].update(before_commit=tuples[0]["commit"],before_tree=tuples[0]["tree"],
                             after_commit=tuples[1]["commit"],after_tree=tuples[1]["tree"])
    table["counts"].update(base_files=len(base),target_files=len(middle))
    s["A"]["table"]["identity"]=whole(S.encoded(table))
    metadata.update(source_base=tuples[1],source_target=tuples[2])
    metadata["counts"].update(base_files=len(middle),target_files=len(metatree))
    rename.update(source_base=tuples[2],source_target=tuples[3])
    blobs={whole(before)["git_blob"]:before,whole(after)["git_blob"]:after}
    for n in range(2):
        for prefix in ("M258-original-","M258-English-"):
            value=body("bodies/"+prefix+str(n)+".txt");blobs[whole(value)["git_blob"]]=value
    context={"schema":"OWNED.NOT.ROOT.DATA","Root_DATA_adoption":whole(b"owned DATA only"),
             "binding":whole(b"owned INPUT only"),"owned_fixture_not_authority":True}
    return {"selection":s,"raw":raw,"baseline":{},"trees":dict(zip([x["commit"] for x in tuples],
            (base,middle,metatree,final))),"A":table,"M":metadata,"R":rename,
            "profile":S.append_profile(A,s,table),"owner":owner_from_manifest(raw,whole(before),tuples[0]),
            "context":context,"bodies":blobs}


def compose_current(f):
    return S.compose_suffix(A,I,E,L,C,B,HERE,f["raw"],f["baseline"],f["trees"],f["selection"],
        whole(S.encoded(f["selection"])),f["A"],f["profile"],[],f["M"],f["R"],f["context"],f["owner"],
        lambda blob,size:f["bodies"][blob])


def reference_bodies():
    return {p:(body(before),body(after)) for p,before,after in (
        ("docs/audit/migrations/first-hit197-terminal66/ORIGINAL_PATHS.json",
         "proof/R7-reference-before.json","proof/R7-reference-after.json"),
        ("docs/audit/migrations/first-hit197-terminal66/WORKFLOW_HISTORY.json",
         "proof/R7-workflows-before.json","proof/R7-workflows-after.json"))}


def full_R7_tree_fixture():
    s,table,metadata,rename=actual()
    before={r["path"]:{"mode":r["mode"],"git_blob":r["blob"],"bytes":r["bytes"]} for r in table["new_files"]}
    tiny=typed(b"owned preserved leaf\n")
    for number in range(88225-len(before)):before["research/owned-fill/%05d"%number]=tiny
    after=dict(before)
    for op in rename["operations"]:
        if op["after"] is None:del after[op["path"]]
        else:after[op["path"]]=S.operation_tuple(op["after"])
    rename["source_base"]["tree"]=I.hierarchy_hash(before)
    rename["source_target"]["tree"]=I.hierarchy_hash(after)
    blobs={whole(body("bodies/R7-workflow-"+str(n)+".yml"))["git_blob"]:
                 body("bodies/R7-workflow-"+str(n)+".yml") for n in range(7)}
    return rename,before,after,blobs


def history_projection_fixture():
    s,a,m,r=actual()
    mr=body("proof/A2544-manifest.json");hr=body("proof/A2544-history.json")
    view,side,proof=S.expand_indexed_history(A,I,B,a,mr,hr)
    target={row["canonical_path"]:{"mode":row["original_mode"],"git_blob":row["original_identity"]["git_blob"],
                                  "bytes":row["original_identity"]["bytes"]} for row in view["rows"]}
    base={row["canonical_path"]:target[row["canonical_path"]] for row in view["rows"]
          if row["preservation"]=="existing_exact_alias"}
    for row in r["renamed_files"]:target[row["after_path"]]=target.pop(row["before_path"])
    def complete_projection_observer(A_,I_,projected,changed,covered,old,new,reader):
        # This component fixture validates every forwarded tuple and inverse. It
        # does not pretend to possess the opaque original bodies hashed by literal B.
        if len(changed["rows"])!=3453:raise AssertionError("ALL3453")
        for row in changed["rows"]:
            if new[row["canonical_path"]]!={"mode":row["original_mode"],
                "git_blob":row["original_identity"]["git_blob"],"bytes":row["original_identity"]["bytes"]}:
                raise AssertionError("WHOLE_TYPED_MEMBERSHIP")
        if covered["complete_original_version_inverse"]!=side["complete_original_version_inverse"]:
            raise AssertionError("LITERAL_ORIGINAL_INVERSE")
        return {"versions":3453,"predecessors":7,"owned_projection_component":True,
                "opaque_body_hash_execution_claimed":False}
    return s,a,r,mr,hr,view,side,base,target,complete_projection_observer


def check_history_projection(f):
    s,a,r,mr,hr,view,side,base,target,observer=f
    with mock.patch.object(B,"historical_rows",side_effect=observer):
        return S.r7_history(A,I,B,a,r,view,side,mr,hr,body("proof/R7-reference-after.json"),
            body("proof/R7-history-projection.json"),base,target,lambda blob,size:(_ for _ in ()).throw(
                AssertionError("NO_OPAQUE_BODY_READ_BY_COMPONENT_OBSERVER")))


def incoming_fixture():
    selection=I.parsed(body("predecessor/selection.json"))
    oldrows=[{"path":"research/owned-prior/old-%03d"%n} for n in range(248)]
    before=S.encoded({"exceptions":oldrows,"prior_evidence":{"owned":True}})
    additions=[];originals=[];companions=[];baseline={};blobs={}
    for n in range(8):
        p="research/owned-prior/report-%d.md"%n;e=p[:-3]+".en.md"
        one=("owned conditional%d\n"%n).encode();two=("owned English%d\n"%n).encode()
        for path,value in ((p,one),(e,two)):
            baseline[path]=typed(value);blobs[whole(value)["git_blob"]]=value
        additions.append({"path":p,"sha256":whole(one)["sha256"],"english_companion":e,"reason":"OWNED"})
        originals.append({"path":p,"identity":whole(one)});companions.append({"path":e,"identity":whole(two)})
    patch={"offset":before.index(b"\n  ],"),"old":"","new":",\n    "+",\n    ".join(E.row_text(x) for x in additions)}
    after=E.forward(before,[patch])
    blobs[whole(before)["git_blob"]]=before;blobs[whole(after)["git_blob"]]=after
    lang={"path":S.LANGUAGE,"mode":"100644","blob":whole(before)["git_blob"],"bytes":len(before),
          "sha256":whole(before)["sha256"],"reason":"OWNED established owner"}
    initial=S.encoded({"schema_version":1,"base_commit":A.BASELINE,"moves":[],"edits":[],"new_files":[lang],
                      S.PRESERVED:{"owned":True},S.OLD_METADATA_KEY:{"owned":True}})
    base={**baseline,S.LANGUAGE:typed(before)}
    value=b"owned addition\n";blobs[whole(value)["git_blob"]]=value
    rows=[{"path":"research/owned-prior/new-%04d.txt"%n,"mode":"100644","blob":whole(value)["git_blob"],
           "bytes":len(value),"reason":"OWNED","post09c8_stage":"owned-A3296"} for n in range(3296)]
    middle={**base,**{row["path"]:typed(value) for row in rows}}
    target={**middle,S.LANGUAGE:typed(after)}
    scopes=[{"commit":c*40,"tree":I.hierarchy_hash(t)} for c,t in zip(("5","6","7"),(base,middle,target))]
    table={"schema":"p196.declared-post09c8-new-files.v1","source_base":scopes[0],"source_target":scopes[1],
        "new_files":rows,"stages":[{"name":"owned-A3296","before_commit":scopes[0]["commit"],
        "before_tree":scopes[0]["tree"],"after_commit":scopes[1]["commit"],"after_tree":scopes[1]["tree"],
        "added":3296}],"counts":{"added":3296,"modified":0,"deleted":0,"base_files":len(base),"target_files":len(middle)}}
    selection.update(source_base=scopes[0],after_additions=scopes[1],source_target=scopes[2])
    selection["A"]["table"]["identity"]=whole(S.encoded(table))
    unit=selection["M"];unit.update(before=whole(before),after=whole(after),patch=patch,
        exact_exception_additions=additions,originals=originals,companions=companions)
    metadata=I.parsed(body("predecessor/M-table.json"))
    metadata.update(source_base=scopes[1],source_target=scopes[2],exact_exception_additions=additions)
    metadata["counts"].update(base_files=len(middle),target_files=len(target))
    operation=metadata["modified_files"][0]
    operation.update(before={"mode":"100644","type":"blob","sha":whole(before)["git_blob"],"size":len(before)},
        after={"mode":"100644","type":"blob","sha":whole(after)["git_blob"],"size":len(after)},
        before_identity=whole(before),after_identity=whole(after))
    metadata.update(whole_before=whole(before),whole_after=whole(after))
    metadata["whole_byte_inverse"]={"utf8_offset":patch["offset"],"insert_utf8":patch["new"],
                                    "insert_identity":whole(patch["new"].encode())}
    unit["table"]["identity"]=whole(S.encoded(metadata))
    selection["normalization"].update(minimum_predecessor_whitespace_saving=0,
        new_compact_A_rows=sum(len(b","+S.compact_encoded(x)[:-1]) for x in rows),
        conditional_final_bound=S.PUBLICATION_BLOB_CAP)
    history_m=S.encoded({"owned_original_version_rows":list(range(11495))})
    history_h=S.encoded({"owned_before_indices":list(range(38)),"owned_omitted":[1,2,3]})
    selection["A"]["manifest"]["identity"]=whole(history_m)
    selection["A"]["historical_versions"]["identity"]=whole(history_h)
    owner=owner_from_manifest(initial,whole(before),scopes[0]);context={"Root_DATA_adoption":whole(b"OWNED"),
                                                                     "binding":whole(b"OWNED INPUT")}
    result=N.compose_suffix(A,I,E,L,C,B,HERE,initial,baseline,dict(zip([x["commit"] for x in scopes],(base,middle,target))),
        selection,whole(S.encoded(selection)),table,N.append_profile(A,selection,table),[],
        metadata,context,owner,lambda blob,size:blobs[blob])
    final,stages,accounts,pair,readings,owner,fit,key,lexical=result
    current=I.parsed(body("archive-path-selection.json"));current.update(source_base=scopes[2],base_files=len(target))
    current["M"]["before"]=whole(after)
    current["producer"].update(source_base=scopes[0],source_target=scopes[2],selection=whole(S.encoded(selection)),
        addition_table=whole(S.encoded(table)),language_table=whole(S.encoded(metadata)))
    candidate={"commit":"8"*40,"tree":I.hierarchy_hash({**target,S.MANIFEST:typed(final)})}
    plan={"schema":"p196.ledger-append.candidate-plan.v1","tree":candidate["tree"],
        "base_commit":scopes[2]["commit"],"base_tree":scopes[2]["tree"],"ordered_parents":[scopes[2]["commit"]],
        "operation":{"path":S.MANIFEST,"action":"M","after":whole(final)},"actual_commit":None,"actual_tree_created":False}
    raws={"input.manifest.json":initial,"continued.manifest.json":final,
        "continuation.patches.json":S.compact_encoded({"schema":N.SCHEMA+".ordered-correspondence",
            "before":whole(initial),"after":whole(final),"selection":whole(S.encoded(selection)),"whole_inverse":True,
            "exact_stage_order":["A","M","provenance","format"],"stages":stages}),
        "row-accounting.json":S.encoded({"schema":N.SCHEMA+".row-accounting","stages":accounts,
            "final_established_owner":owner,"lexical_owner_regeneration":lexical,"registration_performed":False,
            "original_four_M_reexecuted":False,"historical_approvals":227}),
        "tree-proof.json":S.encoded({"schema":N.SCHEMA+".complete-tree-proof",
            "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},"source_base":scopes[0],"source_target":scopes[2],
            "target_files":len(target),"all_before_after_leaf_domains_checked":True,"all_roots_rehashed":True,
            "A_stages":[{"owned":True}],"complete_historical_versions":[{"versions":11495,"predecessors":38,
                "all_exact_target_memberships":True,"complete_sidecar_read":True,
                "historical_status_and_occurrences_retained":True}],
            "lossless_history_expansion":{"schema":N.SCHEMA+".lossless-indexed-history-expansion",
                "compact_manifest":whole(history_m),"compact_history":whole(history_h),"matrix_rows":11495,
                "before_rows":38,"omitted_aliases":3,"all_cells_indices_occurrences_status_literal":True,
                "complete_original_version_inverse":True,"legacy_dictionary_acceptance_inferred":False,
                "native_acceptance":None,"original_compact_bodies":{
                    "manifest_utf8":history_m.decode(),"history_utf8":history_h.decode()}},
            "native_acceptance":None}),
        "source-pairs.jsonl":S.compact_encoded(pair),"candidate-plan.json":S.encoded(plan)}
    files={name:whole(raw) for name,raw in raws.items()}
    report={"schema":N.SCHEMA+".report","status":"NORMALIZED_SUFFIX_EXPORT_ONLY",
        "helper":current["producer"]["program"],"selection":current["producer"]["selection"],
        "source_base":scopes[0],"source_target":scopes[2],"before":whole(initial),"after":whole(final),
        "candidate_plan":files["candidate-plan.json"],"A_table":current["producer"]["addition_table"],
        "M_table":current["producer"]["language_table"],"A_additions":3296,"physical_language_transitions":1,
        "source_pairs":1,"manifest_stages":4,"whole_manifest_inverse":True,"whole_old_bytes_preserved":False,
        "only_declared_owner_replacements_and_insertions":False,
        "only_declared_owner_replacements_insertions_and_whitespace":True,"all_original_JSON_tokens_preserved":True,
        "format_inverse_whole":True,"lexical_owner_witnesses_regenerated":True,"historical_approval_records":227,
        "unchanged_preservation_receipt":A.RECEIPT_PIN,"original_metadata_history_literal":True,
        "new_registration_performed":False,"original_four_M_reexecuted":False,
        "final_established_owner":owner,"continuation_key":key,"measured_capacity":fit,
        "output_identities_before_report":dict(files),"repository_mutated":False,"git_objects_created":False,
        "refs_changed":False,"native_commands":0,"actual_candidate":None,"current_Python_tests":None,
        "physical_migration_validate":None,"audit_preservation":None,"canonical_generation":None,"native_acceptance":None}
    raws["continuation-report.json"]=S.encoded(report);files["continuation-report.json"]=whole(raws["continuation-report.json"])
    raws["terminal.json"]=S.encoded({"schema":N.SCHEMA+".terminal","status":"SUCCESS","genuine_input_authenticated":True,
        "outputs":dict(files),"repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0})
    files["terminal.json"]=whole(raws["terminal.json"])
    return {"raws":raws,"files":files,"selection":current,"baseline":baseline,"source_tree":target,"candidate":candidate,
            "prior_selection":selection,"prior_metadata":metadata}


def verify_incoming(f):
    return S.verify_outputs(A,I,E,L,C,B,HERE,f["selection"],f["raws"],f["files"],f["baseline"],
                            f["source_tree"],f["candidate"],f["prior_selection"],f["prior_metadata"])


def mutate_output(f,name,change):
    obj=I.parsed(f["raws"][name]);change(obj);f["raws"][name]=S.encoded(obj);f["files"][name]=whole(f["raws"][name])
    if name not in {"continuation-report.json","terminal.json"}:
        report=I.parsed(f["raws"]["continuation-report.json"])
        report["output_identities_before_report"][name]=f["files"][name]
        f["raws"]["continuation-report.json"]=S.encoded(report)
        f["files"]["continuation-report.json"]=whole(f["raws"]["continuation-report.json"])
    if name!="terminal.json":
        terminal=I.parsed(f["raws"]["terminal.json"])
        terminal["outputs"]={k:v for k,v in f["files"].items() if k!="terminal.json"}
        f["raws"]["terminal.json"]=S.encoded(terminal);f["files"]["terminal.json"]=whole(f["raws"]["terminal.json"])

class ArchivePathTests(unittest.TestCase):
    def test01_exact_inert_selection_and_all_three_physical_adoptions(self):
        selection=S.selected(A,I,body("archive-path-selection.json"))
        value=S.physical_inputs(A,I,C,B,HERE,selection)
        self.assertEqual((value[0]["counts"]["added"],value[7]["matrix_rows"],value[7]["before_rows"]),(2544,3453,7))
        self.assertEqual(value[7]["omitted_aliases"],0)

    def test02_actual_indexed_history_all_cells_and_original_byte_inverse(self):
        s,a,m,r=actual();mr=body("proof/A2544-manifest.json");hr=body("proof/A2544-history.json")
        view,side,proof=S.expand_indexed_history(A,I,B,a,mr,hr)
        self.assertEqual(S.restore_indexed_history(A,I,view,side,proof),(mr,hr))
        self.assertEqual((len(view["rows"]),len(side["complete_before_versions"])),(3453,7))

    def test03_wrong_history_schema_is_not_legacy_dictionary_credit(self):
        s,a,m,r=actual();mr=body("proof/A2544-manifest.json");h=I.parsed(body("proof/A2544-history.json"))
        h["schema"]="p196.fixed56e947-row-indexed-historical-provenance.v1"
        with self.assertRaisesRegex(ValueError,"EXACT_INDEXED_HISTORY_SCHEMA"):
            S.expand_indexed_history(A,I,B,a,mr,S.encoded(h))

    def test04_sha256_column_name_is_exact(self):
        s,a,m,r=actual();v=I.parsed(body("proof/A2544-manifest.json"));v["columns"][3]="sha256_or_null"
        with self.assertRaisesRegex(ValueError,"EXACT_ORIGINAL_MATRIX_SCHEMA"):
            S.expand_indexed_history(A,I,B,a,S.encoded(v),body("proof/A2544-history.json"))

    def test05_missing_original_row_refuses_after_whole_pin_rebinding(self):
        s,a,m,r=actual();v=I.parsed(body("proof/A2544-manifest.json"));h=I.parsed(body("proof/A2544-history.json"))
        v["rows"].pop();mr=S.encoded(v);h["manifest"]=whole(mr);hr=S.encoded(h)
        a["origin_manifest"]=whole(mr);a["historical_version_provenance"]["identity"]=whole(hr)
        with self.assertRaisesRegex(ValueError,"COMPLETE_MATRIX_COUNTS"):
            S.expand_indexed_history(A,I,B,a,mr,hr)

    def test06_complete_before_image_corruption_refuses(self):
        s,a,m,r=actual();mr=body("proof/A2544-manifest.json");h=I.parsed(body("proof/A2544-history.json"))
        h["complete_before_versions"][0]["complete_matrix_row"][2]+=1
        hr=S.encoded(h);a["historical_version_provenance"]["identity"]=whole(hr)
        with self.assertRaisesRegex(ValueError,"EVERY_COMPLETE_BEFORE_ROW"):
            S.expand_indexed_history(A,I,B,a,mr,hr)

    def test07_missing_historical_selector_refuses(self):
        s,a,m,r=actual();mr=body("proof/A2544-manifest.json");h=I.parsed(body("proof/A2544-history.json"))
        h["complete_obligation_coverage"][6][1]=[]
        hr=S.encoded(h);a["historical_version_provenance"]["identity"]=whole(hr)
        with self.assertRaises(ValueError):S.expand_indexed_history(A,I,B,a,mr,hr)

    def test08_original_inverse_occurrence_is_not_discarded(self):
        s,a,m,r=actual();mr=body("proof/A2544-manifest.json");h=I.parsed(body("proof/A2544-history.json"))
        h["complete_original_version_inverse"][0][-1]=[]
        hr=S.encoded(h);a["historical_version_provenance"]["identity"]=whole(hr)
        with self.assertRaisesRegex(ValueError,"ALL_ORIGINAL_PATH_MODE_SIZE_SNAPSHOT_INVERSES"):
            S.expand_indexed_history(A,I,B,a,mr,hr)

    def test09_real_R7_exact_nine_new_file_owners(self):
        s,a,m,r=actual();pairs=S.r7_scope(A,I,r,a)
        self.assertEqual(len(pairs),9)
        self.assertEqual(sum(x["path"]!=y["path"] for x,y in pairs),7)
        self.assertEqual(sum(x["blob"]!=y["blob"] for x,y in pairs),2)

    def test10_rename_cannot_change_another_row_field(self):
        s,a,m,r=actual();r["renamed_files"][0]["expected_A_origin_row_after_path_only"]["reason"]="changed"
        with self.assertRaisesRegex(ValueError,"R7_ONLY_PATH_FIELD_CHANGES"):S.r7_scope(A,I,r,a)

    def test11_rename_destination_collision_refuses(self):
        s,a,m,r=actual();r["renamed_files"][0]["after_path"]=r["renamed_files"][1]["before_path"]
        with self.assertRaisesRegex(ValueError,"R7_RENAME_UNIQUE_FRESH_DESTINATION"):S.r7_scope(A,I,r,a)

    def test12_reference_owner_before_identity_refuses(self):
        s,a,m,r=actual();r["modified_files"][0]["expected_A_origin_row"]["bytes"]+=1
        with self.assertRaisesRegex(ValueError,"R7_TWO_EXISTING_A_SUPPORT_OWNERS"):S.r7_scope(A,I,r,a)

    def test13_literal_additions_helper_still_rejects_R7_and_unknown_arrays(self):
        s,a,m,r=actual();profile=S.append_profile(A,s,a)
        bad=copy.deepcopy(profile);bad.update(table=whole(S.encoded(r)),table_schema=r["schema"],
            source_base=r["source_base"],source_target=r["source_target"],stages=[],counts=r["counts"])
        with self.assertRaisesRegex(ValueError,"TABLE_SCHEMA"):A.selected_table(I,bad,S.encoded(r))
        a["unexpected_renames"]=[];raw=S.encoded(a);profile["table"]=whole(raw)
        profile["continuation_key"]="accepted_intake_append_"+whole(raw)["git_blob"]
        with self.assertRaisesRegex(ValueError,"UNRECOGNIZED_TABLE_ARRAY"):A.selected_table(I,profile,raw)

    def test14_UTF16_supplementary_characters_and_midpoint_refusal(self):
        text="a\U0001f680éz"
        self.assertEqual([S.utf16_character_index(text,x) for x in (0,1,3,4,5)],[0,1,2,3,4])
        for value in (2,6,-1,True,1.0):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):S.utf16_character_index(text,value)

    def test15_both_complete_reference_bodies_all28_exact_spans(self):
        s,a,m,r=actual();bodies=reference_bodies()
        for row in r["modified_files"]:
            before,after=bodies[row["path"]];pair=S.reference_pair(A,I,E,L,r,row,before,after)
            self.assertEqual(len(pair["forward"]),14)
            self.assertEqual(L.restore_edits(after,pair["forward"]),before)
            self.assertEqual(len(after)-len(before),-602)

    def test16_reference_span_coordinate_and_body_corruption_refuse(self):
        s,a,m,r=actual();row=copy.deepcopy(r["modified_files"][0]);before,after=reference_bodies()[row["path"]]
        row["whole_byte_inverse"]["spans"][0]["utf16_start"]+=1
        with self.assertRaisesRegex(ValueError,"EXACT_UTF16_TO_UTF8_REFERENCE_WITNESSES"):
            S.reference_pair(A,I,E,L,r,row,before,after)
        with self.assertRaises(ValueError):S.reference_pair(A,I,E,L,r,r["modified_files"][0],before,after+b" ")

    def test17_complete_3453_locator_projection_and_exact_inverse(self):
        result=check_history_projection(history_projection_fixture())
        self.assertTrue(result["whole_selector_inverse"])
        self.assertTrue(result["all7_before_images_literal"])
        self.assertEqual(result["complete_current_membership"]["versions"],3453)

    def test18_missing_or_extra_history_overlay_selector_refuses(self):
        for action in ("missing","extra"):
            f=list(history_projection_fixture())
            if action=="missing":f[2]["historical_locator_overlay"]["selector_changes"].pop()
            else:f[2]["historical_locator_overlay"]["selector_changes"].append(
                copy.deepcopy(f[2]["historical_locator_overlay"]["selector_changes"][0]))
            with self.subTest(action=action):
                with self.assertRaisesRegex(ValueError,"SEVEN_EXACT_HISTORICAL_LOCATOR_INDICES"):
                    check_history_projection(tuple(f))

    def test19_changed_original_selector_or_occurrence_refuses(self):
        f=list(history_projection_fixture())
        f[2]["historical_locator_overlay"]["selector_changes"][0]["original_selector"][1][0][1]+="-changed"
        with self.assertRaisesRegex(ValueError,"EXACT_OLD_AND_CURRENT_HISTORY_SELECTORS"):
            check_history_projection(tuple(f))

    def test20_changed_projection_bytes_cannot_pass_by_count(self):
        f=history_projection_fixture();s,a,r,mr,hr,v,h,b,t,observer=f
        with mock.patch.object(B,"historical_rows",side_effect=observer):
            with self.assertRaises(ValueError):
                S.r7_history(A,I,B,a,r,v,h,mr,hr,body("proof/R7-reference-after.json"),
                             body("proof/R7-history-projection.json")+b" ",b,t,lambda *_:b"")

    def test21_complete_R7_physical_root_forward_inverse(self):
        r,b,a,blobs=full_R7_tree_fixture()
        value=S.r7_tree(A,I,r,b,a,lambda blob,size:blobs[blob])
        self.assertEqual((value["added"],value["deleted"],value["modified"]),(7,7,2))
        self.assertTrue(value["whole_tree_inverse"])

    def test22_an_extra_physical_change_cannot_hide_in_R7_counts(self):
        r,b,a,blobs=full_R7_tree_fixture();path="research/owned-fill/00000"
        a[path]={"mode":"100755","git_blob":b[path]["git_blob"],"bytes":b[path]["bytes"]}
        r["source_target"]["tree"]=I.hierarchy_hash(a)
        with self.assertRaisesRegex(ValueError,"R7_COMPLETE_FORWARD_AND_UNCHANGED_BOUNDARIES"):
            S.r7_tree(A,I,r,b,a,lambda blob,size:blobs[blob])

    def test23_real_M258_whole_pair_preserves_all256_rows(self):
        s,a,m,r=actual();before=body("bodies/M258-before.json");after=body("bodies/M258-after.json")
        patch=S.language_inverse(A,I,E,L,C,m,before,after,s["M"])
        self.assertEqual(len(after)-len(before),1036)
        self.assertEqual(L.restore_edits(after,[patch]),before)
        self.assertEqual(I.parsed(after)["exceptions"][:256],I.parsed(before)["exceptions"])

    def test24_old_or_extra_language_counts_are_refused(self):
        s,a,m,r=actual();s["M"]["counts"]={"before":248,"added":8,"after":256}
        with self.assertRaisesRegex(ValueError,"FINITE_PHYSICAL_LANGUAGE_STEP"):
            S.language_inverse(A,I,E,L,C,m,body("bodies/M258-before.json"),body("bodies/M258-after.json"),s["M"])

    def test25_full_A2544_M258_R7_format_composition_inverts(self):
        f=current_fixture();out=compose_current(f)
        final,stages,accounts=out[:3]
        self.assertEqual([x["kind"] for x in stages],["A","M","R","provenance","format"])
        self.assertTrue(S.staged_inverse(A,I,E,L,B,f["raw"],final,stages))
        self.assertEqual(len(accounts[-1]["owner_rows"]),9)
        self.assertEqual(out[6]["actual_growth"]["R7_owner_delta"],-301)

    def test26_established_language_owner_raw_before_is_mandatory(self):
        f=current_fixture();f["owner"]["owners"]["new_files"][0]["raw_row_identity"]=whole(b"not that row")
        with self.assertRaisesRegex(ValueError,"ADMITTED_COMPLETE_OWNER_LITERAL"):compose_current(f)

    def test27_R7_never_creates_a_baseline_edit_owner(self):
        f=current_fixture();out=compose_current(f);current=out[1][2]["before"]
        after_A=E.forward(f["raw"],out[1][0]["forward"])
        after_M=E.forward(after_A,out[1][1]["forward"])
        baseline={f["R"]["renamed_files"][0]["before_path"]:typed(b"owned collision\n")}
        with self.assertRaises(ValueError):
            S.r7_owner_rows(A,I,E,L,C,HERE,after_M,baseline,
                f["trees"][f["selection"]["after_metadata"]["commit"]],
                f["trees"][f["selection"]["source_target"]["commit"]],f["A"],f["R"])

    def test28_duplicate_R7_owner_row_is_a_hard_refusal(self):
        f=current_fixture();out=compose_current(f)
        stage_input=E.forward(E.forward(f["raw"],out[1][0]["forward"]),out[1][1]["forward"])
        doc=I.parsed(stage_input);doc["new_files"].append(copy.deepcopy(doc["new_files"][1]))
        with self.assertRaisesRegex(ValueError,"Duplicate declared new file"):
            S.r7_owner_rows(A,I,E,L,C,HERE,S.encoded(doc),{},
                f["trees"][f["selection"]["after_metadata"]["commit"]],
                f["trees"][f["selection"]["source_target"]["commit"]],f["A"],f["R"])

    def test29_all_nine_final_lexical_rows_match_actual_UTF8(self):
        f=current_fixture();out=compose_current(f);final=out[0]
        self.assertEqual(len(out[9]),9)
        for row in out[9]:
            self.assertEqual(final[row["utf8_start"]:row["utf8_end"]],row["complete_utf8"].encode())
            self.assertEqual(whole(row["complete_utf8"].encode()),row["raw_row_identity"])
        self.assertEqual(out[5]["original_owner_category"],"undeclared")

    def test30_bad_stage_order_or_inverse_cannot_claim_complete_preservation(self):
        f=current_fixture();out=compose_current(f);stages=copy.deepcopy(out[1])
        stages[2]["kind"]="A"
        with self.assertRaisesRegex(ValueError,"EXACT_FIVE_TYPED_STAGE_DOMAIN"):
            S.staged_inverse(A,I,E,L,B,f["raw"],out[0],stages)
        stages=copy.deepcopy(out[1]);stages[1]["forward"][0]["old"]="wrong"
        with self.assertRaises(ValueError):S.staged_inverse(A,I,E,L,B,f["raw"],out[0],stages)

    def test31_exact_96_MiB_capacity_and_one_byte_overflow(self):
        raw=b"x"*S.PUBLICATION_BLOB_CAP
        self.assertEqual(B.publication_fit(raw)["remaining_blob_bytes"],0)
        with self.assertRaisesRegex(ValueError,"FINAL_MANIFEST_MEASURED_96_MIB_LIMIT"):B.publication_fit(raw+b"x")

    def test32_new_header_limit_never_uses_an_old_small_packet_bound(self):
        with self.assertRaisesRegex(ValueError,"WHOLE_NEW_COMPACT_HEADERS_BOUNDED_128_KIB"):
            N.compact_new_provenance_bytes({"a":{"v":"x"*131072},"b":{}},["a","b"])

    def test33_owned_complete_typed_normalized_root_scope(self):
        f=source_scope_fixture();result=check_source_scope(f)
        self.assertEqual(result[1]["input_kind"],"normalized-ledger-suffix")
        self.assertEqual(len(result[-1]),len(S.INPUTS)+len(result[3]["source_observations"]))

    def test34_old_input_kind_and_unbound_DATA_are_rejected(self):
        f=source_scope_fixture();f["data"]["input_kind"]="exact-ledger-suffix"
        with self.assertRaisesRegex(ValueError,"COMPLETE_SUCCESSFUL_TYPED_BATCH_DATA"):check_source_scope(f)
        f=source_scope_fixture();f["binding"]["input_kind"]="metadata-owner-composition"
        with self.assertRaisesRegex(ValueError,"GENUINE_TYPED_SUFFIX_INPUT"):check_source_scope(f)

    def test35_boolean_or_float_process_exit_is_not_integer_zero(self):
        for value in (False,0.0,1):
            f=source_scope_fixture();f["data"]["actual_source_process_exit"]=value
            with self.subTest(value=value):
                with self.assertRaisesRegex(ValueError,"COMPLETE_SUCCESSFUL_TYPED_BATCH_DATA"):check_source_scope(f)

    def test36_wrong_exact_repaired_case_source_or_method_refuses(self):
        for field in ("source","methods"):
            f=source_scope_fixture()
            if field=="source":f["contract"]["case_suites"]["normalized"][field]=whole(b"old failing tests")
            else:f["contract"]["case_suites"]["normalized"][field][0]="test_stale"
            with self.subTest(field=field):
                with self.assertRaisesRegex(ValueError,"LITERAL_PREDECESSOR_SUITE_SOURCE_AND_NAMES"):check_source_scope(f)

    def test37_missing_ninth_export_and_fake_owner_admission_refuse(self):
        f=source_scope_fixture();del f["data"]["source_input_files"]["terminal.json"]
        with self.assertRaisesRegex(ValueError,"NINE_BATCH_OUTPUTS_NEVER_RELABELLED"):check_source_scope(f)
        f=source_scope_fixture();f["data"]["normalized_input_custody"]["new_registration_performed"]=True
        with self.assertRaisesRegex(ValueError,"NO_INVENTED_OWNER_OR_NATIVE_CREDIT"):check_source_scope(f)

    def test38_positive_complete_observations_include_all_normalized_cases(self):
        f,records=observation_fixture();value=verify_observations(f,records)
        self.assertEqual(value["cases"]["normalized"]["count"],60)
        self.assertEqual(value["cases"]["literal_A"]["count"],22)

    def test39_failed_source_phase_cannot_be_accepted_from_report_counts(self):
        f,records=observation_fixture()
        rewrite_observation(f,records,"normalized-phase.json",lambda x:x.update(exit_code=1,status="FAIL"))
        with self.assertRaises(ValueError):verify_observations(f,records)

    def test40_incomplete_or_skipped_case_is_not_same_job_success(self):
        f,records=observation_fixture()
        rewrite_observation(f,records,"normalized-cases.json",lambda x:x.update(skipped=1))
        with self.assertRaisesRegex(ValueError,"ALL_REQUIRED_CASES_WITH_NO_FAILURES"):verify_observations(f,records)

    def test41_actual_literal_gzip_reader_restores_all_nine_and_observations(self):
        f,raw,catalog,source,objects,read=gzip_fixture()
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);repo=root/"repo";repo.mkdir()
            receipt=restore_owned(f,read,repo,root/"restore")
            for name,value in source.items():self.assertEqual((root/"restore"/"export"/name).read_bytes(),value)
            self.assertEqual(receipt["status"],"RESTORED_EXACT_NINE_OUTPUT_NORMALIZED")

    def test42_gzip_CRC_failure_is_not_a_whole_inverse(self):
        f,raw,catalog,source,objects,read=gzip_fixture(corrupt=True)
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);repo=root/"repo";repo.mkdir()
            with self.assertRaises((ValueError,OSError,zlib.error)):restore_owned(f,read,repo,root/"restore")

    def test43_literal_helpers_and_pending_authority_fields(self):
        s=S.selected(A,I,body("archive-path-selection.json"))
        for key in ("current_successful_input","Root_DATA","execution_authority","current_ownership"):
            self.assertIsNone(s[key])
        self.assertEqual(S.LIBRARIES["continue_normalized_suffix.py"],whole(body("continue_normalized_suffix.py")))
        self.assertEqual(S.PUBLICATION_BLOB_CAP,N.PUBLICATION_BLOB_CAP)
        self.assertEqual(S.LIBRARIES["append_accepted_ledger.py"],whole(body("append_accepted_ledger.py")))

    def test44_changed_selection_or_current_grant_is_not_source_authority(self):
        s,a,m,r=actual();s["execution_authority"]={"owned":"not permitted"}
        with self.assertRaises(ValueError):S.selected(A,I,S.encoded(s))
        self.assertEqual(S.selected(A,I,body("archive-path-selection.json"))["producer"]["Root_DATA"],None)

    def test45_any_active_Lean_or_registry_tuple_change_refuses(self):
        for path in ("lean/P196/Foundation.lean","lean/registry.d/x.json","tools/check.py",".github/workflows/ci.yml"):
            before={path:typed(b"owned\n")};after={path:typed(b"changed\n")}
            with self.subTest(path=path):
                with self.assertRaisesRegex(ValueError,"ALL_ACTIVE_LEAN_REGISTRY_NATIVE_TOOLS_WORKFLOWS_LITERAL"):
                    S.protected_boundaries(A,I,[before,after])

    def test46_fresh_output_and_symlink_guards_are_literal(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);file=root/"owned";file.write_bytes(b"owned\n");link=root/"link";link.symlink_to(file)
            with self.assertRaises(ValueError):S.read_file(link)
            saved=copy.deepcopy(S.STATE);S.STATE["outputs"]={}
            try:
                S.emit(A,root,"terminal.json",b"owned\n")
                with self.assertRaises(ValueError):S.emit(A,root,"terminal.json",b"again\n")
            finally:S.STATE.clear();S.STATE.update(saved)

    def test47_complete_normalized_predecessor_four_stage_and_owner_join(self):
        f=incoming_fixture();initial,owner,proof=verify_incoming(f)
        self.assertEqual(initial,f["raws"]["continued.manifest.json"])
        self.assertTrue(proof["whole_four_stage_inverse"])
        self.assertTrue(proof["lossless_format_and_lexical_owner_verified"])
        self.assertFalse(owner["original_owner_established"])

    def test48_failed_prior_terminal_is_not_relabelled_success(self):
        f=incoming_fixture();mutate_output(f,"terminal.json",lambda x:x.update(status="FAILED"))
        with self.assertRaisesRegex(ValueError,"COMPLETE_SUCCESSFUL_BATCH_TERMINAL"):verify_incoming(f)

    def test49_corrupt_prior_format_inverse_refuses_even_with_rebound_output_hash(self):
        f=incoming_fixture()
        mutate_output(f,"continuation.patches.json",lambda x:x["stages"][-1]["inverse"].update(before=whole(b"wrong")))
        with self.assertRaises(ValueError):verify_incoming(f)

    def test50_stale_actual_lexical_owner_coordinates_refuse(self):
        f=incoming_fixture()
        mutate_output(f,"row-accounting.json",lambda x:x["lexical_owner_regeneration"]["witnesses"][1].update(utf8_start=0))
        with self.assertRaisesRegex(ValueError,"COMPLETE_ACTUAL_PREDECESSOR_LEXICAL_WITNESS"):verify_incoming(f)

    def test51_missing_original_historical_body_is_not_reused_read_credit(self):
        f=incoming_fixture()
        mutate_output(f,"tree-proof.json",lambda x:x["lossless_history_expansion"]["original_compact_bodies"].update(
            history_utf8="{}"))
        with self.assertRaises(ValueError):verify_incoming(f)

    def test52_prior_candidate_tree_and_owner_pointer_are_complete(self):
        f=incoming_fixture();f["candidate"]["tree"]="0"*40
        with self.assertRaisesRegex(ValueError,"WHOLE_ACTUAL_PREDECESSOR_CANDIDATE_JOIN"):verify_incoming(f)


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--result",required=True);args=parser.parse_args()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(ArchivePathTests)
    if suite.countTestCases()!=52:raise RuntimeError("EXACT52_ARCHIVE_PATH_CASES")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    report={"schema":S.SCHEMA+".owned-fixtures","status":"PASS" if result.wasSuccessful() else "FAIL",
        "cases":52,"ran":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
        "skipped":len(result.skipped),"fixture_names":unittest.defaultTestLoader.getTestCaseNames(ArchivePathTests),
        "synthetic_DATA_is_not_genuine_admission":True,"current_production_input_admitted":False,
        "original_requests":0,"native_commands":0}
    with Path(args.result).open("xb") as stream:stream.write(I.encoded(report))
    return 0 if result.wasSuccessful() and result.testsRun==52 and not result.skipped else 1

if __name__=="__main__":
    raise SystemExit(main())
