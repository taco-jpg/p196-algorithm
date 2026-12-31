#!/usr/bin/env python3
"""Owned tests of the finite batch. Synthetic DATA is never a genuine adoption."""
from pathlib import Path
import argparse
import copy
import gzip
import hashlib
import importlib.util
import json
import os
import tempfile
import unittest
from unittest import mock

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("owned_remaining_batch",HERE/"batch_ledger.py")
B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
A,I,E,L,C,M,R=B.load_libraries(HERE)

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

def history_fixture(normalized=True):
    old=b"owned old\n";new=b"owned later\n";new2=b"owned exact new\n"
    def original(blob,where,version,canonical,kind):
        return {"original_path":where,"original_identity":whole(blob),"original_mode":"100644",
            "original_type":"blob","source_snapshot":("a" if version=="before" else "b")*40,
            "occurrences":[{"version":version,"snapshot":("a" if version=="before" else "b")*40,
                            "kind":"M" if where=="old/workflow" else "A","interval":"owned"}],
            "canonical_path":canonical,"preservation":kind,"status_policy":"OWNED_UNVERIFIED"}
    before=original(old,"old/workflow","before","research/history/old","existing_exact_alias")
    later=original(new,"old/workflow","after","research/history/later","existing_exact_alias")
    added=original(new2,"old/new","after","research/new","physical_new_content")
    rows=[before,later,added]
    predecessor={**before,"retained_predecessor_occurrences":before["occurrences"]}
    def alias(row):
        return {"stage":"owned","original_path":row["original_path"],"canonical_path":row["canonical_path"],
                "mode":"100644","identity":row["original_identity"],"source_snapshot":row["source_snapshot"],
                "logical_subject_path":row["canonical_path"],"qualification":"OWNED exact tuple"}
    table={"stages":[{"name":"owned"}],
        "new_files":[{"path":"research/new","blob":whole(new2)["git_blob"],"mode":"100644","bytes":len(new2)}],
        "opaque_content_aliases":[alias(later)],"retained_predecessor_aliases":[alias(before)],
        "within_attachment_aliases":[],"counts":{"original_path_versions":3,"preserved_predecessor_versions":1}}
    sidecar={"all_versions_count":3,"all_before_image_count":1,
             "complete_before_versions":[{"complete_manifest_row":before,"before_occurrences":before["occurrences"],
                                         "runtime_selectors":[{"kind":"retained_predecessor_aliases","original_path":"old/workflow"}]}],
             "selected_opaque_alias_versions":[{"original_path":"old/workflow","git_blob":whole(new)["git_blob"]}],
             "selected_within_alias_versions":[],
             "selected_retained_existing_versions":[{"original_path":"old/workflow","git_blob":whole(old)["git_blob"]}],
             "complete_obligation_coverage":[],
             "complete_original_version_inverse":[{"path":r["original_path"],
                 "tuple":["100644","blob",r["original_identity"]["git_blob"],r["original_identity"]["bytes"]],
                 "occurrences":r["occurrences"]} for r in rows]}
    for r in rows:
        sidecar["complete_obligation_coverage"].append({"original_path":r["original_path"],"mode":"100644",
            "identity":r["original_identity"],"source_snapshot":r["source_snapshot"],"occurrences":r["occurrences"],
            "canonical_path":r["canonical_path"],"preservation":r["preservation"],
            "runtime_selectors":B.historical_selectors(table,r)})
    if normalized:
        omitted={"kind":"opaque_content_aliases","original_path":"old/workflow",
            "canonical_path":before["canonical_path"],"git_blob":whole(old)["git_blob"],"bytes":len(old),
            "mode":"100644","identity":whole(old),"source_snapshot":before["source_snapshot"],
            "occurrences":before["occurrences"],"selected_same_kind_version":{
                "identity":whole(new),"canonical_path":later["canonical_path"],"source_snapshot":later["source_snapshot"]}}
    else:
        omitted={"kind":"existing_exact_alias","complete_manifest_row":before,"selected_later_row":later}
    sidecar["omitted_runtime_aliases"]=[omitted]
    base={before["canonical_path"]:typed(old),later["canonical_path"]:typed(new)}
    target={**base,"research/new":typed(new2)}
    bodies={whole(x)["git_blob"]:x for x in (old,new,new2)}
    return table,{"rows":rows,"retained_predecessor_versions":[predecessor]},sidecar,base,target,bodies

def check_history(f):
    table,manifest,sidecar,base,target,bodies=f
    return B.historical_rows(A,I,table,manifest,sidecar,base,target,lambda sha,size:bodies[sha])

def phase(label,stdout=b"owned stdout\n",stderr=b""):
    value={"label":label,"exit_code":0,"status":"PASS","failure":None,"spawn_outcome":"PROCESS_RETURNED",
           "stream_complete":True,"overflow":False,"cleanup":{"complete":True,"survivors":[],"errors":[]},
           "streams":{name:{"path":"/owned/phases/"+label+"."+name,"identity":whole(raw)}
                      for name,raw in (("stdout",stdout),("stderr",stderr))}}
    return I.encoded(value),stdout,stderr

def observations_fixture():
    job={"run_id":1,"run_attempt":1,"job_id":2,"activation_commit":"a"*40}
    candidate={"commit":"0"*40,"tree":"b"*40}
    commit_raw=("tree "+candidate["tree"]+"\nparent "+B.PRODUCER["source_target"]["commit"]+
                "\nauthor Owned <owned@example.invalid> 1 +0000\ncommitter Owned <owned@example.invalid> 1 +0000\n\nowned\n").encode()
    candidate["commit"]=hashlib.sha1(b"commit "+str(len(commit_raw)).encode()+b"\0"+commit_raw).hexdigest()
    files={name:whole(("owned "+name+"\n").encode()) for name in A.APPEND_FILES}
    controls={"controller_source":B.PRODUCER["SOURCE"],"root_source_review":B.PRODUCER["Root_SOURCE"],
              "specification":B.PRODUCER["current_spec"],"bundle_files":B.PRODUCER["bundle_files"],
              "input_DATA_adoption":B.PRODUCER["previous_DATA"],"owned_fixture_not_authority":True}
    data={"Root-controls.json":I.encoded(controls),"candidate.json":I.encoded(candidate),"candidate-commit.raw":commit_raw}
    phases=[];selected={name:{"catalog_path":"append/"+name,"identity":pin} for name,pin in files.items()}
    for suite,count in (("append",52),("wrapper",30)):
        data[suite+"-cases.json"]=I.encoded({"schema":"p196.ledger-append.runtime.v1.owned-cases",
            "suite":suite,"count":count,"complete":True,"successful":True,"failures":0,"errors":0,
            "skips":0,"native_commands":0,"methods":["Owned."+name for name in B.PRODUCER["case_names"][suite]]})
        triple=phase("owned-cases-"+suite)
        value=M.metadata_phase(I,*triple,"-cases-"+suite);phases.append(value["complete_record"])
        for (suffix,ext),raw in zip((("phase","result.json"),("stdout","stdout"),("stderr","stderr")),triple):
            key=suite+"-cases-"+suffix+(".json" if suffix=="phase" else ".txt")
            data[key]=raw;selected["observations/"+key]={"catalog_path":"phases/owned-cases-"+suite+"."+ext,"identity":whole(raw)}
    triple=phase("owned-accepted-ledger-append")
    source_phase=M.metadata_phase(I,*triple,"-accepted-ledger-append");phases.append(source_phase["complete_record"])
    for (suffix,ext),raw in zip((("phase","result.json"),("stdout","stdout"),("stderr","stderr")),triple):
        key="append-"+suffix+(".json" if suffix=="phase" else ".txt")
        data[key]=raw;selected["observations/"+key]={"catalog_path":"phases/owned-accepted-ledger-append."+ext,"identity":whole(raw)}
    gates={name:{"exit_code":0,"status":"PASS","scope":candidate} for name in ("physical-migration","preservation")}
    execution={"schema":"p196.ledger-append.runtime.v1.execution",
        "controller_event":{"run_id":job["run_id"],"attempt":job["run_attempt"],"controller":job["activation_commit"]},
        "controls":whole(data["Root-controls.json"]),"specification":B.PRODUCER["current_spec"],
        "fixed_source_target":B.PRODUCER["source_target"],"candidate":candidate,
        "native_commands":0,"original_artifact_requests":0,"original_log_requests":0,
        "full_generation":None,"final_context_acceptance":None,"phases":phases,
        "append_export":{"actual_append_complete":True,"complete_original_outputs":files,
                         "terminal":files["terminal.json"],"report":files["append-report.json"],
                         "source_process":source_phase["complete_record"]},
        "canonical_gates":gates,"status":"EXACT_MAP_AND_CURRENT_TWO_GATES_PASS"}
    data["execution.json"]=I.encoded(execution)
    for name,raw in data.items():
        selected.setdefault("observations/"+name,{"catalog_path":"owned-observations/"+name,"identity":whole(raw)})
    records={name:{"identity":whole(raw),"complete_utf8":raw.decode()} for name,raw in data.items()}
    bridge={"same_job":job,"source_observations":{n:whole(v) for n,v in data.items()},
            "source_phase":source_phase,"canonical_gates":gates,
            "guard_observation":{"same_job":job,"count":12,"passed":12,"successful":True,
                                 "failures":0,"errors":0,"skips":0,"evidence":whole(b"owned later guard observation")}}
    custody={"candidate":candidate,"custody":{"commit":"c"*40,"tree":"d"*40},"selected_files":selected}
    return bridge,custody,records,files

def rewrite_observation(bridge,records,name,change):
    doc=I.parsed(records[name]["complete_utf8"].encode());change(doc);raw=I.encoded(doc)
    records[name]={"identity":whole(raw),"complete_utf8":raw.decode()}
    bridge["source_observations"][name]=whole(raw)

def catalog_fixture():
    bridge,custody,records,files=observations_fixture()
    expected={**files,**{"observations/"+k:v["identity"] for k,v in records.items()}}
    source={name:("owned "+name+"\n").encode() for name in A.APPEND_FILES}
    source.update({"observations/"+k:v["complete_utf8"].encode() for k,v in records.items()})
    rows=[];objects={}
    for number,(name,raw) in enumerate(sorted(source.items())):
        wire=gzip.compress(raw,mtime=0);part={"path":"files/%04d/0000.gzpart"%number,"offset":0,"identity":whole(wire)}
        objects[whole(wire)["git_blob"]]=wire
        rows.append({"path":custody["selected_files"][name]["catalog_path"],"identity":whole(raw),"compression":"gzip",
                     "compressed_identity":whole(wire),"parts":[part],"whole_inverse_verified":True})
    catalog={"schema":"p196.ledger-append.runtime.v1.Git-custody","candidate":custody["candidate"],
        "source":B.PRODUCER["SOURCE"],"Root_DATA":B.PRODUCER["previous_DATA"],"files":rows,
        "canonical_gates":bridge["canonical_gates"],"full_generation":None,"native_acceptance":None}
    raw=I.encoded(catalog);custody["catalog"]=whole(raw);custody["catalog_files"]=len(rows);custody["catalog_parts"]=len(rows)
    leaves={"catalog.json":typed(raw)}
    for row in rows:
        for part in row["parts"]:
            leaves[part["path"]]={"mode":"100644","git_blob":part["identity"]["git_blob"],"bytes":part["identity"]["bytes"]}
    custody["custody"]["tree"]=I.hierarchy_hash(leaves)
    return bridge,custody,records,files,expected,catalog,raw,leaves,objects

def scope_fixture():
    bridge,custody,records,files,expected,catalog,raw,leaves,objects=catalog_fixture()
    bridge.update(schema=B.SCHEMA+".current1281-input",consumed_source=B.PRODUCER["SOURCE"],
        producer_source_adoption=B.PRODUCER["Root_SOURCE"],prior_metadata_DATA=B.PRODUCER["previous_DATA"],
        owned_cases=B.PRODUCER["required_actual_cases"],owned_cases_complete=True,new_registration_performed=False,
        original_owner_category="undeclared",original_owner_established=False,native_acceptance=None,git_custody=custody)
    selection={"source_target":{"commit":"e"*40,"tree":"f"*40}}
    selection_pin=whole(I.encoded(selection))
    adoption={"schema":"p196.Root-ledger-input-DATA.v1","status":"ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT",
        "author":"/root","input_kind":"ledger-append","source_program":B.PRODUCER["program"],
        "source_target":B.PRODUCER["source_target"],"producer_SOURCE":B.PRODUCER["SOURCE"],
        "producer_SOURCE_adoption":B.PRODUCER["Root_SOURCE"],"actual_source_process_exit":0,
        "actual_source_process_complete":True,"native_acceptance":None,"execution_authority":None,
        "source_input_files":files,"current_successful_input":files["appended.manifest.json"],
        "append_input_custody":bridge,"actual_candidate":custody["candidate"],"actual_custody":custody["custody"],
        "qualification":"OWNED SYNTHETIC FIXTURE ONLY; not a real Root decision."}
    adoption_raw=I.encoded(adoption)
    binding={"schema":"p196.ledger-append.input-binding.v1","status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT",
        "profile":selection_pin,"input_kind":"ledger-append","source_base":B.PRODUCER["source_target"],
        "source_target":selection["source_target"],"execution_authority":None,"source_input_files":files,
        "current_successful_input":files["appended.manifest.json"],"Root_DATA_adoption":whole(adoption_raw)}
    return selection,selection_pin,binding,adoption

def check_scope(f):
    selection,pin,binding,adoption=f
    raw=I.encoded(adoption);binding["Root_DATA_adoption"]=whole(raw)
    return B.input_scope(A,I,selection,pin,I.encoded(binding),raw)

class BatchTests(unittest.TestCase):
    def test01_exact_literal_libraries_and_current1281_producer(self):
        for name,pin in B.LIBRARIES.items():
            self.assertEqual(whole(A.read_file(HERE/name)),pin)
        self.assertEqual(B.PRODUCER["SOURCE"]["git_blob"],"5bd1ac614c6b7361f1a03fd10d762a75b58142a7")
        self.assertEqual(B.PRODUCER["Root_SOURCE"]["git_blob"],"64cd67afae4203111101f9d631dc7f0304322df0")
        self.assertEqual(B.PRODUCER["Root_INPUT"]["git_blob"],"922b10a68575f92b652ab1f35c5693ce42118485")
        self.assertEqual(B.PRODUCER["required_actual_cases"],{"append":52,"wrapper":30,"guard":12,"total":94})
        self.assertEqual(B.LIMITS,A.LIMITS)
        producer_source=I.parsed(A.read_file(HERE/"producer"/"current1281-SOURCE.json"))
        self.assertEqual(B.PRODUCER["bundle_files"],producer_source["bundle_files"])
        self.assertEqual(len(B.PRODUCER["bundle_files"]),44)
        for name,key in (("Root-current1281-SOURCE.json","Root_SOURCE"),("Root-current1281-INPUT.json","Root_INPUT")):
            raw=A.read_file(HERE/"producer"/name)
            self.assertEqual(whole(raw),B.PRODUCER[key])
            value=I.parsed(raw)
            self.assertEqual(value["SOURCE" if key=="Root_SOURCE" else "controller_SOURCE"],B.PRODUCER["SOURCE"])
        self.assertEqual(B.PRODUCER["program"],producer_source["bundle_files"]["append_metadata_input.py"])

    def test02_complete_four_real_A_tables_combine_without_row_or_alias_rewrites(self):
        components=[]
        for name in ("A1538","A749","A618","A1220"):
            raw=A.read_file(HERE/"tables"/(name+".json"))
            components.append({"table":I.parsed(raw),"table_pin":whole(raw)})
        combined=B.combine_tables(A,I,components)
        raw=A.read_file(HERE/"tables"/"combined.json")
        self.assertEqual(B.encoded(combined),raw)
        self.assertEqual(combined["counts"],{"added":4125,"modified":0,"deleted":0,"base_files":77420,"target_files":81545})
        self.assertEqual([len(combined[k]) for k in B.ALIAS_KEYS],[91,286,0,4212])
        profile=B.source_profile(A,combined,whole(raw),whole(b"owned contract"),[])
        self.assertEqual(A.selected_table(I,profile,raw),combined)
        selection=I.parsed(A.read_file(HERE/"selection.json"))
        B.validate_selection(A,I,selection)
        actual,again,_,proofs,owners=B.load_physical_inputs(A,I,HERE,selection)
        self.assertEqual(again,combined)
        self.assertEqual(len(actual),4);self.assertEqual(len(proofs),4)
        self.assertEqual([x["selection"]["name"] for x in owners],["M225-226","M226-240"])
        self.assertEqual(owners[-1]["table"]["current_A_join"]["Root_adoption"],None)
        self.assertEqual(owners[-1]["table"]["intermediate_owner_commits"],[])

    def test03_A_order_gap_and_extra_M_are_refused(self):
        components=[]
        for name in ("A1538","A749"):
            raw=A.read_file(HERE/"tables"/(name+".json"))
            components.append({"table":I.parsed(raw),"table_pin":whole(raw)})
        with self.assertRaisesRegex(Exception,"EXACT_COMPONENT_A_CHAIN"):
            B.combine_tables(A,I,list(reversed(components)))
        wrong=copy.deepcopy(components);wrong[1]["table"]["counts"]["modified"]=1
        with self.assertRaisesRegex(Exception,"COMPONENT_A_ONLY"):B.combine_tables(A,I,wrong)
        wrong=copy.deepcopy(components);wrong[1]["table"]["source_base"]["commit"]="0"*40
        with self.assertRaisesRegex(Exception,"EXACT_COMPONENT_A_CHAIN"):B.combine_tables(A,I,wrong)

    def test04_duplicate_A_destinations_cannot_be_hidden_by_combining(self):
        components=[]
        for name in ("A1538","A749"):
            raw=A.read_file(HERE/"tables"/(name+".json"))
            components.append({"table":I.parsed(raw),"table_pin":whole(raw)})
        components[1]["table"]["new_files"][0]["path"]=components[0]["table"]["new_files"][0]["path"]
        with self.assertRaisesRegex(Exception,"COMBINED_NEW_PATH_UNIQUENESS"):B.combine_tables(A,I,components)

    def test05_unbound_source_template_cannot_execute(self):
        selection=I.parsed(A.read_file(HERE/"selection-template.json"))
        self.assertIsNone(selection["Root_DATA"])
        self.assertIsNone(selection["execution_authority"])
        self.assertEqual(len(selection["language_plans"]),4)
        self.assertEqual([x["name"] for x in selection["metadata_owners"]],["M225-226","M226-240"])
        # A sealed future selection may fill its mandatory physical records, but the
        # original source template retains the actual missing fields.
        if selection["metadata_owners"][1]["table"] is None:
            with self.assertRaisesRegex(Exception,"UNBOUND_METADATA_OWNER"):B.validate_selection(A,I,selection)
        else:
            bad=copy.deepcopy(selection);bad["metadata_owners"][1]["table"]=None
            with self.assertRaisesRegex(Exception,"UNBOUND_METADATA_OWNER"):B.validate_selection(A,I,bad)

    def test06_absent_DATA_and_false_complete_source_process_refuse(self):
        f=scope_fixture();self.assertEqual(check_scope(f)[1]["input_kind"],"ledger-append")
        bad=copy.deepcopy(f);bad[3]["actual_source_process_complete"]=False
        with self.assertRaisesRegex(Exception,"CURRENT1281_TYPED_ROOT_DATA"):check_scope(bad)
        bad=copy.deepcopy(f);del bad[3]["append_input_custody"]
        with self.assertRaisesRegex(Exception,"CURRENT1281_COMPLETE_TYPED_CUSTODY"):check_scope(bad)

    def test07_exact_current94_scope_rejects_old88_or95_counts(self):
        f=scope_fixture();check_scope(f)
        for count in (88,95):
            bad=copy.deepcopy(f);bad[3]["append_input_custody"]["owned_cases"]={"total":count}
            with self.assertRaisesRegex(Exception,"CURRENT1281_COMPLETE_TYPED_CUSTODY"):check_scope(bad)

    def test08_metadata_output_cannot_be_relabelled_as_current_append(self):
        f=scope_fixture()
        for field,value in (("input_kind","metadata-owner-composition"),("source_program",B.LIBRARIES["append_accepted_ledger.py"])):
            bad=copy.deepcopy(f);bad[3][field]=value
            with self.assertRaisesRegex(Exception,"CURRENT1281_TYPED_ROOT_DATA"):check_scope(bad)

    def test09_wrong_source_adoption_or_future_authority_refuses(self):
        f=scope_fixture()
        for field in ("producer_SOURCE","producer_SOURCE_adoption"):
            bad=copy.deepcopy(f);bad[3][field]=whole(b"wrong source")
            with self.assertRaisesRegex(Exception,"CURRENT1281_TYPED_ROOT_DATA"):check_scope(bad)
        bad=copy.deepcopy(f);bad[2]["execution_authority"]={"owned":"not permitted"}
        with self.assertRaisesRegex(Exception,"GENUINE_BATCH_INPUT_BINDING"):check_scope(bad)

    def test10_actual_owned_catalog_reconstructs_every_typed_leaf(self):
        f=catalog_fixture();catalog,typed_rows,selected=B.catalog_members(A,I,M,f[6],f[1],f[4])
        self.assertEqual(typed_rows,f[7]);self.assertEqual(set(selected),set(f[4]))
        self.assertEqual(len(selected),23)
        raw=b"".join((r["mode"]+" blob "+r["git_blob"]+" "+str(r["bytes"])).encode()+b"\t"+path.encode()+b"\0"
                     for path,r in sorted(typed_rows.items()))
        self.assertEqual(R.typed_tree(M,I,raw,f[1]["custody"]["tree"]),typed_rows)

    def test11_catalog_missing_duplicate_or_noncontiguous_parts_refuse(self):
        for mutation in ("duplicate","missing","offset"):
            f=catalog_fixture();c=f[5];custody=f[1]
            if mutation=="duplicate":c["files"].append(copy.deepcopy(c["files"][0]));custody["catalog_files"]+=1
            elif mutation=="missing":c["files"].pop();custody["catalog_files"]-=1
            else:c["files"][0]["parts"][0]["offset"]=1
            raw=I.encoded(c);custody["catalog"]=whole(raw)
            with self.assertRaises(Exception):B.catalog_members(A,I,M,raw,custody,f[4])

    def test12_catalog_source_DATA_or_candidate_mismatch_refuses(self):
        for key,value in (("source",whole(b"old source")),("Root_DATA",whole(b"other DATA")),("candidate",{"commit":"e"*40,"tree":"f"*40})):
            f=catalog_fixture();f[5][key]=value;raw=I.encoded(f[5]);f[1]["catalog"]=whole(raw)
            with self.assertRaisesRegex(Exception,"CURRENT1281_CATALOG_SOURCE_SCOPE"):
                B.catalog_members(A,I,M,raw,f[1],f[4])

    def test13_literal_gzip_reader_checks_complete_owned_bytes_and_CRC(self):
        f=catalog_fixture();row=f[5]["files"][0]
        with tempfile.TemporaryDirectory() as tmp:
            dest=Path(tmp)/"clear"
            proof=R.inflate_member(A,Path(tmp),row,dest,lambda repo,args,cap:f[8][args[2]])
            self.assertEqual(whole(dest.read_bytes()),row["identity"]);self.assertTrue(proof["gzip_CRC_verified"])
        wire=bytearray(f[8][row["compressed_identity"]["git_blob"]]);wire[-8]^=1
        changed=copy.deepcopy(row);changed["compressed_identity"]=whole(bytes(wire))
        changed["parts"][0]["identity"]=whole(bytes(wire))
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(Exception):
                R.inflate_member(A,Path(tmp),changed,Path(tmp)/"clear",lambda repo,args,cap:bytes(wire))

    def test14_literal_gzip_reader_refuses_trailing_member_and_inflated_overflow(self):
        f=catalog_fixture();row=f[5]["files"][0];wire=f[8][row["compressed_identity"]["git_blob"]]
        for mutation in ("trailing","overflow"):
            changed=copy.deepcopy(row);actual=wire
            if mutation=="trailing":
                actual=wire+gzip.compress(b"unselected",mtime=0)
                changed["compressed_identity"]=whole(actual);changed["parts"][0]["identity"]=whole(actual)
            else:changed["identity"]["bytes"]=0
            with tempfile.TemporaryDirectory() as tmp:
                with self.assertRaises(Exception):
                    R.inflate_member(A,Path(tmp),changed,Path(tmp)/"clear",lambda repo,args,cap:actual)

    def test15_complete_owned_current_job_observations_join82_plus12(self):
        bridge,custody,records,_=observations_fixture()
        out=B.current_observations(A,I,M,bridge,custody,records)
        self.assertEqual(out["source_case_count"],82)
        self.assertEqual(out["later_guard_cases"]["count"],12)
        self.assertFalse(out["native_acceptance_transferred"])

    def test16_missing_case_name_or_altered_count_refuses(self):
        for mutation in ("method","count"):
            bridge,custody,records,_=observations_fixture()
            def alter(doc):
                if mutation=="method":doc["methods"][-1]="Owned.test_missing"
                else:doc["count"]=51
            rewrite_observation(bridge,records,"append-cases.json",alter)
            with self.assertRaisesRegex(Exception,"EXACT_CURRENT1281_CASE_NAMES"):
                B.current_observations(A,I,M,bridge,custody,records)

    def test17_failed_or_incomplete_phase_stream_is_not_source_success(self):
        bridge,custody,records,_=observations_fixture()
        rewrite_observation(bridge,records,"append-phase.json",lambda d:d.update(stream_complete=False))
        with self.assertRaisesRegex(Exception,"METADATA_COMPLETE_ACTUAL_PROCESS"):
            B.current_observations(A,I,M,bridge,custody,records)
        bridge,custody,records,_=observations_fixture()
        raw=b"changed stderr";records["append-stderr.txt"]={"identity":whole(raw),"complete_utf8":raw.decode()}
        bridge["source_observations"]["append-stderr.txt"]=whole(raw)
        with self.assertRaisesRegex(Exception,"IDENTITY"):
            B.current_observations(A,I,M,bridge,custody,records)

    def test18_wrong_actual_job_or_activation_head_refuses(self):
        for key in ("run_id","activation_commit"):
            bridge,custody,records,_=observations_fixture()
            bridge["same_job"][key]=3 if key=="run_id" else "f"*40
            with self.assertRaisesRegex(Exception,"EXACT_CURRENT1281_EXECUTION"):
                B.current_observations(A,I,M,bridge,custody,records)

    def test19_failed_or_wrong_scope_canonical_gates_are_preserved_as_refusals(self):
        for mutation in ("failed","scope"):
            bridge,custody,records,_=observations_fixture()
            def alter(d):
                gate=d["canonical_gates"]["preservation"]
                if mutation=="failed":gate.update(exit_code=1,status="FAILED")
                else:gate["scope"]={"commit":"f"*40,"tree":"e"*40}
                bridge["canonical_gates"]=copy.deepcopy(d["canonical_gates"])
            rewrite_observation(bridge,records,"execution.json",alter)
            with self.assertRaisesRegex(Exception,"CURRENT1281_GATES_PASS"):
                B.current_observations(A,I,M,bridge,custody,records)

    def test20_existing_owner_is_derived_from_complete_current_row(self):
        f=batch_fixture();known=f["owner"]["owners"]["new_files"][0]
        prior={"owner_category":"new_files","owner_established":True,"original_path":B.LANGUAGE,
               "pointer":known["pointer"],"row":known["row"],"raw_row_identity":known["raw_row_identity"]}
        established={"schema":"p196.metadata-established-owner-continuation.v1",
            "status":"DERIVED_FROM_VERIFIED_CURRENT_METADATA_OUTPUT","original_owner_category":"undeclared",
            "original_owner_established":False,"new_registration_performed":False,"native_acceptance":None,
            "owners":{B.LANGUAGE:prior}}
        report={"input_custody":{"input_kind":"metadata-owner-composition","Root_DATA_adoption":B.PRODUCER["previous_DATA"],
                "input_whole_inverse":True,"metadata_custody":{"established_owner_continuation":established}}}
        with mock.patch.dict(B.CONFIG,{"language_steps":f["plans"]}):
            owner=B.derive_established_owner(A,I,E,L,C,Path("."),f["raw"],report,f["baseline"])
            self.assertEqual(owner["owners"]["new_files"][0]["row"],known["row"])
            self.assertFalse(owner["new_registration_performed"])
            self.assertEqual(owner["original_owner_category"],"undeclared")
            prior["raw_row_identity"]=whole(b"wrong raw row")
            with self.assertRaisesRegex(Exception,"ESTABLISHED_OWNER_WHOLE_RAW_ROW"):
                B.derive_established_owner(A,I,E,L,C,Path("."),f["raw"],report,f["baseline"])

    def test21_duplicate_or_missing_owner_never_registers_a_replacement(self):
        f=batch_fixture();doc=I.parsed(f["raw"]);doc["new_files"].append(copy.deepcopy(doc["new_files"][0]))
        with self.assertRaises(Exception):
            owner_from_manifest(I.encoded(doc),f["plans"][0]["before"])
        f["owner"]["owner_category"]="undeclared"
        unit=f["language"][0]
        with self.assertRaisesRegex(Exception,"ONLY_ESTABLISHED_NEW_OWNER_CONTINUES"):
            B.modify_language(A,I,E,L,C,Path("."),f["raw"],f["baseline"],f["trees"]["a"*40],f["trees"]["b"*40],
                unit["table"],(f["bodies"][unit["selection"]["before"]["git_blob"]],f["bodies"][unit["selection"]["after"]["git_blob"]]),
                unit["selection"],f["owner"])

    def test22_M5_original_count_shape_retains_exact591_or_owned_insertion(self):
        f=batch_fixture();unit=f["language"][0];selected=unit["selection"]
        before=f["bodies"][selected["before"]["git_blob"]];after=f["bodies"][selected["after"]["git_blob"]]
        patch=B.language_inverse(A,I,E,L,C,unit["table"],before,after,selected)
        self.assertEqual(L.restore_edits(after,[patch]),before)
        self.assertNotIn("added",unit["table"]["exception_counts"])

    def test23_single_tail_owner_replays_all14_rows_without_intermediate_commits(self):
        f=batch_fixture();unit=f["language"][1];selected=unit["selection"]
        before=f["bodies"][selected["before"]["git_blob"]];after=f["bodies"][selected["after"]["git_blob"]]
        patch=B.language_inverse(A,I,E,L,C,unit["table"],before,after,selected)
        self.assertEqual(len(I.parsed(after)["exceptions"])-len(I.parsed(before)["exceptions"]),14)
        self.assertEqual(E.forward(before,[patch]),after)

    def test24_all_four_constituent_whole_inverses_are_explicit(self):
        f=batch_fixture()
        with mock.patch.dict(B.CONFIG,{"language_steps":f["plans"]}):
            pairs=B.constituent_language_proofs(A,I,E,L,f["plans"],lambda sha,size:f["bodies"][sha],f["language"])
        self.assertEqual(len(pairs),4)
        self.assertTrue(all(p["no_intermediate_owner_commits_asserted"] for p in pairs))
        self.assertEqual([p["constituent_only"] for p in pairs],[False,True,True,True])
        self.assertEqual(pairs[1]["after"],pairs[2]["before"])
        self.assertEqual(pairs[2]["after"],pairs[3]["before"])

    def test25_language_evidence_change_and_wrong_insertions_refuse(self):
        f=batch_fixture();unit=f["language"][1];selected=copy.deepcopy(unit["selection"])
        before=f["bodies"][selected["before"]["git_blob"]];after=f["bodies"][selected["after"]["git_blob"]]
        bad=I.parsed(after);bad["embedded_evidence"]["status"]="changed"
        modified=I.encoded(bad);selected["after"]=whole(modified);table=copy.deepcopy(unit["table"])
        table["whole_after"]=whole(modified);table["modified_files"][0]["after_identity"]=whole(modified)
        table["modified_files"][0]["after"].update(sha=whole(modified)["git_blob"],size=len(modified))
        with self.assertRaisesRegex(Exception,"ALL_OTHER_LANGUAGE_EVIDENCE_LITERAL"):
            B.language_inverse(A,I,E,L,C,table,before,modified,selected)
        selected=copy.deepcopy(unit["selection"]);selected["patch"]["offset"]+=1
        with self.assertRaisesRegex(Exception,"EXACT_ORIGINAL_INSERTION"):
            B.language_inverse(A,I,E,L,C,unit["table"],before,after,selected)

    def test26_language_owner_replacement_preserves_every_unrelated_row_and_field(self):
        f=batch_fixture();unit=f["language"][0];selected=unit["selection"]
        newer,stage,account,pair,owner=B.modify_language(A,I,E,L,C,Path("."),f["raw"],f["baseline"],
            f["trees"]["a"*40],f["trees"]["b"*40],unit["table"],
            (f["bodies"][selected["before"]["git_blob"]],f["bodies"][selected["after"]["git_blob"]]),
            selected,f["owner"])
        doc=I.parsed(newer)
        for key in ("moves","edits",B.PRESERVED,B.OLD_METADATA_KEY,"other_evidence"):
            self.assertEqual(doc[key],f["document"][key])
        self.assertEqual(L.restore_edits(newer,stage["forward"]),f["raw"])
        self.assertEqual(len(account["owner_rows"]),1)
        self.assertEqual(owner["current_subject"],selected["after"])

    def test27_extra_physical_change_or_wrong_mode_refuses(self):
        f=batch_fixture();unit=f["language"][0]
        for mutation in ("extra","mode"):
            target=copy.deepcopy(f["trees"]["b"*40])
            if mutation=="extra":target["research/canonical.txt"]["git_blob"]="0"*40
            else:target[B.LANGUAGE]["mode"]="100755"
            with self.assertRaises(Exception):
                C.exact_one_modified(A,I,f["trees"]["a"*40],target,unit["table"]["modified_files"][0])

    def test28_baseline_owner_fallback_is_not_authorized(self):
        f=batch_fixture();unit=f["language"][0];f["owner"]["owner_category"]="baseline"
        with self.assertRaisesRegex(Exception,"ONLY_ESTABLISHED_NEW_OWNER_CONTINUES"):
            B.modify_language(A,I,E,L,C,Path("."),f["raw"],f["baseline"],f["trees"]["a"*40],
                f["trees"]["b"*40],unit["table"],
                (f["bodies"][unit["selection"]["before"]["git_blob"]],f["bodies"][unit["selection"]["after"]["git_blob"]]),
                unit["selection"],f["owner"])

    def test29_complete_owned_M_A_M_batch_has_whole_inverse_and_no_registration(self):
        f=batch_fixture()
        with mock.patch.object(C,"compose_document",side_effect=AssertionError("old composer must not run")):
            result=compose_owned(f)
        final,stages,accounts,pairs,readings,owner,fit,key=result
        self.assertEqual([s["kind"] for s in stages],["M","A","M","provenance"])
        self.assertEqual(len(accounts),3);self.assertEqual(len(pairs),4)
        self.assertEqual([len(r) for r in readings],[1,14])
        self.assertTrue(B.staged_inverse(A,E,L,f["raw"],final,stages))
        self.assertFalse(owner["new_registration_performed"])
        self.assertEqual(len(I.parsed(final)["new_files"]),2)
        self.assertEqual(fit["actual_manifest_bytes"],len(final))
        self.assertIsNone(fit["actual_pack_bytes"])

    def test30_batch_wrong_stage_order_and_inverse_byte_corruption_refuse(self):
        f=batch_fixture();final,stages,*_=compose_owned(f)
        with self.assertRaisesRegex(Exception,"ORDERED_STAGE_BEFORE"):
            B.staged_inverse(A,E,L,f["raw"],final,list(reversed(stages)))
        bad=copy.deepcopy(stages);bad[0]["forward"][0]["old"]+="wrong"
        with self.assertRaises(Exception):B.staged_inverse(A,E,L,f["raw"],final,bad)

    def test31_normalized_and_full_omitted_alias_records_are_both_fully_checked(self):
        for normalized in (False,True):
            result=check_history(history_fixture(normalized))
            self.assertEqual(result["versions"],3);self.assertEqual(result["predecessors"],1)
            self.assertEqual(result["omitted_legacy_aliases"],1)
            self.assertFalse(result["legacy_alias_credit_added"])

    def test32_missing_predecessor_or_omitted_alias_record_refuses(self):
        f=list(history_fixture());f[1]["retained_predecessor_versions"]=[]
        with self.assertRaisesRegex(Exception,"COMPLETE_HISTORICAL_ROW_DOMAIN"):check_history(f)
        f=list(history_fixture());f[2]["omitted_runtime_aliases"]=[]
        with self.assertRaisesRegex(Exception,"COMPLETE_OMITTED_ALIAS_VERSION_DOMAIN"):check_history(f)

    def test33_historical_mode_size_or_whole_SHA_mismatch_refuses(self):
        for mutation in ("mode","size","bytes"):
            f=list(history_fixture());path="research/history/old"
            if mutation=="mode":f[4][path]["mode"]="100755"
            elif mutation=="size":f[4][path]["bytes"]+=1
            else:f[5][f[4][path]["git_blob"]]=b"altered owned old\n"
            with self.assertRaises(Exception):check_history(f)

    def test34_full_original_version_inverse_cannot_omit_or_replace_an_occurrence(self):
        for mutation in ("missing","occurrence","selector"):
            f=list(history_fixture())
            if mutation=="missing":f[2]["complete_original_version_inverse"].pop()
            elif mutation=="occurrence":f[2]["complete_original_version_inverse"][0]["occurrences"]=[]
            else:f[2]["complete_obligation_coverage"][0]["runtime_selectors"]=[]
            with self.assertRaises(Exception):check_history(f)

    def test35_missing_English_or_original_membership_refuses(self):
        f=batch_fixture();selected=f["plans"][0]
        before=copy.deepcopy(f["trees"]["a"*40]);after=f["trees"]["b"*40]
        del before[selected["companions"][0]["path"]]
        with self.assertRaisesRegex(Exception,"WHOLE_ORIGINAL_AND_ENGLISH_IN_BOTH_TREES"):
            B.companion_membership(A,selected,before,after,lambda sha,size:f["bodies"][sha])

    def test36_measured_manifest_limit_is_exact96_MiB_and_never_raised(self):
        raw=b"\0"*B.PUBLICATION_BLOB_CAP
        self.assertEqual(B.publication_fit(raw)["remaining_blob_bytes"],0)
        del raw
        with self.assertRaisesRegex(Exception,"FINAL_MANIFEST_MEASURED_96_MIB_LIMIT"):
            B.publication_fit(b"\0"*(B.PUBLICATION_BLOB_CAP+1))

    def test37_output_domain_and_total_file_count_are_bounded(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp);old=copy.deepcopy(B.STATE)
            try:
                B.STATE["outputs"]={}
                for name in sorted(B.OUTPUTS):B.emit(A,out,name,b"owned\n")
                with self.assertRaisesRegex(Exception,"FIXED_OUTPUT_COUNT_AND_BYTES"):
                    B.emit(A,out,"failure.json",b"owned failure\n")
                self.assertEqual({p.name for p in out.iterdir()},B.OUTPUTS)
            finally:B.STATE.clear();B.STATE.update(old)

    def test38_network_commands_are_refused_by_literal_reader_before_spawn(self):
        with mock.patch.object(R.subprocess,"run",side_effect=AssertionError("must not spawn")):
            with self.assertRaisesRegex(Exception,"READER_READ_ONLY_GIT_COMMAND"):
                R.git_read(Path("."),["fetch","origin"],128)

    def test39_exact_tree_commit_parent_is_required(self):
        raw=("tree "+"a"*40+"\nparent "+"b"*40+"\nauthor Owned <owned@example.invalid> 1 +0000\n"
             "committer Owned <owned@example.invalid> 1 +0000\n\nowned\n").encode()
        sha=hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        self.assertTrue(B.raw_commit(A,raw,{"commit":sha,"tree":"a"*40},["b"*40]))
        with self.assertRaisesRegex(Exception,"EXACT_SELECTED_TREE_AND_ORDERED_PARENTS"):
            B.raw_commit(A,raw,{"commit":sha,"tree":"a"*40},["c"*40])

    def test40_no_new_authority_native_credit_or_old_registration_entrypoint(self):
        source=A.read_file(HERE/"batch_ledger.py").decode()
        self.assertNotIn("C.compose_document(",source)
        self.assertNotIn("register_exact_metadata.register(",source)
        self.assertNotIn('["push"',source)
        self.assertNotIn('["fetch"',source)
        f=scope_fixture();f[3]["native_acceptance"]={"owned":"forbidden"}
        with self.assertRaisesRegex(Exception,"CURRENT1281_TYPED_ROOT_DATA"):check_scope(f)


    def test41_complete_owned_restoration_uses_literal_binary_Git_and_gzip_readers(self):
        f=scope_fixture();selection,selection_pin,binding,adoption=f
        cf=catalog_fixture();custody=adoption["append_input_custody"]["git_custody"]
        self.assertEqual(custody,cf[1])
        commit_raw=("tree "+custody["custody"]["tree"]+"\nparent "+custody["candidate"]["commit"]+
                    "\nauthor Owned <owned@example.invalid> 1 +0000\ncommitter Owned <owned@example.invalid> 1 +0000\n\nowned custody\n").encode()
        custody["custody"]["commit"]=hashlib.sha1(b"commit "+str(len(commit_raw)).encode()+b"\0"+commit_raw).hexdigest()
        adoption["actual_custody"]=copy.deepcopy(custody["custody"])
        adoption_raw=I.encoded(adoption);binding["Root_DATA_adoption"]=whole(adoption_raw)
        tree_raw=b"".join((r["mode"]+" blob "+r["git_blob"]+" "+str(r["bytes"])).encode()+b"\t"+path.encode()+b"\0"
                          for path,r in sorted(cf[7].items()))
        objects={**cf[8],custody["catalog"]["git_blob"]:cf[6]}
        calls=[]
        def read(repo,args,cap):
            calls.append(list(args))
            if args==["cat-file","commit",custody["custody"]["commit"]]:return commit_raw
            if args==["ls-tree","-r","-l","-z","--full-tree",custody["custody"]["tree"]]:return tree_raw
            self.assertEqual(args[:2],["cat-file","blob"])
            raw=objects[args[2]];self.assertLessEqual(len(raw),cap);return raw
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);repo=root/"repo";repo.mkdir();destination=root/"restored"
            with mock.patch.object(R,"git_read",side_effect=read):
                receipt=B.restore_input(A,I,M,R,repo,destination,selection,selection_pin,
                    I.encoded(binding),adoption_raw,whole(A.read_file(HERE/"batch_ledger.py")))
            self.assertEqual(receipt["status"],"RESTORED_EXACT_CURRENT1281_APPEND")
            self.assertEqual(set(receipt["selected_gzip_members"]),set(cf[4]))
            self.assertEqual(receipt["runtime_observation"]["source_case_count"],82)
            self.assertEqual(len(calls),3+len(cf[5]["files"]))
            self.assertEqual({p.name for p in (destination/"export").iterdir()},
                             A.APPEND_FILES|{"observations","transport.json","transport-catalog.json"})
            self.assertEqual(receipt["original_requests"],0)

    def test42_actual_typed_leaf_mismatch_refuses_before_any_gzip_read(self):
        cf=catalog_fixture()
        wrong=copy.deepcopy(cf[7]);first=next(p for p in wrong if p!="catalog.json")
        wrong[first]["mode"]="100755"
        raw=b"".join((r["mode"]+" blob "+r["git_blob"]+" "+str(r["bytes"])).encode()+b"\t"+path.encode()+b"\0"
                     for path,r in sorted(wrong.items()))
        with self.assertRaisesRegex(Exception,"TYPED_CUSTODY_LEAF"):
            R.typed_tree(M,I,raw,cf[1]["custody"]["tree"])

    def test43_actual_context_boundary_limits_final_manifest_provenance(self):
        fixed=len(B.encoded({"owned":""}))
        context={"owned":"x"*(B.PROVENANCE_CONTEXT_CAP-fixed)}
        self.assertEqual(len(B.encoded(context)),131072)
        self.assertIs(B.bounded_provenance_context(context),context)
        context["owned"]+="x"
        with self.assertRaisesRegex(Exception,"CURRENT_INPUT_PROVENANCE_BOUNDED_128_KIB"):
            B.bounded_provenance_context(context)
        f=batch_fixture()
        f["context"]=context
        with mock.patch.object(E,"parse_manifest",side_effect=AssertionError("no work before context bound")):
            with self.assertRaisesRegex(Exception,"CURRENT_INPUT_PROVENANCE_BOUNDED_128_KIB"):
                compose_owned(f)
        f=batch_fixture()
        self.assertEqual(B.INPUT_MANIFEST_BOUND,93941799)
        with mock.patch.object(B,"INPUT_MANIFEST_BOUND",len(f["raw"])-1):
            with mock.patch.object(E,"parse_manifest",side_effect=AssertionError("no work before input bound")):
                with self.assertRaisesRegex(Exception,"CURRENT1281_INPUT_WITHIN_DERIVED_BOUND"):
                    compose_owned(f)


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--result",required=True)
    args=parser.parse_args()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(BatchTests)
    if suite.countTestCases()!=43:raise RuntimeError("EXACT43_OWNED_BATCH_CASES")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":B.SCHEMA+".owned-fixtures","status":"PASS" if result.wasSuccessful() else "FAIL",
        "cases":43,"ran":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
        "skipped":len(result.skipped),"fixture_names":unittest.defaultTestLoader.getTestCaseNames(BatchTests),
        "synthetic_DATA_is_not_genuine_admission":True,"original_requests":0,"native_commands":0,
        "current_production_input_admitted":False}
    with Path(args.result).open("xb") as stream:stream.write(I.encoded(record))
    return 0 if result.wasSuccessful() and result.testsRun==43 and not result.skipped else 1

if __name__=="__main__":
    raise SystemExit(main())
