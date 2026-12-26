#!/usr/bin/env python3
"""Construct the isolated six-target full15 gate from exact frozen authorities."""
import argparse,ast,copy,hashlib,json,sys
from pathlib import Path
from retry_common import dump,entry,inverse_recipe,load_module,pin,require,shape,spans,tree

ROOT=Path(__file__).resolve().parent
BRANCH="research/serotine91-mirrored-boundary-six-verify-20261224"
DIRECTORY="research/checkpoints/serotine91-mirrored-boundary-six-verification-20261224"
WORKFLOW_PATH=".github/workflows/serotine91-mirrored-boundary-six.yml"
OLD_BRANCH="research/serotine91-mirrored-paired-terminal-r1-verify-20261224"
OLD_DIRECTORY="research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224"
PREFIX="r91-mirrored-boundary-six-"
OLD_PREFIX="r91-mirrored-paired-terminal-"
FIRST="P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit"
FOUNDATION="P196.Foundations.LychrelDigitSums"
E17="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming"
SCOPE={"new_module_count":6,"new_endpoint_count":15,"new_native_processes":18,
       "old_module_count":5,"old_native_processes":0,"project_import_closure_count":11}
COUNTS=[2,3,2,3,2,3]
PRIMARY="12f9b046bdc586af0f6b0376bbeae8983007a561"
BASELINE_CANDIDATE="799911bc97ea9d428eddb8b3d1d2a620ed9ce867"
checks=[]
def check(ok,name):
    require(ok,name);checks.append({"name":name,"passed":True})
def body(value):
    return value if isinstance(value,str) else value["content"]
def rewrite(text,old,new,expected=1):
    check(text.count(old)==expected,"Exact derivation occurrence: "+old[:80])
    return text.replace(old,new)
def global_value(text,name,value):
    node=next(n for n in ast.parse(text).body if isinstance(n,ast.Assign)
              and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
    lines=text.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno]=[name+" = "+repr(value)+"\n"]
    return "".join(lines)
def text_file(out,name,raw):
    p=out/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
def source_adapter(before):
    s=before.decode()
    for old,new in [
      ("three paired-terminal source packets and their independent full4 reviews","six boundary source packets and their independent full15 reviews"),
      ("current full4 expanded audit","current full15 expanded audit"),
      ("p196-r91-mirrored-paired-terminal-source-authorities-v1","p196-r91-mirrored-boundary-six-source-authorities-v1"),
      ('== 3\n            and [row["module"]','== 6\n            and [row["module"]'),
      ('spec["endpoint_counts"] == [2, 1, 1]','spec["endpoint_counts"] == [2, 3, 2, 3, 2, 3]'),
      ("Exact three/full4 source inventory required","Exact six/full15 source inventory required"),
      ('== 4 and len(distinct_reviews) == 4','== 15 and len(distinct_reviews) == 6'),
      ("Exact four distinct full endpoints and four review records required","Exact fifteen distinct endpoints and six independent review records required"),
      ("p196-r91-paired-first-exit-source-review-binding-v1","p196-r91-mirrored-boundary-six-source-review-binding-v1"),
      ("ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_4_REVIEWS_VALIDATED_NO_NATIVE","ALL_6_CURRENT_SOURCES_15_FULL_AUDITS_AND_6_REVIEWS_VALIDATED_NO_NATIVE"),
      ('"module_count": 3, "full_endpoint_count": 4','"module_count": 6, "full_endpoint_count": 15'),
      ('"independent_review_record_count": 4','"independent_review_record_count": 6')]:
        s=rewrite(s,old,new)
    old='''        for key in ("module", "imports", "endpoints", "audit_header", "type_examples", "audit_layout"):
            require(metadata[key] == row[key], name + ": complete metadata field differs: " + key)
        require(metadata["source"] == item["source"] and metadata["audit"] == item["audit"],
                name + ": metadata identities differ")
'''
    new='''        require(metadata["module"] == name, name + ": original metadata module differs")
        if item["metadata_style"] == "full_contract":
            for key in ("imports", "endpoints", "audit_header", "type_examples", "audit_layout"):
                require(metadata[key] == row[key], name + ": complete metadata field differs: " + key)
        else:
            require(item["metadata_style"] == "endpoint_records",
                    name + ": unrecognized original metadata format")
            require(metadata["full_endpoints"] == spec["endpoint_counts"][index]
                    and [record["name"] for record in metadata["endpoints"]] == row["endpoints"]
                    and [record["type_example"] for record in metadata["endpoints"]] == row["type_examples"]
                    and [record["argument_count"] for record in metadata["endpoints"]] == item["argument_counts"],
                    name + ": literal original endpoint records differ")
            require(audit.decode("utf-8").split("example\\\\n", 1)[0] == row["audit_header"]
                    and row["audit_layout"] == "batched",
                    name + ": original audit header/layout differs")
        require({key: metadata["source"][key] for key in ("bytes", "sha256", "git_blob")} == item["source"]
                and {key: metadata["audit"][key] for key in ("bytes", "sha256", "git_blob")} == item["audit"],
                name + ": original metadata source/audit identities differ")
        require(at(packet, item["metadata_packet_body_pointer"]).encode("utf-8") == metadata_raw,
                name + ": original metadata packet body differs")
'''
    return rewrite(s,old,new).encode()

def adapt_driver(before,modules,old_modules,authorities,binding_pins):
    s=before.decode()
    s=rewrite(s,"Verify only three generic paired/terminal targets","Verify only six generic boundary targets")
    for key,value in [
      ("MODULES",modules),("COUNTS",COUNTS),("AUDIT_QUERY_ORDERS",["examples_then_queries"]*6),
      ("BRANCH",BRANCH),("OLD_MODULES",old_modules),("SOURCE_AUTHORITIES",authorities),("BINDING_PINS",binding_pins),
      ("GROUPS",["mirrored_boundary_six_"+m.rsplit(".",1)[-1]+"_full"+str(n) for m,n in zip(modules,COUNTS)]),
      ("SCOPES",["One new independently reviewed "+m.rsplit(".",1)[-1]+" full"+str(n)+
        " target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages." for m,n in zip(modules,COUNTS)])]:
        s=global_value(s,key,value)
    for old,new in [
      ('["batched"] * 3','["batched"] * 6'),
      ("Exactly the three frozen paired/terminal modules required","Exactly the six frozen boundary modules required"),
      ("p196-r91-mirrored-paired-terminal-control-v1","p196-r91-mirrored-boundary-six-control-v1"),
      ("The exact three source authorities are required","The exact six source authorities are required"),
      ('packet / "accepted_generic_contexts.py"','packet / "accepted_six_contexts.py"'),
      ('original_context = old_adapter.validate_contexts(old_spec, old_evidence, h, base_adapter, e17_adapter)',
       'original_context = old_adapter.validate_contexts(old_spec, old_evidence, h, base_adapter, e17_adapter, prior_adapter, first_adapter)'),
      ('len(endpoints) == len(set(endpoints)) == 4','len(endpoints) == len(set(endpoints)) == 15'),
      ("Exactly four distinct full endpoints required","Exactly fifteen distinct full endpoints required"),
      ("and len(closure) == 8","and len(closure) == 11"),
      ("Exact three-new/five-old reachable closure differs","Exact six-new/five-old reachable closure differs"),
      ('h.NATIVE_PROCESSES == 9','h.NATIVE_PROCESSES == 18'),
      ("Exactly nine new native proof stages required","Exactly eighteen new native proof stages required"),
      ("THREE_MODULES_FOUR_ENDPOINTS_PASS","SIX_MODULES_FIFTEEN_ENDPOINTS_PASS"),
      ('"native_processes": 9','"native_processes": 18'),
      ("Three new generic paired/terminal modules, four complete endpoint audits and nine new stages. Exactly five Root-accepted imports are copied with zero old native. Original suffix3/full6/old4 and E17/full1/Foundation contexts remain explicit; QNine, MirroredNext and EightOne are validation-only.",
       "Six new generic boundary modules, fifteen complete endpoint audits and eighteen new stages. Exactly five Root-accepted imports are copied with zero old native. Original suffix3/full6/old4 and Generic3/full4/old5 contexts remain complete; QNine, MirroredNext, EightOne, E17 and the two other generic terminal targets are validation-only.")
    ]:
        s=rewrite(s,old,new,2 if old=="THREE_MODULES_FOUR_ENDPOINTS_PASS" else 1)
    anchor='    source_adapter = load("r91_paired_terminal_source_review_binding", packet / "source_authority_binding.py")\n'
    s=rewrite(s,anchor,anchor+
      '    prior_adapter = load("r91_six_prior_generic_contexts", packet / "accepted_generic_contexts.py")\n'+
      '    first_adapter = load("r91_six_first_exit_context", packet / "first_exit_context_binding.py")\n')
    return s.encode()

def adapt_preparer(before,modules,old_modules):
    s=before.decode()
    s=rewrite(s,"Prepare three generic paired/terminal targets","Prepare six generic boundary targets")
    for key,value in [("DIRECTORY",DIRECTORY),("BRANCH",BRANCH),("MODULES",modules),("COUNTS",COUNTS),("OLD_MODULES",old_modules)]:
        s=global_value(s,key,value)
    for old,new in [
      ("p196-mirrored-paired-terminal-payload-v1","p196-mirrored-boundary-six-payload-v1"),
      ("p196-r91-mirrored-paired-terminal-input-v1","p196-r91-mirrored-boundary-six-input-v1"),
      ("READY_WITH_3_REVIEWED_SOURCES_AND_5_EXACT_ACCEPTED_IMPORTS","READY_WITH_6_REVIEWED_SOURCES_AND_5_EXACT_ACCEPTED_IMPORTS"),
      ("Exact generic three-source scope differs","Exact generic six-source scope differs"),
      ("'new_module_count':3,'new_endpoint_count':4,'new_native_processes':9","'new_module_count':6,'new_endpoint_count':15,'new_native_processes':18"),
      ("'project_import_closure_count':8","'project_import_closure_count':11"),
      ("Exact three/full4/9/old5/closure8 scope required","Exact six/full15/18/old5/closure11 scope required"),
      ("directory/'accepted_generic_contexts.py'","directory/'accepted_six_contexts.py'"),
      ("context_receipt=old_adapter.validate_contexts(old_spec,evidence,engine,base_adapter,e17_adapter)",
       "context_receipt=old_adapter.validate_contexts(old_spec,evidence,engine,base_adapter,e17_adapter,prior_adapter,first_adapter)"),
      ("and len(closure)==8","and len(closure)==11"),
      ("Exact reachable three-new/five-old closure differs","Exact reachable six-new/five-old closure differs"),
      ("'accepted_generic_contexts.py','e17_context_binding.py'):",
       "'accepted_generic_contexts.py','e17_context_binding.py','accepted_six_contexts.py','first_exit_context_binding.py'):"),
      ("p196-r91-mirrored-paired-terminal-control-v1","p196-r91-mirrored-boundary-six-control-v1"),
      ("EXACT_THREE_TARGETS_FOUR_ENDPOINTS_PREPARED_NO_NATIVE","EXACT_SIX_TARGETS_FIFTEEN_ENDPOINTS_PREPARED_NO_NATIVE")
    ]:
        s=rewrite(s,old,new)
    anchor="        require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')\n"
    s=rewrite(s,anchor,
       "        prior_adapter=load('r91_six_prior_generic_contexts',directory/'accepted_generic_contexts.py')\n"+
       "        first_adapter=load('r91_six_first_exit_context',directory/'first_exit_context_binding.py')\n"+anchor)
    return s.encode()

def adapt_model(before):
    s=before.decode()
    s=rewrite(s,'"accepted_generic_contexts.py", "e17_context_binding.py")',
      '"accepted_generic_contexts.py", "e17_context_binding.py", "accepted_six_contexts.py", "first_exit_context_binding.py")')
    s=rewrite(s,'accepted = load_module("accepted_generic_contexts.py", files["accepted_generic_contexts.py"])',
      'accepted = load_module("accepted_six_contexts.py", files["accepted_six_contexts.py"])\n'+
      '    prior = load_module("accepted_generic_contexts.py", files["accepted_generic_contexts.py"])\n'+
      '    first = load_module("first_exit_context_binding.py", files["first_exit_context_binding.py"])')
    s=rewrite(s,'engine, base, e17)','engine, base, e17, prior, first)')
    s=rewrite(s,"and len(closure) == 8","and len(closure) == 11")
    s=rewrite(s,"Exact three-new/five-old literal import closure","Exact six-new/five-old literal import closure")
    s=rewrite(s,"p196-r91-mirrored-paired-terminal-control-v1","p196-r91-mirrored-boundary-six-control-v1")
    s=rewrite(s,"p196-generic3-r1-actual-python-preparation-model-v1","p196-boundary-six-actual-python-preparation-model-v1")
    return s.encode()

