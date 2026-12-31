#!/usr/bin/env python3
"""22 literal legacy methods plus30 owned current95 metadata/transport cases.
Synthetic DATA records exist only inside fixtures; none is operative Root authority.
No current producer or mathematical result is manufactured by these cases.
"""
import base64
import copy
import gzip
import importlib.util
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile
import types
import unittest
import zlib
from unittest import mock

HERE=Path(__file__).resolve().parent
def load(name):
    spec=importlib.util.spec_from_file_location("_owned_metadata_input_"+name,HERE/(name+".py"))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value

A=load("append_metadata_input")
G=load("restore_metadata_custody")
I,E,L=A.load_libraries(HERE)
T=load("test_append_accepted_ledger")
T.M=A
LegacyAppendTests=T.AppendTests
F=load("test_compose_metadata_owners")
C,R,P=F.M,F.R,F.Q
FIX=I.parsed(A.read_file(HERE/"metadata-current95-fixtures.json",4194304))
PROFILE_RAW=A.read_file(HERE/"profiles"/"metadata-input-1281.json",1048576)
PROFILE=I.parsed(PROFILE_RAW)

def source_chain():
    component=I.parsed(A.read_file(HERE/A.METADATA_COMPONENT["adoption_file"]))
    source=A.read_file(HERE/A.METADATA_PRODUCER["source_file"])
    adoption=A.read_file(HERE/A.METADATA_PRODUCER["adoption_file"])
    return A.metadata_current_source(I,component,source,adoption)

def scope_fixture():
    data=I.parsed(A.read_file(HERE/A.METADATA_PRODUCER["current_DATA_file"],1048576))
    bridge=data["metadata_composition"]
    files=data["source_input_files"]
    binding={"schema":"p196.ledger-append.input-binding.v1",
             "status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT","profile":A.identity(PROFILE_RAW),
             "input_kind":"metadata-owner-composition","source_base":PROFILE["source_base"],
             "source_target":PROFILE["source_target"],"execution_authority":None,
             "Root_DATA_adoption":A.METADATA_PRODUCER["current_DATA"],"source_input_files":files,
             "metadata_receipts":bridge["source_receipts"],"current_successful_input":files["composed.manifest.json"]}
    return bridge,data,binding

def joined_scope(data,binding):
    actual=A.read_file(HERE/A.METADATA_PRODUCER["current_DATA_file"],1048576)
    raw=actual if data==I.parsed(actual) else I.encoded(data)
    binding=copy.deepcopy(binding);binding["Root_DATA_adoption"]=A.identity(raw)
    return A.metadata_data_scope(I,PROFILE,A.identity(PROFILE_RAW),I.encoded(binding),raw,source_chain())

def actual_catalog():
    bridge,_,_=scope_fixture()
    custody=bridge["git_custody"]
    result=A.metadata_catalog(I,FIX["catalog"].encode("utf-8"),custody,bridge)
    return bridge,custody,result

def catalog_mutation(mutator):
    bridge,custody,_=actual_catalog()
    value=I.parsed(FIX["catalog"].encode("utf-8"));mutator(value)
    raw=I.encoded(value);custody=copy.deepcopy(custody);custody["catalog"]=A.identity(raw)
    return A.metadata_catalog(I,raw,custody,bridge)

def tree_raw(entries):
    return b"".join((r["mode"]+" blob "+r["git_blob"]+" "+str(r["bytes"])+"\t"+path).encode("utf-8")+b"\0"
                    for path,r in sorted(entries.items()))

def gzip_row(clear,wire=None):
    wire=gzip.compress(clear,mtime=0) if wire is None else wire
    parts=[];objects={}
    for start in range(0,len(wire),8388608):
        block=wire[start:start+8388608];value=A.identity(block);objects[value["git_blob"]]=block
        parts.append({"path":"files/0000/%04d.gzpart"%len(parts),"offset":start,"identity":value})
    return {"path":"owned/current.txt","identity":A.identity(clear),"compression":"gzip",
            "compressed_identity":A.identity(wire),"parts":parts,"whole_inverse_verified":True},objects

def inflate_owned(row,objects,dest):
    calls=[]
    def read(repo,args,cap):
        if len(args)!=3 or args[:2]!=["cat-file","blob"] or args[2] not in objects:
            raise AssertionError("Owned object request outside fixed domain")
        result=objects[args[2]]
        if len(result)>cap:raise AssertionError("Owned wire cap")
        calls.append(args[2]);return result
    proof=G.inflate_member(A,HERE,row,dest,read)
    return proof,calls

def owned_metadata():
    before,tables,bodies,trees=F.registration_fixture()
    selection=copy.deepcopy(F.SELECTION);selection["derived_files"]=2
    doc=I.parsed(before)
    old_key="accepted_intake_append_"+selection["append_table"]["git_blob"]
    doc[old_key]={"table":selection["append_table"],"source_target":selection["append_source_target"],
                  "owned_fixture_only":True}
    before=I.encoded(doc)
    registered,registration,account,owner=R.insert_row(A,I,E,L,P,HERE,before,{},trees[0],bodies[0][0],R.ROW)
    account.update(original_input_ledger=selection["current_successful_input"],
                   original_owner_report=R.CONTRACT["owner_report"],
                   Root_registration_admission=selection["selected_registration_admission"]["identity"],
                   query_receipt=R.CONTRACT["query_receipt"],query_terminal=R.TERMINAL_PIN,
                   path_membership_packet=R.CONTRACT["path_membership_packet"])
    context={"registration_accounting":account,"owned_fixture_only":True}
    after,patches,accounts,pairs=C.compose_document(A,I,E,L,HERE,registered,{},trees,tables,bodies,owner,context)
    header={"schema":"p196.exact-metadata-owner.whole-correspondence.v1",
        "before":A.identity(before),"after":A.identity(after),"coordinate_unit":"original UTF-8 bytes",
        "whole_inverse":True,"selected_owner_rows_only":True,"stages":[registration]+patches}
    report={"selection":A.METADATA_PRODUCER["selection"],"registration_derived_input":A.identity(registered),
            "context":context}
    accounting={"schema":"p196.exact-metadata-owner.row-accounting.v1","selection":report["selection"],
                "registration":account,"stages":accounts,"preserved_approval_records":227,
                "original_A_rows_other_than_README_literal":True}
    return {"before":before,"after":after,"selection":selection,"tables":tables,"bodies":bodies,
            "trees":trees,"patches":header,"report":report,"accounting":accounting,"pairs":pairs}

def check_owned(f):
    return A.metadata_owner_stages(I,E,L,C,R,f["selection"],f["tables"],f["before"],f["after"],
                                   f["patches"],f["accounting"],f["pairs"],f["report"])

def restore_with_owned_tree(entries, temp):
    """Exercise the actual restore entry point before any selected gzip body is read."""
    bridge,data,binding=scope_fixture()
    custody=bridge["git_custody"]
    root=custody["custody"]["tree"];parent=custody["candidate"]["commit"]
    commit=("tree "+root+"\nparent "+parent+"\nauthor Owned Fixture <owned@example.invalid> 0 +0000\n"
            "committer Owned Fixture <owned@example.invalid> 0 +0000\n\nOwned finite custody fixture\n").encode("ascii")
    sha=G.hashlib.sha1(b"commit "+str(len(commit)).encode("ascii")+b"\0"+commit).hexdigest()
    custody["custody"]["commit"]=sha
    tree=tree_raw(entries);catalog=FIX["catalog"].encode("utf-8")
    calls=[]
    def read(repo,args,cap):
        expected=[["cat-file","commit",sha],
                  ["ls-tree","-r","-l","-z","--full-tree",root],
                  ["cat-file","blob",custody["catalog"]["git_blob"]]]
        if len(calls)>=3 or args!=expected[len(calls)]:
            raise AssertionError("No gzip body may be read after a typed-domain mismatch")
        calls.append(args);result=(commit,tree,catalog)[len(calls)-1]
        if len(result)>cap:raise AssertionError("Owned provider bound")
        return result
    data["metadata_composition"]=bridge;data_raw=I.encoded(data)
    binding["Root_DATA_adoption"]=A.identity(data_raw)
    repo=Path(temp)/"owned-repo";repo.mkdir()
    return G.restore(A,I,repo,Path(temp)/"owned-restoration",PROFILE,A.identity(PROFILE_RAW),
        I.encoded(binding),data_raw,source_chain(),data["source_input_files"],bridge["source_receipts"],
        bridge,read_git=read,self_pin=PROFILE["metadata_transport"]["reader"])

class MetadataInputCases(unittest.TestCase):
    def test01_exact_current95_source_is_distinct_from_old88(self):
        chain=source_chain()
        self.assertEqual(chain["current"]["required_cases"],{"append":22,"wrapper":30,"metadata":31,"guard":12,"total":95})
        self.assertEqual(chain["component"]["required_owned_cases"]["total"],88)
        selection,again=A.metadata_source(I,HERE,PROFILE,{"bytes":0,"files":0})
        self.assertEqual(again,chain)
        self.assertEqual(selection["final_physical_target"],PROFILE["source_base"])

    def test02_old88_grant_cannot_be_selected_as_current95(self):
        chain=source_chain()
        old=A.read_file(HERE/A.METADATA_COMPONENT["adoption_file"])
        source=A.read_file(HERE/A.METADATA_PRODUCER["source_file"])
        with self.assertRaisesRegex(A.Refusal,"IDENTITY:genuine current95 Root SOURCE"):
            A.metadata_current_source(I,chain["component"],source,old)

    def test03_complete_source_and_grant_bytes_are_mandatory(self):
        chain=source_chain()
        source=A.read_file(HERE/A.METADATA_PRODUCER["source_file"])
        grant=A.read_file(HERE/A.METADATA_PRODUCER["adoption_file"])
        for left,right in ((source+b" ",grant),(source,grant+b" ")):
            with self.assertRaisesRegex(A.Refusal,"IDENTITY:"):
                A.metadata_current_source(I,chain["component"],left,right)

    def test04_owned_typed_DATA_requires_current95_and_all_eight(self):
        bridge,data,binding=scope_fixture()
        files,receipts,adoption,result=joined_scope(data,binding)
        self.assertEqual(set(files),A.METADATA_FILES)
        self.assertEqual(set(receipts),A.METADATA_RECEIPTS)
        self.assertEqual(result["owned_cases"]["total"],95)
        self.assertEqual(adoption["producer_SOURCE"],A.METADATA_PRODUCER["source"])
        self.assertFalse(adoption["preservation"]["registration_rerun_authorized"])

    def test05_old_counts_old_grant_wrong_kind_and_missing_DATA_refuse(self):
        bridge,data,binding=scope_fixture()
        for label,change in (
            ("old88",lambda d:d["metadata_composition"].update(owned_cases={"append":22,"wrapper":23,"metadata":31,"guard":12,"total":88})),
            ("oldgrant",lambda d:d["metadata_composition"].update(producer_source_adoption=A.METADATA_COMPONENT["Root_source_adoption"])),
            ("wrongkind",lambda d:d.update(input_kind="ledger-append")),
            ("incomplete",lambda d:d["metadata_composition"].update(owned_cases_complete=False))):
            with self.subTest(label=label):
                wrong=copy.deepcopy(data);change(wrong)
                with self.assertRaises(A.Refusal):joined_scope(wrong,binding)
        missing=copy.deepcopy(binding);missing["Root_DATA_adoption"]["git_blob"]="0"*40
        with self.assertRaises(A.Refusal):
            A.metadata_data_scope(I,PROFILE,A.identity(PROFILE_RAW),I.encoded(missing),I.encoded(data),source_chain())

    def test06_complete_actual_catalog_rehashes_every_typed_leaf(self):
        bridge,custody,(catalog,entries,selected)=actual_catalog()
        self.assertEqual(len(catalog["files"]),651)
        self.assertEqual(len(entries),658)
        self.assertEqual(len(selected),34)
        self.assertEqual(I.hierarchy_hash(entries),custody["custody"]["tree"])
        self.assertEqual(selected["composed.manifest.json"]["identity"]["bytes"],91517753)

    def test07_duplicate_omitted_or_extra_catalog_rows_refuse(self):
        changes=[
            lambda c:c["files"].append(copy.deepcopy(c["files"][0])),
            lambda c:c["files"].pop(),
            lambda c:c["files"].__setitem__(1,copy.deepcopy(c["files"][0]))]
        for change in changes:
            with self.assertRaises(A.Refusal):catalog_mutation(change)

    def test08_catalog_foreign_source_DATA_or_candidate_refuses(self):
        for field in ("source","Root_DATA"):
            def change(c,field=field):c[field]=dict(c[field],git_blob="0"*40)
            with self.assertRaisesRegex(A.Refusal,"EXACT_CURRENT95_GZIP_CATALOG"):
                catalog_mutation(change)
        with self.assertRaisesRegex(A.Refusal,"EXACT_CURRENT95_GZIP_CATALOG"):
            catalog_mutation(lambda c:c.update(candidate=None))

    def test09_catalog_exact_offsets_paths_and_inverse_flags(self):
        changes=[
            lambda c:c["files"][0]["parts"][0].update(offset=1),
            lambda c:c["files"][0]["parts"][0].update(path="../owned"),
            lambda c:c["files"][0].update(whole_inverse_verified=False),
            lambda c:c["files"][0]["parts"][0]["identity"].update(bytes=8388609)]
        for change in changes:
            with self.assertRaises(A.Refusal):catalog_mutation(change)

    def test10_actual_typed_tree_model_matches_catalog_root(self):
        bridge,custody,(_,entries,_)=actual_catalog()
        self.assertEqual(G.typed_tree(A,I,tree_raw(entries),custody["custody"]["tree"]),entries)

    def test11_wrong_mode_size_missing_or_extra_typed_leaf_refuses(self):
        bridge,custody,(_,entries,_)=actual_catalog()
        for change in (
            lambda v:v["catalog.json"].update(mode="100755"),
            lambda v:v[next(k for k in sorted(v) if k!="catalog.json")].update(bytes=1),
            lambda v:v.pop("catalog.json"),
            lambda v:v.update({"unexpected.json":dict(v["catalog.json"])})):
            altered=copy.deepcopy(entries);change(altered)
            if set(altered)==set(entries) and all(altered[k]["mode"]==entries[k]["mode"] for k in entries)\
                    and any(altered[k]["bytes"]!=entries[k]["bytes"] for k in entries):
                with tempfile.TemporaryDirectory() as temp:
                    with self.assertRaisesRegex(ValueError,"COMPLETE_CATALOG_ACTUAL_TYPED_LEAF_DOMAIN"):
                        restore_with_owned_tree(altered,temp)
            else:
                with self.assertRaises((ValueError,A.Refusal)):
                    G.typed_tree(A,I,tree_raw(altered),custody["custody"]["tree"])

    def test12_actual_small_gzip_complete_CRC_and_original_hash(self):
        item=FIX["small_gzip"];wire=base64.b64decode(item["base64"],validate=False)
        row=item["row"];objects={row["parts"][0]["identity"]["git_blob"]:wire}
        with tempfile.TemporaryDirectory() as temp:
            dest=Path(temp)/"report.json"
            proof,calls=inflate_owned(row,objects,dest)
            self.assertTrue(proof["whole_gzip_inverse"])
            self.assertEqual(A.identity(dest.read_bytes()),row["identity"])
            self.assertEqual(len(calls),1)

    def test13_actual_eight_MiB_part_boundary_owned_gzip(self):
        clear=random.Random(196).randbytes(8388608+65536)
        row,objects=gzip_row(clear)
        self.assertEqual(len(row["parts"]),2)
        self.assertEqual(row["parts"][0]["identity"]["bytes"],8388608)
        with tempfile.TemporaryDirectory() as temp:
            dest=Path(temp)/"owned.bin"
            proof,calls=inflate_owned(row,objects,dest)
            self.assertEqual(dest.read_bytes(),clear)
            self.assertEqual(len(calls),2)

    def test14_matching_part_hash_does_not_bypass_gzip_CRC(self):
        clear=b"owned CRC evidence\n";wire=bytearray(gzip.compress(clear,mtime=0));wire[-8]^=1
        row,objects=gzip_row(clear,bytes(wire))
        with tempfile.TemporaryDirectory() as temp:
            with self.assertRaises(zlib.error):
                inflate_owned(row,objects,Path(temp)/"crc.txt")

    def test15_truncated_gzip_never_gets_complete_credit(self):
        clear=b"owned truncated gzip\n";row,objects=gzip_row(clear,gzip.compress(clear,mtime=0)[:-4])
        with tempfile.TemporaryDirectory() as temp:
            with self.assertRaisesRegex(ValueError,"GZIP_COMPLETE_SINGLE_MEMBER_AND_CRC"):
                inflate_owned(row,objects,Path(temp)/"truncated.txt")

    def test16_second_member_or_trailing_bytes_refuse(self):
        clear=b"owned first\n"
        for tail in (b"trailing",gzip.compress(b"owned second\n",mtime=0)):
            row,objects=gzip_row(clear,gzip.compress(clear,mtime=0)+tail)
            with tempfile.TemporaryDirectory() as temp:
                with self.assertRaisesRegex(ValueError,"GZIP_TRAILING_OR_SECOND_MEMBER"):
                    inflate_owned(row,objects,Path(temp)/"extra.txt")

    def test17_uncompressed_overflow_refuses_during_streaming(self):
        row,objects=gzip_row(b"owned overflow\n")
        row["identity"]["bytes"]=1
        with tempfile.TemporaryDirectory() as temp:
            with self.assertRaisesRegex(ValueError,"GZIP_INFLATED_BOUND"):
                inflate_owned(row,objects,Path(temp)/"overflow.txt")

    def test18_whole_compressed_hash_and_existing_destination_refuse(self):
        row,objects=gzip_row(b"owned compressed digest\n")
        row["compressed_identity"]["sha256"]="0"*64
        with tempfile.TemporaryDirectory() as temp:
            dest=Path(temp)/"digest.txt"
            with self.assertRaisesRegex(ValueError,"WHOLE_COMPRESSED_GZIP_IDENTITY"):
                inflate_owned(row,objects,dest)
            with self.assertRaisesRegex(ValueError,"GZIP_FRESH_DESTINATION"):
                inflate_owned(row,objects,dest)

    def test19_reader_refuses_fetch_and_disables_lazy_network(self):
        with self.assertRaisesRegex(ValueError,"READER_READ_ONLY_GIT_COMMAND"):
            G.git_read(HERE,["fetch","origin","main"],128)
        result=types.SimpleNamespace(returncode=0,stdout=b"owned",stderr=b"")
        with mock.patch.dict(os.environ,{"GIT_CONFIG_COUNT":"7"}),mock.patch.object(
                G.subprocess,"run",return_value=result) as command:
            self.assertEqual(G.git_read(HERE,["cat-file","blob","a"*40],5),b"owned")
            argv=command.call_args.args[0];kwargs=command.call_args.kwargs
            self.assertIn("protocol.allow=never",argv)
            self.assertEqual(kwargs["env"]["GIT_NO_LAZY_FETCH"],"1")
            self.assertNotIn("GIT_CONFIG_COUNT",kwargs["env"])
            self.assertEqual(kwargs["timeout"],45)
            self.assertFalse(kwargs["check"])

    def test20_owned_native_Git_reads_binary_and_refuses_missing_blob(self):
        with tempfile.TemporaryDirectory() as temp:
            repo=Path(temp)/"owned.git"
            subprocess.run(["git","init","--bare",str(repo)],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            payload=b"owned binary \x00\xff\x80\n"
            result=subprocess.run(["git","-C",str(repo),"hash-object","-w","--stdin"],input=payload,
                                  check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            sha=result.stdout.strip().decode("ascii")
            self.assertEqual(G.git_read(repo,["cat-file","blob",sha],len(payload)),payload)
            with self.assertRaisesRegex(ValueError,"READER_MISSING_OR_FAILED_GIT_OBJECT"):
                G.git_read(repo,["cat-file","blob","0"*40],32)

    def test21_complete_actual_current95_observations_join(self):
        bridge,_,_=scope_fixture()
        observations={name:FIX["records"]["observations/"+name] for name in A.METADATA_OBSERVATIONS}
        result=A.metadata_runtime_observations(I,source_chain(),bridge,bridge["git_custody"],observations)
        self.assertEqual(result["source_case_count"],83)
        self.assertEqual(result["postpublication_guard_cases"],12)
        self.assertFalse(result["native_acceptance_transferred"])
        self.assertEqual(result["canonical_gates"]["physical-migration"]["status"],"PASS")

    def test22_case_count_or_wrong_current_source_cannot_pass(self):
        for name,field,value in (("wrapper-cases.json","count",23),("metadata-cases.json","successful",False),
                                 ("Root-controls.json","controller_source",A.METADATA_COMPONENT["source"])):
            bridge,_,_=scope_fixture()
            records=copy.deepcopy({n:FIX["records"]["observations/"+n] for n in A.METADATA_OBSERVATIONS})
            altered=I.parsed(records[name]["complete_utf8"].encode("utf-8"));altered[field]=value
            body=I.encoded(altered);records[name]={"identity":A.identity(body),"complete_utf8":body.decode("utf-8")}
            bridge["source_observations"][name]=A.identity(body)
            if name=="Root-controls.json":
                ex=I.parsed(records["execution.json"]["complete_utf8"].encode("utf-8"))
                ex["controls"]=A.identity(body);exraw=I.encoded(ex)
                records["execution.json"]={"identity":A.identity(exraw),"complete_utf8":exraw.decode("utf-8")}
                bridge["source_observations"]["execution.json"]=A.identity(exraw)
            with self.assertRaises(A.Refusal):
                A.metadata_runtime_observations(I,source_chain(),bridge,bridge["git_custody"],records)

    def test23_same_job_phase_stream_and_candidate_joins_refuse_changes(self):
        bridge,_,_=scope_fixture()
        records=copy.deepcopy({n:FIX["records"]["observations/"+n] for n in A.METADATA_OBSERVATIONS})
        name="wrapper-stderr.txt";body=records[name]["complete_utf8"].encode("utf-8")+b"owned corruption\n"
        records[name]={"identity":A.identity(body),"complete_utf8":body.decode("utf-8")}
        bridge["source_observations"][name]=A.identity(body)
        with self.assertRaisesRegex(A.Refusal,"IDENTITY:actual complete"):
            A.metadata_runtime_observations(I,source_chain(),bridge,bridge["git_custody"],records)
        bridge,_,_=scope_fixture();bridge["same_job"]["run_id"]+=1
        original={n:FIX["records"]["observations/"+n] for n in A.METADATA_OBSERVATIONS}
        with self.assertRaisesRegex(A.Refusal,"EXACT_CURRENT95_PREPUBLICATION_EXECUTION"):
            A.metadata_runtime_observations(I,source_chain(),bridge,bridge["git_custody"],original)

    def test24_complete_six_owner_stages_replay_exact_whole_inverse(self):
        value=owned_metadata();result=check_owned(value)
        self.assertTrue(result["whole_six_stage_inverse"])
        self.assertFalse(result["original_owner_established"])
        inverse=value["after"]
        for stage in reversed(value["patches"]["stages"]):
            inverse=L.restore_edits(inverse,stage["forward"])
        self.assertEqual(inverse,value["before"])
        self.assertEqual(result["whole_body_pairs"],4)

    def test25_missing_or_reordered_metadata_stages_refuse(self):
        for change in (lambda v:v["patches"]["stages"].pop(),
                       lambda v:v["patches"]["stages"].reverse()):
            value=owned_metadata();change(value)
            with self.assertRaisesRegex(A.Refusal,"METADATA_SIX_ORDERED_INVERSES"):
                check_owned(value)

    def test26_unrecorded_owner_change_cannot_hide_in_inverse(self):
        value=owned_metadata()
        value["patches"]["stages"][1]["forward"][0]["new"]+=" "
        with self.assertRaisesRegex(A.Refusal,"METADATA_ONLY_RECORDED_OWNER_BYTE_SPANS"):
            check_owned(value)

    def test27_established_owners_continue_without_registration(self):
        value=owned_metadata();check_owned(value)
        with mock.patch.object(R,"insert_row",side_effect=AssertionError("No repeated registration")):
            result=A.metadata_established_owners(I,E,L,C,R,value["after"],value["accounting"],value["selection"])
        self.assertFalse(result["new_registration_performed"])
        self.assertFalse(result["original_owner_established"])
        self.assertEqual(set(result["owners"]),{R.SUBJECT,C.README})
        self.assertTrue(all(r["owner_established"] for r in result["owners"].values()))
        self.assertEqual(result["owners"][R.SUBJECT]["row"]["blob"],
                         A.identity(value["bodies"][-1][1])["git_blob"])

    def test28_duplicate_or_stale_established_owner_refuses(self):
        value=owned_metadata();doc=I.parsed(value["after"])
        doc["new_files"].append(copy.deepcopy(next(r for r in doc["new_files"] if r["path"]==R.SUBJECT)))
        with self.assertRaises(ValueError):
            A.metadata_established_owners(I,E,L,C,R,I.encoded(doc),value["accounting"],value["selection"])
        changed=copy.deepcopy(value["accounting"])
        changed["stages"][-1]["owner_rows"][0]["after"]["blob"]="0"*40
        with self.assertRaisesRegex(A.Refusal,"ESTABLISHED_OWNER_EXACT_AFTERIMAGE"):
            A.metadata_established_owners(I,E,L,C,R,value["after"],changed,value["selection"])

    def test29_next_A_append_preserves_the_established_owners_and_old_bytes(self):
        value=owned_metadata();check_owned(value)
        before=value["after"];doc=I.parsed(before)
        original_owners=copy.deepcopy(doc["new_files"])
        base=copy.deepcopy(value["trees"][-1])
        p=A.identity(before);base[A.MANIFEST]={"mode":"100644","git_blob":p["git_blob"],"bytes":p["bytes"]}
        body=b"owned new subject result\n";pin=A.identity(body);path="research/owned-next-result.txt"
        row={"path":path,"blob":pin["git_blob"],"mode":"100644","bytes":pin["bytes"],"sha256":pin["sha256"],
             "reason":"Owned following A-only stage","post09c8_stage":"owned-next"}
        target=dict(base,**{path:{"mode":"100644","git_blob":pin["git_blob"],"bytes":pin["bytes"]}})
        table={"new_files":[row],"stages":[{"name":"owned-next","added":1}],
               "counts":{"added":1,"modified":0,"deleted":0,"base_files":len(base),"target_files":len(target)}}
        table_pin=A.identity(I.encoded(table));key="accepted_intake_append_"+table_pin["git_blob"]
        profile={"continuation_key":key,"table":table_pin,"source_contract":A.identity(b"owned contract"),
                 "source_base":{"commit":"a"*40,"tree":I.hierarchy_hash(base)},
                 "source_target":{"commit":"b"*40,"tree":I.hierarchy_hash(target)}}
        context={"established_owner_continuation":A.metadata_established_owners(
            I,E,L,C,R,before,value["accounting"],value["selection"]),"owned_fixture_only":True}
        after,patches,account=A.append_document(I,E,L,HERE,before,{},base,target,profile,table,context,[])
        self.assertEqual(L.restore_edits(after,patches),before)
        self.assertEqual(I.parsed(after)["new_files"],original_owners+[row])
        self.assertEqual(len(patches),2)
        self.assertTrue(all(p["old"]=="" for p in patches))
        self.assertFalse(context["established_owner_continuation"]["new_registration_performed"])

    def test30_selected_next_table_is_A_only_and_filesystem_refusals_remain(self):
        table=A.selected_table(I,PROFILE,A.read_file(HERE/"tables"/"metadata-input-1281.json",8388608))
        self.assertEqual(table["counts"]["added"],1281)
        self.assertEqual(table["counts"]["modified"],0)
        self.assertEqual(table["ref_updates"],[])
        def selected_owned(value):
            raw=I.encoded(value)
            profile=copy.deepcopy(PROFILE)
            profile["table"]=A.identity(raw)
            profile["continuation_key"]="accepted_intake_append_"+profile["table"]["git_blob"]
            return A.selected_table(I,profile,raw)
        self.assertEqual(selected_owned(copy.deepcopy(table))["ref_updates"],[])
        absent=copy.deepcopy(table);del absent["ref_updates"]
        self.assertNotIn("ref_updates",selected_owned(absent))
        for updates in ([{"ref":"refs/heads/main","new_sha":"0"*40}], [None], False, 0, None, {}, ""):
            bad=copy.deepcopy(table);bad["ref_updates"]=updates
            with self.assertRaisesRegex(A.Refusal,"INERT_REF_UPDATES_ONLY"):
                selected_owned(bad)
        unknown=copy.deepcopy(table);unknown["unknown_array"]=[]
        with self.assertRaisesRegex(A.Refusal,"UNRECOGNIZED_TABLE_ARRAY"):
            selected_owned(unknown)
        self.assertEqual(len(A.physical_adoptions(I,HERE,PROFILE)),1)
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);body=root/"body";body.write_bytes(b"owned")
            alias=root/"alias";alias.symlink_to(body)
            with self.assertRaisesRegex(ValueError,"READER_SYMLINK_INPUT"):
                G.read_regular(alias,5)
            with self.assertRaisesRegex(A.Refusal,"SYMLINK_INPUT"):
                A.read_file(alias,5)

if __name__=="__main__":
    unittest.main(verbosity=2)
