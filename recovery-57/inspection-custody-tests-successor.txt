#!/usr/bin/env python3
"""Twenty local, real-ZIP and literal-parser custody cases; no original endpoint or native execution."""
from pathlib import Path
import base64,copy,hashlib,importlib.util,io,json,os,stat,sys,unittest,warnings,zipfile
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("format_archive_owned",HERE/"archive_inspection.py")
A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
CFG=A.M.strict((HERE/"configuration.json").read_bytes())

def enc(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")

def zipped(rows,compression=zipfile.ZIP_STORED):
    out=io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(out,"w",compression=compression) as z:
            for name,body in rows:z.writestr(name,body)
    return out.getvalue()

def zip_fixture():
    cfg=copy.deepcopy(CFG)
    cfg["report_members"]={"receipt":{"path":"receipt.json","identity":A.pin(b"{}\n")}}
    cfg["supporting_members"]={}
    cfg["pair_payload"]["part_count"]=1
    cfg["limits"].update({"regular_files":2,"expanded_bytes":1024,"selected_bytes":1024,
                          "member_bytes":512,"max_members":32,"max_member_depth":16,"member_path_bytes":1024})
    name=cfg["pair_payload"]["part_directory"]+"/0000.bin"
    return cfg,[("receipt.json",b"{}\n"),(name,b"\xff\x00\x80part")]

def metadata_fixture():
    s=CFG["original"]
    run={"id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"event":"push",
         "head_branch":CFG["branch"].removeprefix("refs/heads/"),"name":s["workflow"],"path":s["workflow_path"],
         "status":"completed","conclusion":"success","repository":{"id":CFG["repository_id"],"full_name":CFG["repository"]}}
    job={"id":s["job"],"run_id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"name":s["job_name"],
         "status":"completed","conclusion":"success"}
    artifact={"id":s["artifact"],"name":s["name"],"expired":False,"size_in_bytes":s["bytes"],"digest":"sha256:"+s["sha256"],
              "workflow_run":{"id":s["run"],"head_sha":s["head"],"repository_id":CFG["repository_id"],
                              "head_repository_id":CFG["repository_id"]}}
    return run,job,artifact

def parts_fixture():
    body=enc({"payload":"\u96ea\u6d41","nested":[1,2,3],"quotation":"a\\\"b"})
    cfg=copy.deepcopy(CFG);size=5;parts=[];selected={}
    for n,start in enumerate(range(0,len(body),size)):
        block=body[start:start+size];name="row-format-selected-pairs.json.parts/%04d.bin"%n
        parts.append({"file":name,"offset":start,"identity":A.pin(block),"mode":"100644"})
        selected["proposal/"+name]=block
    cfg["pair_payload"].update({"whole":A.pin(body),"part_count":len(parts),"part_bytes":size})
    cfg["limits"]["logical_pair_bytes"]=len(body)
    desc={"schema":"p196.public-manifest-binding-cli.v1.multipart-json","original_name":"row-format-selected-pairs.json",
          "encoding":"utf-8","whole":A.pin(body),"parts":parts,"part_byte_limit":size,"complete_byte_inverse":True,
          "qualification":"Synthetic finite parts; no original evidence."}
    selected[cfg["pair_payload"]["descriptor_path"]]=enc(desc)
    return cfg,selected,body

def pair_fixture():
    rows=[{"old_path":"kept/source","new_path":"kept/destination","note":"line\\n and \u96ea","n":900719925474099312345,"ordered":{"z":2,"a":1}},
          {"old_path":"other/source","new_path":"other/destination","note":"spaces  \t and quotation \"","fraction":7.5}]
    rendered=[A.L.render_row(row) for row in rows]
    original=(b'{\n  "label": "literal outer data",\n  "moves": [\n'+b",\n".join(rendered)+
              b'\n  ],\n  "edits": [],\n  "new_files": []\n}\n')
    entries=[];pairs=[]
    for event in A.B.events(original):
        if event[0]!="row":continue
        _,collection,index,row,start,end=event
        before=original[start:end];after=A.C.render_compact_row(row,A.L)
        record={"collection":collection,"index":index,"offset":start,"before":A.pin(before),"after":A.pin(after),
                "saving":len(before)-len(after)}
        entries.append(record)
        pairs.append({"collection":collection,"index":index,"offset":start,"before":before.decode("utf-8"),
                      "after":after.decode("utf-8"),"before_identity":A.pin(before),"after_identity":A.pin(after),
                      "saving":record["saving"]})
    saving=sum(r["saving"] for r in entries)
    inspection={"source_map":A.pin(original),"selection_status":"UNSELECTED","maximum_manifest_bytes":100663296,
                "eligible_rows":copy.deepcopy(entries),"eligible_count":len(entries),"eligible_total_saving":saving,
                "unformatted_result_bytes":len(original)+19}
    proposal={"schema":"p196.public-map.exact-row-format-selection.v1","selection_status":"UNSELECTED_EXACT_FORMAT_PROPOSAL",
              "Root_review":None,"source_map":A.pin(original),"inspection_identity":None,"rows":copy.deepcopy(entries),
              "row_count":len(entries),"maximum_manifest_bytes":100663296,"saving":saving,
              "projected_result_bytes":inspection["unformatted_result_bytes"]-saving}
    envelope={"schema":"p196.public-map.unselected-format-pairs.v1","selection_status":"UNSELECTED_EXACT_FORMAT_PROPOSAL",
              "Root_review":None,"proposal":None,"source_map":A.pin(original),"pairs":pairs,
              "original_row_bytes_retained":True,"candidate_map_emitted":False,"map_written":False}
    return original,proposal,inspection,envelope

def pair_call(fixture):
    original,proposal,inspection,envelope=fixture
    inspection_raw=enc(inspection);proposal["inspection_identity"]=A.pin(inspection_raw)
    proposal_raw=enc(proposal);envelope["proposal"]=A.pin(proposal_raw)
    return A.verify_pair_semantics(original,proposal_raw,inspection_raw,enc(envelope),
                                   {"moves":2,"edits":0,"new_files":0})

class CustodyTests(unittest.TestCase):
    def test01_real_zip_all_crc_binary_part_and_hashes(self):
        cfg,rows=zip_fixture();selected,inventory,total=A.decode_original_archive(zipped(rows,zipfile.ZIP_DEFLATED),cfg)
        self.assertEqual(selected,dict(rows));self.assertEqual(total,sum(len(b) for _,b in rows))
        self.assertEqual(len(inventory),2)
        for row in inventory:self.assertEqual(row["identity"],A.pin(dict(rows)[row["path"]]))

    def test02_traversal_absolute_and_backslash_paths_refused(self):
        cfg,rows=zip_fixture()
        for name in ("../outside","/outside","a\\b","a/../b","C:drive"):
            with self.subTest(name=name),self.assertRaises(ValueError):
                A.decode_original_archive(zipped(rows+[(name,b"bad")]),cfg)

    def test03_duplicate_and_file_directory_collision_refused(self):
        cfg,rows=zip_fixture()
        for extra in ([rows[0]],[("receipt.json/child",b"x")],[("receipt.json/",b"")]):
            with self.subTest(extra=extra),self.assertRaises(ValueError):
                A.decode_original_archive(zipped(rows+extra),dict(cfg,limits=dict(cfg["limits"],regular_files=3 if extra[0][0].endswith("/child") else 2)))

    def test04_archive_symlink_refused(self):
        cfg,rows=zip_fixture();link=zipfile.ZipInfo(rows[0][0]);link.create_system=3
        link.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):A.decode_original_archive(zipped([(link,b"target"),rows[1]]),cfg)

    def test05_real_crc_corruption_refused(self):
        cfg,rows=zip_fixture();raw=zipped(rows)
        at=raw.index(rows[1][1]);broken=raw[:at]+b"X"+raw[at+1:]
        with self.assertRaises(zipfile.BadZipFile):A.decode_original_archive(broken,cfg)

    def test06_exact_member_count_size_depth_and_total_bounds(self):
        cfg,rows=zip_fixture()
        for key,value in (("regular_files",3),("member_bytes",2),("expanded_bytes",2),
                          ("selected_bytes",2),("max_member_depth",1),("max_members",1)):
            c=copy.deepcopy(cfg);c["limits"][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):A.decode_original_archive(zipped(rows),c)

    def test07_original_success_metadata_binds_every_provider(self):
        result=A.original_metadata(*metadata_fixture(),CFG)
        self.assertEqual(result["run"],CFG["original"]["run"]);self.assertEqual(result["job"],CFG["original"]["job"])
        self.assertEqual(result["conclusion"],"success");self.assertIsNone(result["formatting_authority"])
        self.assertFalse(result["native_acceptance"])

    def test08_wrong_metadata_failed_job_digest_attempt_and_integer_refused(self):
        changes=[(0,"head_sha","0"*40),(0,"run_attempt",2),(0,"run_attempt",True),(0,"path","other.yml"),
                 (1,"conclusion","failure"),(1,"id",1),(1,"head_sha","f"*40),(2,"digest","sha256:"+"0"*64),
                 (2,"size_in_bytes",True),(2,"expired",True)]
        for which,key,value in changes:
            rows=list(metadata_fixture());rows[which][key]=value
            with self.subTest(change=(which,key)),self.assertRaises(ValueError):A.original_metadata(*rows,CFG)

    def test09_duplicate_keys_and_nonfinite_json_refused(self):
        for body in (b'{"a":1,"a":2}',b'{"a":NaN}',b'{"a":Infinity}',b'{"a":-Infinity}'):
            with self.subTest(body=body),self.assertRaises(ValueError):A.M.strict(body)

    def test10_real_multipart_utf8_split_and_complete_inverse(self):
        cfg,selected,body=parts_fixture();actual,value,parts=A.reconstruct_pairs(selected,cfg)
        self.assertEqual(actual,body);self.assertEqual(value,A.M.strict(body))
        self.assertEqual(len(parts),cfg["pair_payload"]["part_count"])
        self.assertEqual(b"".join(selected[r["path"]] for r in parts),body)

    def test11_pair_part_missing_reordered_offset_and_mode_refused(self):
        for change in ("missing","order","offset","mode"):
            cfg,selected,_=parts_fixture();name=cfg["pair_payload"]["descriptor_path"];desc=A.M.strict(selected[name])
            if change=="missing":del selected["proposal/"+desc["parts"][0]["file"]]
            elif change=="order":desc["parts"][0],desc["parts"][1]=desc["parts"][1],desc["parts"][0]
            elif change=="offset":desc["parts"][0]["offset"]=1
            else:desc["parts"][0]["mode"]="100755"
            selected[name]=enc(desc)
            with self.subTest(change=change),self.assertRaises((ValueError,KeyError)):A.reconstruct_pairs(selected,cfg)

    def test12_pair_wrong_whole_identity_and_logical_bound_refused(self):
        for change in ("whole","bound","part"):
            cfg,selected,_=parts_fixture();name=cfg["pair_payload"]["descriptor_path"];desc=A.M.strict(selected[name])
            if change=="whole":
                cfg["pair_payload"]["whole"]["sha256"]="0"*64;desc["whole"]["sha256"]="0"*64
            elif change=="bound":cfg["limits"]["logical_pair_bytes"]-=1
            else:selected["proposal/"+desc["parts"][0]["file"]]+=b"x"
            selected[name]=enc(desc)
            with self.subTest(change=change),self.assertRaises(ValueError):A.reconstruct_pairs(selected,cfg)

    def test13_literal_parser_renderer_full_semantics_and_byte_inverse(self):
        fixture=pair_fixture();result=pair_call(fixture)
        self.assertEqual(result["selected_rows"],2);self.assertGreater(result["saving"],0)
        self.assertTrue(result["full_original_byte_inverse"]);self.assertTrue(result["every_untouched_byte_literal"])
        self.assertTrue(result["literal_parser_renderer"]);self.assertFalse(result["map_written"])
        self.assertIsNone(result["Root_formatting_authority"]);self.assertFalse(result["native_acceptance"])

    def test14_modified_string_even_with_rebound_pair_pins_refused(self):
        original,proposal,inspection,envelope=pair_fixture()
        p=envelope["pairs"][0];p["after"]=p["after"].replace("kept/","fake/")
        p["after_identity"]=A.pin(p["after"].encode("utf-8"))
        p["saving"]=len(p["before"].encode("utf-8"))-len(p["after"].encode("utf-8"))
        proposal["rows"][0]["after"]=p["after_identity"];inspection["eligible_rows"][0]["after"]=p["after_identity"]
        proposal["rows"][0]["saving"]=p["saving"];inspection["eligible_rows"][0]["saving"]=p["saving"]
        with self.assertRaises(ValueError):pair_call((original,proposal,inspection,envelope))

    def test15_wrong_offset_and_boolean_index_refused(self):
        for change in ("offset","index"):
            f=pair_fixture()
            for row in (f[1]["rows"][0],f[2]["eligible_rows"][0],f[3]["pairs"][0]):
                row[change]=row[change]+1 if change=="offset" else False
            with self.subTest(change=change),self.assertRaises(ValueError):pair_call(f)

    def test16_missing_duplicate_or_reordered_pair_refused(self):
        for change in ("missing","duplicate","reverse"):
            f=pair_fixture()
            if change=="missing":f[3]["pairs"].pop()
            elif change=="duplicate":f[3]["pairs"][1]=copy.deepcopy(f[3]["pairs"][0])
            else:f[3]["pairs"].reverse()
            with self.subTest(change=change),self.assertRaises(ValueError):pair_call(f)

    def test17_nonlegacy_source_preimage_and_wrong_complete_row_count_refused(self):
        f=pair_fixture();bad=f[0].replace(b'      "old_path":',b'       "old_path":',1)
        f=(bad,f[1],f[2],f[3])
        f[1]["source_map"]=f[2]["source_map"]=f[3]["source_map"]=A.pin(bad)
        with self.assertRaises(ValueError):pair_call(f)
        original,p,i,e=pair_fixture();ir=enc(i);p["inspection_identity"]=A.pin(ir);pr=enc(p);e["proposal"]=A.pin(pr)
        with self.assertRaises(ValueError):A.verify_pair_semantics(original,pr,ir,enc(e),{"moves":3,"edits":0,"new_files":0})

    def test18_root_authority_promotions_and_extra_pair_fields_refused(self):
        for key,value in (("Root_review",{}),("map_written",True),("candidate_map_emitted",True),("unknown",0)):
            f=pair_fixture();f[3][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):pair_call(f)

    def test19_selected_pair_pin_and_original_member_body_binding(self):
        f=pair_fixture();result=pair_call(f)
        self.assertEqual(result["source_map"],A.pin(f[0]));self.assertGreater(result["decoded_events"],4)
        f=pair_fixture();f[1]["rows"][0]["before"]["git_blob"]="0"*40
        f[2]["eligible_rows"][0]["before"]["git_blob"]="0"*40
        with self.assertRaises(ValueError):pair_call(f)
        cfg,rows=zip_fixture();selected=dict(rows);A.verify_member_pins(selected,cfg)
        selected["receipt.json"]=b'{"wrong":true}\n'
        with self.assertRaises(ValueError):A.verify_member_pins(selected,cfg)

    def test20_genuine_root_input_required_and_no_endpoint_or_native_effects(self):
        raw=b"{}\n"
        with self.assertRaises((ValueError,KeyError,TypeError)):
            A.root_scope(raw,A.pin(raw),CFG,A.local_files((HERE/"configuration.json").read_bytes()),0,{}, {})
        self.assertEqual(A.M.J["same_run_ZIP_requests"],0)
        self.assertEqual(A.M.J["original_artifact_endpoint_requests"],0)
        self.assertEqual(A.M.J["immutable_blob_create_intents"],0)
        self.assertEqual(A.M.PUBLISHED,{})
        self.assertEqual(A.CONFIG_PIN,A.pin((HERE/"configuration.json").read_bytes()))

class Result(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.started=[];self.passed=[]
    def startTest(self,test):self.started.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):self.passed.append(test._testMethodName);super().addSuccess(test)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    names=sorted(n for n in dir(CustodyTests) if n.startswith("test"))
    before=A.local_files((HERE/"configuration.json").read_bytes())
    result=unittest.TextTestRunner(verbosity=2,resultclass=Result).run(unittest.defaultTestLoader.loadTestsFromTestCase(CustodyTests))
    after=A.local_files((HERE/"configuration.json").read_bytes())
    status="PASS" if result.wasSuccessful() and result.testsRun==20 and not result.skipped and before==after else "FAIL"
    report={"schema":"p196.public-row-format.custody-cases.v1","status":status,"testsRun":result.testsRun,
            "case_names":names,"started":result.started,"passed":result.passed,
            "failures":[[str(a),b] for a,b in result.failures],"errors":[[str(a),b] for a,b in result.errors],
            "skipped":[[str(a),b] for a,b in result.skipped],"expectedFailures":[[str(a),b] for a,b in result.expectedFailures],
            "unexpectedSuccesses":[str(a) for a in result.unexpectedSuccesses],
            "source_files_before":before,"source_files_after":after,
            "provider":{"run_id":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
                        "head":os.environ.get("GITHUB_SHA"),"job":os.environ.get("GITHUB_JOB")},
            "original_endpoint_requests":0,"native_execution":False}
    raw=enc(report)
    if len(raw)>1048576:raise SystemExit("Bounded complete local-case report")
    destination=Path(sys.argv[2]).absolute()
    with destination.open("xb") as out:out.write(raw)
    if destination.read_bytes()!=raw:raise SystemExit("Exact case report inverse")
    raise SystemExit(0 if status=="PASS" else 1)
