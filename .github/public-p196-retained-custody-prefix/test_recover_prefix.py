#!/usr/bin/env python3
"""Twenty offline prefix/large-wrapper cases; no artifact request or native execution."""
from pathlib import Path
import copy,hashlib,importlib.util,io,json,os,re,stat,sys,tempfile,unittest,warnings,zipfile
from unittest import mock
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("execution_prefix_owned",HERE/"recover_prefix.py")
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
CFG=A.M.strict((HERE/"configuration.json").read_bytes())
PREVIOUS=A.prior_config(CFG);OLD=A.R.original_config(PREVIOUS)
T=A.C.load(A.PRIOR/"test_resume_retained.py","prefix_literal_resume_tests",CFG["prior_tests"])
P=A.C.load(A.R.OLD/"test_archive_inspection.py","prefix_literal_pair_tests",CFG["original_tests"])

def zipped(rows):
    out=io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_STORED) as z:
            for name,body in rows:z.writestr(name,body)
    return out.getvalue()

def fixture():
    cfg=copy.deepcopy(OLD);logical={}
    for row in cfg["report_members"].values():logical[row["path"]]=b"{}\n"
    for name in cfg["supporting_members"]:logical[name]=b"{}\n"
    for n in range(25):logical[cfg["pair_payload"]["part_directory"]+"/%04d.bin"%n]=b"\x00\xffpart"+bytes([n])
    for row in cfg["report_members"].values():row["identity"]=A.pin(logical[row["path"]])
    cfg["supporting_members"]={name:A.pin(logical[name]) for name in cfg["supporting_members"]}
    cfg["limits"].update(regular_files=42,max_members=100,expanded_bytes=4194304,selected_bytes=4194304,member_bytes=1048576)
    return cfg,logical,[("execution/"+name,body) for name,body in logical.items()]

def semantic_fixture():
    cfg,logical,rows=fixture();original,proposal,inspection,pairs=P.pair_fixture()
    inspection_raw=P.enc(inspection);proposal["inspection_identity"]=A.pin(inspection_raw)
    proposal_raw=P.enc(proposal);pairs["proposal"]=A.pin(proposal_raw);pair_raw=P.enc(pairs)
    size=(len(pair_raw)+24)//25;parts=[]
    for n,start in enumerate(range(0,len(pair_raw),size)):
        block=pair_raw[start:start+size];name="row-format-selected-pairs.json.parts/%04d.bin"%n
        parts.append({"file":name,"offset":start,"identity":A.pin(block),"mode":"100644"})
        logical["proposal/"+name]=block
    if len(parts)!=25:raise ValueError("Exact25 synthetic parts")
    cfg["pair_payload"].update(whole=A.pin(pair_raw),part_bytes=size,part_count=25)
    cfg["limits"]["logical_pair_bytes"]=len(pair_raw)
    desc={"schema":"p196.public-manifest-binding-cli.v1.multipart-json","original_name":"row-format-selected-pairs.json",
          "encoding":"utf-8","whole":A.pin(pair_raw),"parts":parts,"part_byte_limit":size,"complete_byte_inverse":True,
          "qualification":"Synthetic local fixture only"}
    logical[cfg["pair_payload"]["descriptor_path"]]=P.enc(desc)
    logical["inspection/before-map.json"]=original
    logical["proposal/row-format-proposal.json"]=proposal_raw
    logical["inspection/row-format-inspection.json"]=inspection_raw
    for row in cfg["report_members"].values():row["identity"]=A.pin(logical[row["path"]])
    cfg["supporting_members"]={name:A.pin(logical[name]) for name in cfg["supporting_members"]}
    return cfg,logical,[("execution/"+name,body) for name,body in logical.items()]

def metadata(cfg):
    s=cfg["latest_derivative"]
    run={"id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"event":"push",
         "head_branch":cfg["branch"].removeprefix("refs/heads/"),"name":s["workflow"],"path":s["workflow_path"],
         "status":"completed","conclusion":s["conclusion"],"repository":{"id":cfg["repository_id"],"full_name":cfg["repository"]}}
    job={"id":s["job"],"run_id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"name":s["job_name"],
         "status":"completed","conclusion":s["conclusion"]}
    artifact={"id":s["artifact"],"name":s["name"],"expired":False,"size_in_bytes":s["bytes"],"digest":"sha256:"+s["sha256"],
              "workflow_run":{"id":s["run"],"head_sha":s["head"],"repository_id":cfg["repository_id"],
                              "head_repository_id":cfg["repository_id"]}}
    return {"run":run,"job":job,"artifact":artifact}

def root_fixture():
    value,_,now,env,event=T.root_fixture();files=A.local_files()
    value.update(schema="p196.retained-format-prefix.Root-INPUT.v1",status="ROOT_AUTHORIZED_SINGLE_RETAINED_PREFIX_RECOVERY",
                 configuration=A.CONFIG_PIN,files=files,latest_derivative=CFG["latest_derivative"],
                 previous_failure=CFG["previous_failure"],archive_member_prefix="execution/",
                 transport_policy=CFG["latest_transport"])
    value["activation"].update(workflow_path=CFG["workflow_path"],workflow_name=CFG["workflow"],job=CFG["job"])
    env.update(GITHUB_WORKFLOW=CFG["workflow"],GITHUB_JOB=CFG["job"],
               GITHUB_WORKFLOW_REF=CFG["repository"]+"/"+CFG["workflow_path"]+"@"+CFG["branch"])
    return value,files,now,env,event

def report(names,schema,files,provider):
    return {"schema":schema,"status":"PASS","testsRun":len(names),"case_names":names,"started":names,"passed":names,
            "failures":[],"errors":[],"skipped":[],"expectedFailures":[],"unexpectedSuccesses":[],
            "source_files_before":files,"source_files_after":files,"provider":provider,
            "endpoint_requests":0,"original_endpoint_requests":0,"native_execution":False}

def previous_fixture():
    cfg=copy.deepcopy(CFG);base="p196-retained-format-resume/";job="p196-retained-resume-job/";members={};s=cfg["previous_failure"]
    old_files=A.C.local_files(A.whole(A.R.OLD/"configuration.json",A.C.CONFIG_PIN));prior_files=A.R.local_files()
    prior_cfg=A.M.strict(A.whole(A.ROOT/".github/public-p196-full-domain-custody/custody.json"))
    names12=sorted(re.findall(r"^    def (test[^ (]+)\(",(A.ROOT/".github/public-p196-full-domain-custody/test_publish_measurement.py").read_text(),re.M))
    twelve={"schema":"p196.public-full.custody-owned-cases.v1","status":"PASSED","ran":12,"expected":12,"methods":names12,
            "failures":[],"errors":[],"skipped":[],"publisher_source":A.pin(Path(A.M.__file__).read_bytes()),
            "test_source":prior_cfg["custody_test_source"],"native_execution":False,"endpoint_requests":0}
    names20=sorted(re.findall(r"^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):",(A.R.OLD/"test_archive_inspection.py").read_text(),re.M))
    names24=sorted(re.findall(r"^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):",(A.PRIOR/"test_resume_retained.py").read_text(),re.M))
    values={"prior12.json":twelve,"cases.json":report(names20,"p196.public-row-format.custody-cases.v1",old_files,s["provider"]),
            "resume24.json":report(names24,"p196.retained-format-custody.owned-cases.v1",prior_files,s["provider"])}
    for name,value in values.items():members[job+name]=A.encoded(value)
    for before,after in (("literal12.json","prior12.json"),("literal20.json","cases.json"),("resume24.json","resume24.json")):
        members[base+"inputs/"+before]=members[job+after]
    grant={"configuration":cfg["prior_configuration"],"files":prior_files,"latest_derivative":PREVIOUS["latest_derivative"],
           "historical_failure":PREVIOUS["historical_failure"],"status":"ROOT_AUTHORIZED_SINGLE_RETAINED_DERIVATIVE_RESUME",
           "native_acceptance":False,"formatting_authority":None}
    members[base+"inputs/Root-INPUT.json"]=A.encoded(grant);s["Root_INPUT"]=A.pin(members[base+"inputs/Root-INPUT.json"])
    members[base+"inputs/configuration.json"]=(A.PRIOR/"configuration.json").read_bytes()
    expected=dict(prior_files);expected["Root-INPUT.json"]=s["Root_INPUT"]
    members[job+"source-preflight.json"]=A.encoded({"status":"PASS_COMPLETE_PINNED_SOURCE_SYNTAX","new_files":expected,
        "literal_controls":{},"unchanged_original_files":old_files,"original_endpoint_requests":0,"native_execution":False})
    for name,value in metadata(PREVIOUS).items():members[base+"providers/derivative-"+name+".json"]=A.encoded(value)
    journal={"derivative_requests":{"run":1,"job":1,"artifact":1,"ZIP":1},"latest_derivative_ZIP_requests":1,
             "signed_download_requests":1,"pending_immutable_write":None,"native_acceptance":False,
             "historical_pending_write":PREVIOUS["historical_failure"]["journal"]}
    for name in ("original_inspection_ZIP_requests","original_LOG_requests","original_artifact_endpoint_requests",
                 "original_native_product_ZIP_requests","whole_original_zip_create_requests","bridge_immutable_Git_reads",
                 "immutable_blob_create_intents","immutable_blob_readbacks","remote_ref_writes"):journal[name]=0
    failure={"schema":"p196.retained-format-custody.failure.v1","status":"FAILED_OR_INCOMPLETE","error_type":"ValueError",
             "error":"Complete selected member paths","journal":journal,"completed_delivery_roles":[],
             "Root_formatting_authority":None,"native_acceptance":False,"ref_updates":0}
    members[base+"failure.json"]=A.encoded(failure);members[base+"request-journal.json"]=A.encoded(journal)
    s["record"]=A.pin(members[base+"failure.json"]);s["journal"]=A.pin(members[base+"request-journal.json"])
    return cfg,members

class PrefixTests(unittest.TestCase):
    def test01_real42_prefix_mapping_crc_and_byte_inverse(self):
        cfg,logical,rows=fixture();before=A.encoded(cfg)
        selected,inventory,total,mapping=A.decode_prefixed_original(zipped(rows),cfg,"execution/")
        self.assertEqual(selected,logical);self.assertEqual(total,sum(map(len,logical.values())))
        self.assertEqual(len(inventory),42);self.assertEqual(mapping["count"],42)
        self.assertEqual(A.encoded(cfg),before)
        self.assertTrue(mapping["configuration_inverse"]);self.assertTrue(mapping["every_selected_byte_literal"])
        self.assertEqual({r["physical"]:selected[r["logical"]] for r in mapping["rows"]},dict(rows))
        for row in inventory:self.assertEqual(row["identity"],A.pin(dict(rows)[row["path"]]))
        self.assertIsNone(mapping["Root_formatting_authority"]);self.assertFalse(mapping["native_acceptance"])

    def test02_original_unprefixed_selector_failure_is_reproduced(self):
        cfg,logical,rows=fixture();raw=zipped(rows)
        with self.assertRaisesRegex(ValueError,"Complete selected member paths"):
            A.C.decode_original_archive(raw,cfg)
        selected,_,_,_=A.decode_prefixed_original(raw,cfg,"execution/")
        self.assertEqual(selected,logical)
        with self.assertRaisesRegex(ValueError,"Complete selected member paths"):
            A.decode_prefixed_original(zipped(list(logical.items())),cfg,"execution/")

    def test03_only_one_exact_prefix_is_accepted(self):
        cfg,_,rows=fixture()
        for prefix in ("","execution","execution/execution/","../execution/","other/","/execution/",None,True):
            with self.subTest(prefix=prefix),self.assertRaises(ValueError):
                A.decode_prefixed_original(zipped(rows),cfg,prefix)
        key=next(iter(cfg["report_members"]));cfg["report_members"][key]["path"]="execution/"+cfg["report_members"][key]["path"]
        with self.assertRaises(ValueError):A.decode_prefixed_original(zipped(rows),cfg,"execution/")

    def test04_mixed_missing_extra_and_duplicate_domains_are_refused(self):
        cfg,_,rows=fixture()
        changed=[rows[1:],[*rows,("execution/extra",b"{}")],[*rows,rows[0]],
                 [(rows[0][0].removeprefix("execution/"),rows[0][1]),*rows[1:]]]
        for value in changed:
            with self.subTest(names=[x[0] for x in value]),self.assertRaises(ValueError):
                A.decode_prefixed_original(zipped(value),cfg,"execution/")

    def test05_actual_directory_inventory_remains_physical(self):
        cfg,logical,rows=fixture()
        rows=[("execution/",b""),*rows]
        selected,inventory,_,mapping=A.decode_prefixed_original(zipped(rows),cfg,"execution/")
        self.assertEqual(selected,logical);self.assertEqual(len(inventory),43)
        self.assertEqual(inventory[0]["path"],"execution/");self.assertTrue(inventory[0]["directory"])
        self.assertEqual(len(mapping["rows"]),42)
        bad=[*rows,("execution/inspection",b"bad")]
        with self.assertRaises(ValueError):A.decode_prefixed_original(zipped(bad),cfg,"execution/")

    def test06_unsafe_names_symlinks_and_duplicate_selector_refused(self):
        cfg,_,rows=fixture()
        for name in ("../escape","/absolute","execution/a\\b","execution/a/../b","execution/C:drive"):
            bad=copy.deepcopy(cfg);bad["limits"]["regular_files"]=43
            with self.subTest(name=name),self.assertRaises(ValueError):
                A.decode_prefixed_original(zipped([*rows,(name,b"bad")]),bad,"execution/")
        link=zipfile.ZipInfo(rows[0][0]);link.create_system=3;link.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):
            A.decode_prefixed_original(zipped([(link,b"target"),*rows[1:]]),cfg,"execution/")
        keys=list(cfg["report_members"]);cfg["report_members"][keys[1]]["path"]=cfg["report_members"][keys[0]]["path"]
        with self.assertRaises(ValueError):A.decode_prefixed_original(zipped(rows),cfg,"execution/")

    def test07_real_crc_corruption_is_refused(self):
        cfg,_,rows=fixture();raw=zipped(rows);payload=rows[-1][1];at=raw.index(payload)
        broken=raw[:at]+bytes([raw[at]^255])+raw[at+1:]
        with self.assertRaises(zipfile.BadZipFile):A.decode_prefixed_original(broken,cfg,"execution/")

    def test08_original_bounds_and_pin_checks_are_unchanged(self):
        cfg,_,rows=fixture();raw=zipped(rows)
        for key,value in (("regular_files",41),("max_members",41),("member_bytes",1),
                          ("expanded_bytes",1),("selected_bytes",1),("max_member_depth",1),("member_path_bytes",1)):
            bad=copy.deepcopy(cfg);bad["limits"][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):A.decode_prefixed_original(raw,bad,"execution/")
        selected,_,_,_=A.decode_prefixed_original(raw,cfg,"execution/")
        A.C.verify_member_pins(selected,cfg)
        key=next(iter(cfg["report_members"]));selected[cfg["report_members"][key]["path"]]+=b" "
        with self.assertRaises(ValueError):A.C.verify_member_pins(selected,cfg)
        self.assertEqual(CFG["limits"],PREVIOUS["limits"]);self.assertEqual(CFG["limits"],OLD["limits"])
        self.assertEqual((CFG["limits"]["local_file_bytes"],CFG["limits"]["local_total_bytes"]),
                         (100663296,2147483648))

    def test09_real_wrapper_domain_remains_exact(self):
        bodies={"a/one":b"\x00\xff","a/two":b'{"v":2}\n'}
        raw=zipped(list(bodies.items()))
        spec={**A.pin(raw),"regular_files":2,"members":{name:{"identity":A.pin(body),
              "maximum_bytes":len(body),"crc32":None} for name,body in bodies.items()}}
        files,inventory,total=A.R.decode_wrapper(raw,spec,CFG["limits"])
        self.assertEqual(files,bodies);self.assertEqual(total,sum(map(len,bodies.values())))
        self.assertEqual(len(inventory),2)
        for changed in (list(bodies.items())[:-1],[*bodies.items(),("a/extra",b"x")]):
            bad=zipped(changed);bound={**spec,**A.pin(bad)}
            with self.assertRaises(ValueError):A.R.decode_wrapper(bad,bound,CFG["limits"])

    def test10_prefix_to25_parts_and_literal_semantic_inverse(self):
        cfg,logical,rows=semantic_fixture()
        selected,_,_,mapping=A.decode_prefixed_original(zipped(rows),cfg,"execution/")
        self.assertEqual(selected,logical);A.C.verify_member_pins(selected,cfg)
        raw,parsed,parts=A.C.reconstruct_pairs(selected,cfg)
        self.assertEqual(len(parts),25);self.assertEqual(A.pin(raw),cfg["pair_payload"]["whole"])
        result=A.C.verify_pair_semantics(selected["inspection/before-map.json"],
                 selected["proposal/row-format-proposal.json"],selected["inspection/row-format-inspection.json"],
                 raw,{"moves":2,"edits":0,"new_files":0})
        self.assertEqual(result["selected_rows"],2);self.assertTrue(result["full_original_byte_inverse"])
        self.assertTrue(result["every_untouched_byte_literal"]);self.assertFalse(result["map_written"])
        self.assertEqual(mapping["count"],42);self.assertIsNone(result["Root_formatting_authority"])

    def test11_part_corruption_and_rehashed_semantic_change_refused(self):
        cfg,_,rows=semantic_fixture();selected,_,_,_=A.decode_prefixed_original(zipped(rows),cfg,"execution/")
        bad=dict(selected);key=cfg["pair_payload"]["part_directory"]+"/0000.bin";bad[key]+=b" "
        with self.assertRaises(ValueError):A.C.reconstruct_pairs(bad,cfg)
        f=P.pair_fixture();f[3]["pairs"][0]["after"]+=" "
        with self.assertRaises(ValueError):P.pair_call(f)
        f=P.pair_fixture();f[3]["pairs"][0]["after"]=f[3]["pairs"][0]["after"].replace('"n":900719925474099312345','"n":900719925474099312346')
        f[3]["pairs"][0]["after_identity"]=A.pin(f[3]["pairs"][0]["after"].encode("utf-8"))
        with self.assertRaises(ValueError):P.pair_call(f)

    def test12_larger_than96mib_transport_is_retained_only_as_bounded_files(self):
        raw=b"\x5a"*(100663296+1);spec=A.pin(raw)
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp)/"parts";result=A.retain_transport_parts(raw,spec,directory,4194304)
            self.assertEqual(result["whole"],spec);self.assertTrue(result["complete_byte_inverse"])
            self.assertFalse(result["public_Git_whole_container_delivery"]);self.assertEqual(len(result["parts"]),25)
            position=0;sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0")
            for row in result["parts"]:
                path=directory/row["file"];body=path.read_bytes()
                self.assertEqual(row["offset"],position);self.assertEqual(A.pin(body),row["identity"])
                self.assertLessEqual(path.stat().st_size,4194304);self.assertEqual(body,raw[position:position+len(body)])
                sha.update(body);git.update(body);position+=len(body)
            self.assertEqual(position,len(raw));self.assertEqual(sha.hexdigest(),spec["sha256"])
            self.assertEqual(git.hexdigest(),spec["git_blob"])
            self.assertEqual({p.name for p in Path(tmp).iterdir()},{"parts"})

    def test13_transport_wrong_identity_type_bounds_and_existing_path_refused(self):
        raw=b"exact\x00";spec=A.pin(raw)
        variants=[({**spec,"sha256":"0"*64},4194304),({**spec,"bytes":True},4194304),
                  ({**spec,"bytes":len(raw)+1},4194304),(spec,True),(spec,100663296)]
        with tempfile.TemporaryDirectory() as tmp:
            for n,(bound,size) in enumerate(variants):
                with self.subTest(n=n),self.assertRaises(ValueError):
                    A.retain_transport_parts(raw,bound,Path(tmp)/str(n),size)
            existing=Path(tmp)/"existing";existing.mkdir()
            with self.assertRaises(ValueError):A.retain_transport_parts(raw,spec,existing,4194304)
            link=Path(tmp)/"link";link.symlink_to(existing,target_is_directory=True)
            with self.assertRaises(ValueError):A.retain_transport_parts(raw,spec,link,4194304)

    def test14_latest_failed_metadata_binds_exact_run_job_and_artifact(self):
        result=A.derivative_metadata(metadata(CFG),CFG)
        self.assertEqual(result["status"],"PASS_EXACT_FAILED_DERIVATIVE_IDENTITY")
        self.assertEqual(result["artifact"],18393790080);self.assertEqual(result["conclusion"],"failure")
        self.assertFalse(result["native_acceptance"])
        for role,key,value in (("run","conclusion","success"),("job","conclusion","success"),
                               ("artifact","id",18390681241),("artifact","id",18392645195),
                               ("artifact","expired",True),("artifact","digest","sha256:"+"0"*64),
                               ("run","run_attempt",True),("job","run_attempt",True),("artifact","size_in_bytes",True),
                               ("run","head_sha","0"*40),("job","head_sha","0"*40),("run","event","workflow_dispatch"),
                               ("run","path","other.yml")):
            values=metadata(CFG);values[role][key]=value
            with self.subTest(role=role,key=key),self.assertRaises(ValueError):A.derivative_metadata(values,CFG)

    def test15_wrong_nested_producer_or_unsafe_domain_is_refused(self):
        for key,value in (("id",True),("id",1),("head_sha","f"*40),("repository_id",True),("head_repository_id",1)):
            values=metadata(CFG);values["artifact"]["workflow_run"][key]=value
            with self.subTest(key=key,value=value),self.assertRaises(ValueError):A.derivative_metadata(values,CFG)
        values=metadata(CFG);values["run"]["repository"]["full_name"]="other/repository"
        with self.assertRaises(ValueError):A.derivative_metadata(values,CFG)
        values=metadata(CFG);values["artifact"]["name"]+="extra"
        with self.assertRaises(ValueError):A.derivative_metadata(values,CFG)

    def test16_synthetic_root_lease_and_exact_authority_refusals(self):
        value,files,now,env,event=root_fixture();raw=A.encoded(value)
        grant,provider=A.root_scope(raw,A.pin(raw),CFG,files,now,env,event)
        self.assertEqual(grant,value);self.assertEqual(provider["run_id"],"999999")
        for key,changed in (("archive_member_prefix","other/"),("original_inspection_ZIP_requests",1),
                            ("latest_derivative_ZIP_requests",True),("whole_original_zip_create_requests",1),
                            ("automatic_retry",True),("native_acceptance",True),("formatting_authority",{}),
                            ("ref_updates",1),("extra","not allowed")):
            bad=copy.deepcopy(value);bad[key]=changed;body=A.encoded(bad)
            with self.subTest(key=key),self.assertRaises(ValueError):A.root_scope(body,A.pin(body),CFG,files,now,env,event)
        with self.assertRaises(ValueError):A.root_scope(raw,A.pin(raw),CFG,files,now+28801,env,event)
        bad=copy.deepcopy(event);bad["before"]="0"*40
        with self.assertRaises(ValueError):A.root_scope(raw,A.pin(raw),CFG,files,now,env,bad)

    def test17_once_only_intents_remain_fatal_without_a_network_call(self):
        journal={"derivative_requests":{"run":0,"job":0,"artifact":0,"ZIP":0},"latest_derivative_ZIP_requests":0}
        with mock.patch.object(A.M,"J",journal),mock.patch.object(A.M,"persist_journal") as persist:
            for key in ("run","job","artifact","ZIP"):
                A.R.once(key)
                with self.assertRaises(ValueError):A.R.once(key)
            with self.assertRaises(ValueError):A.R.once("original")
            self.assertEqual(journal["derivative_requests"],{"run":1,"job":1,"artifact":1,"ZIP":1})
            self.assertEqual(journal["latest_derivative_ZIP_requests"],1);self.assertEqual(persist.call_count,4)

    def test18_complete_conservative_budget_keeps_all_original_caps(self):
        value=A.configuration_budget(CFG,PREVIOUS,OLD);roles=value["roles"]
        self.assertEqual(len(roles),100);self.assertEqual(value["successful_publication_upper_bound"],629)
        self.assertEqual(value["maximum_raw_bytes"],432541894);self.assertFalse(value["latest_wrapper_container_delivery"])
        self.assertNotIn("archives/latest-derivative.zip",roles)
        for name in ("archives/retained-diagnostic-wrapper.zip","archives/retained-failure-wrapper.zip",
                     "archives/original-inspection.zip"):
            self.assertIn(name,roles);self.assertEqual(roles[name]["transport"],"base64")
        self.assertFalse(any("transport-wrapper.zip" in name for name in roles))
        self.assertLessEqual(max(row["maximum_bytes"] for row in roles.values()),100663296)
        self.assertEqual(CFG["limits"]["max_blob_writes"],768)
        self.assertEqual(A.R.RAW_PART_BYTES,786432);self.assertEqual(A.R.MAX_PART_BYTES,1048577)
        for key,value in (("max_blob_writes",629),("local_total_bytes",432541894)):
            bad=copy.deepcopy(CFG);bad["limits"][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):A.configuration_budget(bad,PREVIOUS,OLD)

    def test19_previous_failed56_case_and_source_chain_has_no_new_credit(self):
        cfg,members=previous_fixture();value=A.previous_resume_failure(members,cfg,PREVIOUS,{})
        self.assertEqual(value["historical_cases"],56);self.assertEqual(value["prior_new_publications"],0)
        self.assertFalse(value["native_acceptance"]);self.assertFalse(value["original_reacquisition"])
        base="p196-retained-format-resume/"
        for signed in (0,2,True):
            branch_cfg,branch_members=previous_fixture()
            journal=A.M.strict(branch_members[base+"request-journal.json"]);journal["signed_download_requests"]=signed
            failure=A.M.strict(branch_members[base+"failure.json"]);failure["journal"]=journal
            branch_members[base+"request-journal.json"]=A.encoded(journal);branch_members[base+"failure.json"]=A.encoded(failure)
            branch_cfg["previous_failure"]["journal"]=A.pin(branch_members[base+"request-journal.json"])
            branch_cfg["previous_failure"]["record"]=A.pin(branch_members[base+"failure.json"])
            if type(signed) is int and signed==0:
                self.assertEqual(A.previous_resume_failure(branch_members,branch_cfg,PREVIOUS,{})["historical_cases"],56)
            else:
                with self.assertRaises(ValueError):A.previous_resume_failure(branch_members,branch_cfg,PREVIOUS,{})
        for key,changed in (("error","other error"),("completed_delivery_roles",["unexpected"]),
                            ("native_acceptance",True),("Root_formatting_authority",{})):
            bad_cfg,bad_members=previous_fixture();bad=A.M.strict(bad_members[base+"failure.json"]);bad[key]=changed
            bad_members[base+"failure.json"]=A.encoded(bad);bad_cfg["previous_failure"]["record"]=A.pin(bad_members[base+"failure.json"])
            with self.subTest(key=key),self.assertRaises(ValueError):
                A.previous_resume_failure(bad_members,bad_cfg,PREVIOUS,{})
        bad_cfg,bad_members=previous_fixture();name=base+"inputs/literal20.json";bad_members[name]+=b" "
        with self.assertRaises(ValueError):A.previous_resume_failure(bad_members,bad_cfg,PREVIOUS,{})

    def test20_current20_report_and_whole_literal_controls_are_required(self):
        names=sorted(n for n in dir(PrefixTests) if n.startswith("test"));files=A.local_files()
        provider={"run_id":"1","attempt":"1","head":"a"*40,"job":"custody"}
        value=report(names,"p196.retained-format-prefix.owned-cases.v1",files,provider)
        self.assertEqual(A.validate_prefix_cases(A.encoded(value),files,provider),value)
        for key,changed in (("testsRun",True),("testsRun",19),("passed",names[:-1]),("skipped",["one"]),
                            ("endpoint_requests",1),("native_execution",True),("source_files_after",{})):
            bad=copy.deepcopy(value);bad[key]=changed
            with self.subTest(key=key),self.assertRaises(ValueError):A.validate_prefix_cases(A.encoded(bad),files,provider)
        self.assertEqual(A.pin((A.PRIOR/"resume_retained.py").read_bytes()),CFG["prior_adapter"])
        self.assertEqual(A.pin((A.PRIOR/"test_resume_retained.py").read_bytes()),CFG["prior_tests"])
        self.assertEqual(A.pin((A.R.OLD/"archive_inspection.py").read_bytes()),CFG["original_adapter"])
        self.assertEqual(A.pin((A.R.OLD/"test_archive_inspection.py").read_bytes()),CFG["original_tests"])
        self.assertEqual(OLD["limits"]["regular_files"],2085);self.assertEqual(OLD["pair_payload"]["part_count"],25)

class Result(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.started=[];self.passed=[]
    def startTest(self,test):self.started.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):self.passed.append(test._testMethodName);super().addSuccess(test)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    names=sorted(n for n in dir(PrefixTests) if n.startswith("test"));before=A.local_files()
    with mock.patch.object(A.O,"request",side_effect=AssertionError("No endpoint in local prefix cases")), \
         mock.patch.object(A.M,"post_verified",side_effect=AssertionError("No publication in local prefix cases")):
        result=unittest.TextTestRunner(verbosity=2,resultclass=Result).run(unittest.defaultTestLoader.loadTestsFromTestCase(PrefixTests))
    after=A.local_files()
    status="PASS" if (result.wasSuccessful() and result.testsRun==len(names)==20 and result.started==result.passed==names
                       and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses
                       and before==after) else "FAIL"
    value={"schema":"p196.retained-format-prefix.owned-cases.v1","status":status,"testsRun":result.testsRun,
           "case_names":names,"started":result.started,"passed":result.passed,
           "failures":[[str(a),b] for a,b in result.failures],"errors":[[str(a),b] for a,b in result.errors],
           "skipped":[[str(a),b] for a,b in result.skipped],"expectedFailures":[[str(a),b] for a,b in result.expectedFailures],
           "unexpectedSuccesses":[str(a) for a in result.unexpectedSuccesses],
           "source_files_before":before,"source_files_after":after,
           "provider":{"run_id":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
                       "head":os.environ.get("GITHUB_SHA"),"job":os.environ.get("GITHUB_JOB")},
           "endpoint_requests":0,"native_execution":False}
    raw=A.encoded(value)
    if len(raw)>1048576:raise SystemExit("Bounded complete local case report")
    destination=Path(sys.argv[2]).absolute()
    with destination.open("xb") as out:out.write(raw)
    if destination.read_bytes()!=raw:raise SystemExit("Exact case report inverse")
    raise SystemExit(0 if status=="PASS" else 1)
