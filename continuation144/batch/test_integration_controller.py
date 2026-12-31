#!/usr/bin/env python3
"""Owned continuation-wrapper fixtures. No production DATA, grant or Git mutation."""
import copy
import datetime as dt
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module
S = load("owned_continuation_adapter", HERE / "continuation_runtime.py")
C = load("owned_continuation_controller", HERE / "integration_controller.py")
PLANS = json.loads((HERE / "fixed-stage-plans.json").read_text("utf-8"))
FIXTURE = b"owned input\n"
P = S.identity(FIXTURE)

def tiny_spec(kind="blob"):
    row = {"identity":P,"delivery":kind}
    if kind == "parts":
        row["parts"]=[{"index":0,"offset":0,"identity":S.identity(FIXTURE[:4])},
                      {"index":1,"offset":4,"identity":S.identity(FIXTURE[4:])}]
    return {"stage_files":{"owned.json":row},"bundle_files":{"owned.json":P},
            "limits":dict(C.LIMITS)}

def get_owned(expected, destination):
    bodies = [FIXTURE,FIXTURE[:4],FIXTURE[4:]]
    raw = next(body for body in bodies if S.identity(body) == expected)
    destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)

def case_row(name="wrapper"):
    return {"name":name,"count":2,"methods":["test01","test02"],"report_schema":"owned.report"}

def case_record(name="wrapper"):
    if name == "wrapper":
        return {"schema":"owned.report","suite":"wrapper","complete":True,"successful":True,
                "count":2,"methods":["Owned.test01","Owned.test02"],
                "failures":0,"errors":0,"skips":0,"native_commands":0}
    return {"schema":"owned.report","status":"PASS","cases":2,"ran":2,"failures":0,
            "errors":0,"skipped":0,"fixture_names":["test01","test02"],
            "synthetic_DATA_is_not_genuine_admission":True,"original_requests":0,"native_commands":0}

def control_fixture():
    s=C.SPEC["stage"]
    source=s.get("predecessor_SOURCE",P);adoption=s.get("predecessor_ROOT_SOURCE",P)
    now=dt.datetime(2030,1,1,tzinfo=dt.timezone.utc)
    before={"commit":"1"*40,"tree":"2"*40};current="3"*40
    authority={"enabled":True,"scope":"reviewed-fixed-ledger-stage-and-fresh-custody",
        "nonce":"4"*32,"issued_at":"2030-01-01T00:00:00Z","expires_at":"2030-01-01T01:00:00Z",
        "activation_limit":1,"event_name":"push","controller_ref":"refs/heads/main",
        "main_before":before,"owner_agent_id":999999,
        "ownership_at_issue":{"agent_id":999999,"fences":{"assembly":1,"transport":2,"organization":3},
                              "receipt":P},
        "target":{"commit":C.HEAD,"tree":C.TREE},"original_artifact_requests":0,
        "original_log_requests":0,"native_commands":0,
        "custody_ref":C.SPEC["publication_scope"]["prefix"]+"4"*32,
        "custody_expected_old":None,"custody_push_limit":1,"main_updates":0,
        "validation_ref_updates":0,"existing_ref_rewrites":0,
        "publication_base":{"ref":"refs/heads/organization/physical-reorganization-validation",
                            "commit":"5"*40,"tree":"6"*40},
        "input_ledger_DATA":P,"input_ledger_producer_SOURCE":source}
    c={"schema":C.SCHEMA+".Root-controls","status":"GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW",
       "repository":C.SPEC["repository"],"specification":C.SPEC_PIN,
       "target":{"commit":C.HEAD,"tree":C.TREE},"mode":"typed-fixed-ledger-stage-and-two-gates",
       "full_generation":False,"later_intake_included":True,"native_commands":0,
       "controller_source":P,"root_source_review":P,"independent_source_review":P,"root_input_review":P,
       "stage":s["name"],"stage_selection":s["selection"]["identity"],
       "stage_program":s["program"]["identity"],"mechanism_SOURCE":s["mechanism_SOURCE"],
       "input_binding":P,"input_DATA_adoption":P,"input_producer_SOURCE":source,
       "input_producer_SOURCE_adoption":adoption,
       "input_execution_contract":None if s["name"]=="batch" else P,
       "current_successful_input":P,
       "metadata_owner_binding":None,"metadata_owner_report":None,"metadata_owner_admission":None,
       "authority":authority,"input_transport":{"kind":"typed-ledger-gzip-Git-custody",
           "commit":"7"*40,"tree":"8"*40,"ref":"refs/heads/organization/physical-ledger-data-"+"9"*32,
           "catalog":P}}
    env={"GITHUB_REPOSITORY":C.SPEC["repository"],"GITHUB_REPOSITORY_ID":str(C.SPEC["repository_id"]),
         "GITHUB_ACTOR_ID":str(C.SPEC["actor_id"]),"GITHUB_RUN_ATTEMPT":"1","GITHUB_EVENT_NAME":"push",
         "GITHUB_REF":"refs/heads/main","GITHUB_SHA":current,"GITHUB_WORKFLOW_SHA":current,
         "GITHUB_WORKFLOW_REF":C.SPEC["repository"]+"/"+C.SPEC["workflow_path"]+"@refs/heads/main",
         "GITHUB_RUN_ID":"123"}
    event={"ref":"refs/heads/main","before":before["commit"],"after":current,"created":False,
        "deleted":False,"forced":False,"head_commit":{"id":current},
        "repository":{"id":C.SPEC["repository_id"],"full_name":C.SPEC["repository"]},
        "sender":{"id":C.SPEC["actor_id"]}}
    return c,env,event,now

def output_fixture(root):
    stage=copy.deepcopy(C.SPEC["stage"])
    report=dict(stage["report_requirements"],helper=stage["program"]["identity"],
                selection=stage["selection"]["identity"],source_base=stage["source_base"],
                source_target=stage["source_target"],after=P)
    pins={}
    for name in stage["output_files"]:
        if name=="terminal.json":continue
        body=S.encoded(report) if name==stage["report_output"] else FIXTURE
        (root/name).write_bytes(body);pins[name]=S.identity(body)
    terminal={"schema":stage["schema"]+".terminal","status":"SUCCESS","genuine_input_authenticated":True,
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0,
        "outputs":pins}
    (root/"terminal.json").write_bytes(S.encoded(terminal))
    return stage,report,terminal

class ContinuationTests(unittest.TestCase):
    def test01_exact_four_fixed_profiles(self):
        self.assertEqual(set(PLANS),{"batch","suffix","normalized","archive"})
        self.assertEqual([PLANS[k]["target"]["derived_files"] for k in
                         ("batch","suffix","normalized","archive")],[81545,82385,85681,88225])
        for plan in PLANS.values():S.stage_schema(plan["stage"])

    def test02_all_future_bindings_are_explicitly_null(self):
        for plan in PLANS.values():
            for key in ("current_Root_DATA","current_Root_INPUT","current_ownership",
                        "current_authority","current_candidate","global_native_acceptance"):
                self.assertIsNone(plan[key])
        self.assertIsNone(C.SPEC["authority"])

    def test03_unknown_stage_and_extra_output_refuse(self):
        s=copy.deepcopy(C.SPEC["stage"]);s["name"]="unknown"
        with self.assertRaises(ValueError):S.stage_schema(s)
        s=copy.deepcopy(C.SPEC["stage"]);s["output_files"]+=["wrong.json"]
        with self.assertRaises(ValueError):S.stage_schema(s)

    def test04_pin_bytes_require_an_integer(self):
        for value in (True,False,1.0,-1,201326593):
            with self.assertRaises(ValueError):S.pin(dict(P,bytes=value))

    def test05_pin_digest_and_field_domain_are_exact(self):
        for value in (dict(P,sha256="A"*64),dict(P,git_blob="z"*40),dict(P,other=1),None):
            with self.assertRaises(ValueError):S.pin(value)

    def test06_paths_refuse_traversal_absolute_and_git(self):
        for name in ("../file","/file","a//b","a/./b","a/.git/x","a\\b","a\nb"):
            with self.assertRaises(ValueError):S.relative(name)
        self.assertEqual(S.relative("proof/part-01.json"),"proof/part-01.json")

    def test07_whole_file_missing_or_wrong_size_refuses(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"x"
            with self.assertRaises(ValueError):S.whole_file(path,P)
            path.write_bytes(FIXTURE+b"x")
            with self.assertRaises(ValueError):S.whole_file(path,P)

    def test08_equal_length_corruption_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"x";path.write_bytes(b"x"*len(FIXTURE))
            with self.assertRaises(ValueError):S.whole_file(path,P)
            path.write_bytes(FIXTURE);self.assertEqual(S.whole_file(path,P),P)

    def test09_complete_owned_bundle_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);bundle=root/"bundle";bundle.mkdir();(bundle/"owned.json").write_bytes(FIXTURE)
            S.materialize(root/"stage",bundle,tiny_spec("bundle"),get_owned)
            self.assertEqual((root/"stage/owned.json").read_bytes(),FIXTURE)

    def test10_complete_owned_blob_delivery(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            S.materialize(root/"stage",root,tiny_spec(),get_owned)
            self.assertEqual(S.check_files(root/"stage",tiny_spec()),{"owned.json":P})

    def test11_complete_two_part_inverse(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);spec=tiny_spec("parts")
            S.materialize(root/"stage",root,spec,get_owned)
            self.assertEqual((root/"stage/owned.json").read_bytes(),FIXTURE)
            self.assertEqual(list((root/"stage-parts").iterdir()),[])

    def test12_noncontiguous_or_boolean_parts_refuse(self):
        for change in ({"offset":1},{"index":True},{"index":2}):
            spec=tiny_spec("parts");spec["stage_files"]["owned.json"]["parts"][0].update(change)
            with self.assertRaises(ValueError):S.delivery_domain(spec)

    def test13_complete_part_sum_and_whole_hash_are_required(self):
        spec=tiny_spec("parts");spec["stage_files"]["owned.json"]["parts"].pop()
        with self.assertRaises(ValueError):S.delivery_domain(spec)
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);spec=tiny_spec("parts")
            spec["stage_files"]["owned.json"]["identity"]=dict(P,sha256="0"*64)
            with self.assertRaises(ValueError):S.materialize(root/"stage",root,spec,get_owned)

    def test14_existing_destination_never_overwritten(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);out=root/"stage";out.mkdir();(out/"keep").write_bytes(FIXTURE)
            with self.assertRaises(ValueError):S.materialize(out,root,tiny_spec(),get_owned)
            self.assertEqual((out/"keep").read_bytes(),FIXTURE)

    def test15_extra_or_symlink_stage_leaf_refuses(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);out=root/"stage";S.materialize(out,root,tiny_spec(),get_owned)
            (out/"extra").write_bytes(b"x")
            with self.assertRaises(ValueError):S.check_files(out,tiny_spec())
            (out/"extra").unlink();(out/"link").symlink_to(out/"owned.json")
            with self.assertRaises(ValueError):S.check_files(out,tiny_spec())

    def test16_static_file_count_is_bounded(self):
        spec=tiny_spec();spec["stage_files"]={str(i)+".json":dict(spec["stage_files"]["owned.json"])
                                            for i in range(S.STATIC_FILES+1)}
        with self.assertRaises(ValueError):S.delivery_domain(spec)

    def test17_existing_request_and_response_budgets_remain(self):
        spec=tiny_spec();spec["limits"]["read_requests"]=5
        with self.assertRaises(ValueError):S.delivery_domain(spec)
        spec=tiny_spec();spec["limits"]["total_response_bytes"]=1
        with self.assertRaises(ValueError):S.delivery_domain(spec)
        self.assertEqual(C.LIMITS["read_requests"],600)
        self.assertEqual(C.LIMITS["total_response_bytes"],536870912)

    def test18_selected_bundle_copy_cannot_retarget(self):
        spec=tiny_spec("bundle");spec["bundle_files"]["owned.json"]=dict(P,sha256="0"*64)
        with self.assertRaises(ValueError):S.delivery_domain(spec)

    def test19_batch_command_selects_exact_selection_SHA(self):
        s=dict(PLANS["batch"]["stage"],bound_input_SHA256="a"*64)
        cmd=S.command(s,"restore",Path("/stage"),Path("/repo"),Path("/input"),Path("/out"))
        self.assertIn("--selection-sha256",cmd);self.assertNotIn("--producer-adoption",cmd)
        self.assertEqual(cmd[cmd.index("--selection-sha256")+1],s["selection"]["identity"]["sha256"])

    def test20_later_commands_require_source_and_contract(self):
        for name in ("suffix","normalized","archive"):
            s=dict(PLANS[name]["stage"],bound_input_SHA256="a"*64)
            cmd=S.command(s,"compose",Path("/stage"),Path("/repo"),Path("/input"),Path("/out"),Path("/restored/export"))
            self.assertIn("--producer-adoption",cmd);self.assertIn("--execution-contract",cmd)
            self.assertEqual(cmd[cmd.index("--data")+1],"/restored/export")

    def test21_restore_and_compose_input_domains_do_not_mix(self):
        s=dict(C.SPEC["stage"],bound_input_SHA256="a"*64)
        with self.assertRaises(ValueError):S.command(s,"restore",HERE,HERE,HERE,HERE,HERE)
        with self.assertRaises(ValueError):S.command(s,"compose",HERE,HERE,HERE,HERE)
        with self.assertRaises(ValueError):S.command(s,"run",HERE,HERE,HERE,HERE)

    def test22_complete_owned_case_receipts_keep_schemas(self):
        self.assertTrue(S.suite_result(case_row(),case_record()))
        self.assertTrue(S.suite_result(case_row("literal_A"),case_record("literal_A")))

    def test23_boolean_float_or_nonzero_case_counts_refuse(self):
        for v in (True,2.0,1):
            r=case_record();r["count"]=v
            with self.assertRaises(ValueError):S.suite_result(case_row(),r)
        r=case_record("literal_A");r["ran"]=2.0
        with self.assertRaises(ValueError):S.suite_result(case_row("literal_A"),r)

    def test24_missing_duplicate_skipped_or_foreign_case_refuses(self):
        for change in ({"methods":["A.test01","B.test01"]},{"methods":["A.test01"]},
                       {"skips":1},{"schema":"other"},{"native_commands":False}):
            r=case_record();r.update(change)
            with self.assertRaises(ValueError):S.suite_result(case_row(),r)

    def test25_complete_owned_nine_output_join(self):
        with tempfile.TemporaryDirectory() as tmp:
            s,r,t=output_fixture(Path(tmp))
            self.assertEqual(set(S.outputs(s,Path(tmp),r,t)),set(s["output_files"]))

    def test26_missing_or_extra_output_refuses(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);s,r,t=output_fixture(root);(root/"extra").write_bytes(b"extra")
            with self.assertRaises(ValueError):S.outputs(s,root,r,t)
            (root/"extra").unlink();(root/"tree-proof.json").unlink()
            with self.assertRaises(ValueError):S.outputs(s,root,r,t)

    def test27_native_or_incomplete_report_is_not_an_admission(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);s,r,t=output_fixture(root)
            t["native_commands"]=False
            with self.assertRaises(ValueError):S.outputs(s,root,r,t)
            t["native_commands"]=0;r["whole_manifest_inverse"]=False
            with self.assertRaises(ValueError):S.outputs(s,root,r,t)

    def test28_actual_manifest_bound_is_checked_before_candidate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);s,r,t=output_fixture(root)
            with mock.patch.object(S,"BLOB_CAP",len(FIXTURE)-1):
                with self.assertRaises(ValueError):S.outputs(s,root,r,t)
        self.assertEqual(S.BLOB_CAP,100663296)

    def test29_missing_DATA_or_input_contract_refuses(self):
        c,env,event,now=control_fixture();c["input_DATA_adoption"]=None
        with self.assertRaises(ValueError):S.input_control(c,C.SPEC)
        c,env,event,now=control_fixture()
        if C.SPEC["stage"]["name"]=="batch":c["input_execution_contract"]=P
        else:c["input_execution_contract"]=None
        with self.assertRaises(ValueError):S.input_control(c,C.SPEC)

    def test30_authority_cannot_select_a_different_predecessor(self):
        c,env,event,now=control_fixture();self.assertEqual(S.input_control(c,C.SPEC),C.SPEC["stage"])
        c["authority"]["input_ledger_DATA"]=dict(P,sha256="0"*64)
        with self.assertRaises(ValueError):S.input_control(c,C.SPEC)

    def test31_owned_control_requires_positive_exact_fences(self):
        c,env,event,now=control_fixture();self.assertEqual(C.current_scope(c,env,event,now)["run_id"],123)
        for value in (0,False,1.0):
            bad=copy.deepcopy(c);bad["authority"]["ownership_at_issue"]["fences"]["transport"]=value
            with self.assertRaises(Exception):C.current_scope(bad,env,event,now)

    def test32_expired_or_repeat_authority_refuses(self):
        c,env,event,now=control_fixture()
        with self.assertRaises(Exception):C.current_scope(c,env,event,now+dt.timedelta(hours=2))
        env["GITHUB_RUN_ATTEMPT"]="2"
        with self.assertRaises(Exception):C.current_scope(c,env,event,now)

    def test33_nonexact_or_forced_push_is_not_authorized(self):
        c,env,event,now=control_fixture();event["forced"]=True
        with self.assertRaises(Exception):C.current_scope(c,env,event,now)
        event["forced"]=False;env["GITHUB_WORKFLOW_SHA"]="0"*40
        with self.assertRaises(Exception):C.current_scope(c,env,event,now)

    def test34_existing_ref_or_main_write_is_never_selected(self):
        c,env,event,now=control_fixture()
        for key,value in (("custody_expected_old","1"*40),("main_updates",1),("validation_ref_updates",1),
                          ("existing_ref_rewrites",1),("custody_push_limit",2)):
            bad=copy.deepcopy(c);bad["authority"][key]=value
            with self.assertRaises(Exception):C.current_scope(bad,env,event,now)

    def test35_all_fixed_maps_fit_without_raising_caps(self):
        for plan in PLANS.values():
            spec={"stage_files":plan["stage_files"],"bundle_files":plan["core_files"],"limits":C.LIMITS}
            S.delivery_domain(spec)
            self.assertLessEqual(len(plan["core_files"])+4,44)
            commits={plan["baseline"]["commit"]}|{r["commit"] for r in plan["required_stage_commits"]}
            self.assertLessEqual(len(commits),15)
        self.assertEqual(C.LIMITS["publication_blob_bytes"],100663296)
        self.assertEqual(C.LIMITS["input_total_bytes"],805306368)

    def test36_prior_library_variants_and_final_obligations_are_literal(self):
        self.assertEqual(PLANS["batch"]["core_files"]["append_metadata_input.py"]["git_blob"],
                         "0ab675d1866a86b8438aa09bb9fd3612eaeb0ff7")
        for name in ("suffix","normalized","archive"):
            self.assertEqual(PLANS[name]["core_files"]["append_metadata_input.py"]["git_blob"],
                             "9cd091ce4a4c47e8302160b9466841fa2d31d48d")
        required=PLANS["archive"]["stage"]["report_requirements"]["required_final_gates"]
        for name in ("complete-Lean-compilation","official-kernel-replay","axiom-audits",
                     "registry-consistency","import-closure","published-main-inspection"):
            self.assertIn(name,required)
