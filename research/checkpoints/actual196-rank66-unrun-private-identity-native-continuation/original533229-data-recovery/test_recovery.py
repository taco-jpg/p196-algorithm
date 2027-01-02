"""Offline original-evidence validation controls; no actual artifact or native process."""
import copy
from contextlib import redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import socket
import sys
import tempfile
import time
import urllib.request
import zipfile
from unittest.mock import patch

program = Path(sys.argv[1]).resolve()
spec = importlib.util.spec_from_file_location("fixed_data_reader", program)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
checks, attempted = [], []
def check(name, ok):
    checks.append({"name": name, "pass": bool(ok)})
    if not ok:
        raise AssertionError(name)
def denied(name, fn):
    try:
        fn()
    except m.Rejected:
        check(name, True)
    else:
        check(name, False)
def blocked(*args, **kwargs):
    attempted.append("BLOCKED_EXTERNAL_IO")
    raise AssertionError("offline suite attempted real I/O")
def raw(value):
    return (json.dumps(value, separators=(",", ":")) + "\n").encode()

with patch.object(urllib.request.OpenerDirector, "open", blocked), patch.object(socket, "create_connection", blocked):
    check("one fixed original selection", len(m.RECOVERY_SELECTION["artifacts"]) == 1)
    check("current original artifact", m.SELECTION["artifact_id"] == 18475941108)
    check("archive exact bytes and files", m.SELECTION["archive_bytes"] == 597143 and
          m.SELECTION["original_files"] == 28)
    check("original null stage preserves unknown cause",
          m.RECOVERY_SELECTION["known_first_failed_stage"] is None and
          m.RECOVERY_SELECTION["known_public_status"]=="FAILED_CONTROL_OR_BOUNDED_NATIVE_ATTEMPT")
    check("native-free DATA resource bounds",
          (m.CPU_SECONDS,m.WALL_SECONDS,m.MAX_MEMBER,m.MAX_ARCHIVE_RAW,m.MAX_PUBLIC_RAW,m.MAX_WIRE)==
          (60,125,16777216,16777216,25165824,41943040))
    check("total bootstrap-inclusive DATA wall bound",m.TOTAL_DATA_WALL_SECONDS==145)
    check("one fresh exact acquisition without retries",
          m.RECOVERY_SELECTION["data_selection"]["known_prior_acquisitions_for_this_artifact"]==0 and
          m.RECOVERY_SELECTION["data_selection"]["maximum_original_archive_acquisitions"]==1 and
          m.RECOVERY_SELECTION["data_selection"]["maximum_cumulative_original_archive_acquisitions_after_success"]==1 and
          m.RECOVERY_SELECTION["data_selection"]["automatic_retry"] is False and
          m.RECOVERY_SELECTION["data_selection"]["old_data_claim_reuse"] is False)
    check("seven exact original resource paths",len(m.ORIGINAL_RESOURCE_LOG_PATHS)==7)
    check("closed reserve stays separate",
          m.RECOVERY_SELECTION["accounting"]["closed_prior_scope_unmeasured_reserve_ns"]==120000000000)
    check("original measured and sampled distinction",
          m.RECOVERY_SELECTION["accounting"]["prior_attempt_charge_ns"]==444530165504 and
          m.RECOVERY_SELECTION["accounting"]["current_reported_charge_ns"]==17718258769 and
          m.RECOVERY_SELECTION["accounting"]["measured_cumulative_charge_ns"]==462248424273 and
          m.RECOVERY_SELECTION["accounting"]["arithmetic_remaining_ns"]==287751575727 and
          m.RECOVERY_SELECTION["accounting"]["sampled_remaining_ns"]==287751548857)
    check("no native guard",m.RECOVERY_SELECTION["native_execution"]==0)
    denied("duplicate JSON", lambda: m.parse_json(b'{"a":1,"a":2}'))
    denied("NaN JSON", lambda: m.parse_json(b'{"a":NaN}'))
    for value in ("../x", "/absolute", "a/../b", "a\\b", "a\x00b"):
        denied("unsafe path:" + repr(value), lambda value=value: m.safe_member_name(value))
    original = b'{"epoch":1798856787351289123,"url":"https://x.blob.core.windows.net/p?sig=abc&se=xyz"}\n'
    _, public, changes, exceptions, _ = m.sanitize_json(original, allow_exact_continuation=False)
    check("one signed span", len(changes)==1 and exceptions==[])
    check("big integer bytes preserved", b"1798856787351289123" in public)
    check("only query removed", public==b'{"epoch":1798856787351289123,"url":"https://x.blob.core.windows.net/p"}\n')
    denied("authorization prose stays rejected", lambda:m.sanitize_json(
        raw({"authorization":m.BENIGN_AUTHORIZATION}),allow_exact_continuation=False))
    denied("nested secret rejected",lambda:m.sanitize_json(raw({"x":{"token":"not-public"}})))
    denied("runtime secret rejected",lambda:m.reject_credentials(b"value=SYNTHETIC_RUNTIME_TOKEN",b"SYNTHETIC_RUNTIME_TOKEN"))
    denied("signed log rejected",lambda:m.reject_credentials(b"https://x.blob.core.windows.net/p?sig=abc"))

    def metadata(sel):
        return (
            {"id":sel["run"],"head_sha":sel["head"],"run_attempt":1,"status":"completed",
             "conclusion":sel["conclusion"],"path":sel["workflow_path"],"workflow_id":sel["workflow_id"],
             "repository":{"id":1417407400,"full_name":m.REPO}},
            {"id":sel["job"],"run_id":sel["run"],"status":"completed","conclusion":sel["conclusion"]},
            {"id":sel["artifact_id"],"name":sel["artifact_name"],"size_in_bytes":sel["archive_bytes"],
             "digest":"sha256:"+sel["archive_sha256"],"expired":False,
             "workflow_run":{"id":sel["run"],"head_sha":sel["head"],"repository_id":1417407400}})
    triple=metadata(m.SELECTION)
    m.validate_original_metadata(*triple)
    check("exact original metadata positive",True)
    for index,field,value in ((0,"head_sha","0"*40),(0,"run_attempt",2),(0,"status","in_progress"),
                              (0,"conclusion","success"),(1,"run_id",1),(1,"conclusion","cancelled"),
                              (2,"id",1),(2,"expired",True),(2,"size_in_bytes",1),(2,"digest",None)):
        changed=copy.deepcopy(triple);changed[index][field]=value
        denied("metadata reject "+str(index)+field,lambda changed=changed:m.validate_original_metadata(*changed))
    def archive(entries):
        out=io.BytesIO()
        with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_STORED) as z:
            for name,data,mode in entries:
                info=zipfile.ZipInfo(name);info.external_attr=mode<<16
                z.writestr(info,data)
        return out.getvalue()
    good=archive([("a.json",b"{}\n",0o100644)])
    members,inventory,size=m.inspect_zip_structure(good)
    check("ZIP exact member triple",members["a.json"]==b"{}\n" and inventory[0]["git_blob"]==m.pin(b"{}\n")["git_blob"] and size==3)
    denied("ZIP traversal",lambda:m.inspect_zip_structure(archive([("../x",b"x",0o100644)])))
    denied("ZIP symlink",lambda:m.inspect_zip_structure(archive([("x",b"target",0o120777)])))
    denied("ZIP special device",lambda:m.inspect_zip_structure(archive([("x",b"",0o020600)])))
    denied("ZIP entries bounded",lambda:m.inspect_zip_structure(archive([(str(i)+".txt",b"",0o100644) for i in range(257)])))



    saved=(copy.deepcopy(m.FIXED_MEMBER_PINS),copy.deepcopy(m.ORIGINAL_PREPARED_INPUTS),
           copy.deepcopy(m.ORIGINAL_TARGETS),copy.deepcopy(m.ORIGINAL_CONTROL_INPUTS),
           copy.deepcopy(m.RECOVERY_SELECTION))
    def indexed(current):
        return [{"path":path,**m.pin(data)} for path,data in sorted(current.items())]
    def refresh_index(current):
        current["p196-root95-evidence/FILE_INDEX.json"]=raw({
            path[len("p196-root95-evidence/"):]:m.pin(data) for path,data in current.items()
            if path.startswith("p196-root95-evidence/") and path!="p196-root95-evidence/FILE_INDEX.json"})
        return indexed(current)
    result_path="p196-zero-four-k2-control/RESULT.json"
    state_path="p196-root95-evidence/STATE.json"
    def fixture():
        members={}
        key=m.SELECTION["key"]
        prepared={path:(raw({"fixture":path}) if path.endswith(".json") else
                        ("synthetic "+path+"\n").encode()) for path in saved[1]}
        targets=copy.deepcopy(saved[2])
        for target in targets:
            target["source"]=m.pin(prepared[target["source_path"]])
            target["audit"]=m.pin(prepared[target["audit_path"]])
        m.ORIGINAL_TARGETS=targets
        prepared["MANIFEST.json"]=raw({"targets":targets,"providers":[{} for _ in range(5)]})
        prepared["PLAN.json"]=raw({"schema":"p196-existing-accepted-input-transports-v1"})
        prepared["FRESH_SCOPE.json"]=raw(m.ORIGINAL_SCOPE)
        m.ORIGINAL_PREPARED_INPUTS={path:m.pin(data) for path,data in prepared.items()}
        for path,data in prepared.items():
            members["p196-zero-four-k2-control/"+path]=data
        role_data={"HOSTED_RUNNER.py":b"synthetic immutable supervisor\n",
                   "run_exact.py":prepared["run_exact.py"],
                   "WORKFLOW.yml":b"synthetic immutable native workflow\n",
                   "MANIFEST.json":prepared["MANIFEST.json"]}
        m.FIXED_MEMBER_PINS[key]={path:m.pin(data) for path,data in role_data.items()}
        for role,paths in m.FIXED_MEMBER_PATHS[key].items():
            for path in paths:members[path]=role_data[role]
        controls={path:raw({"synthetic_original_control":path}) for path in saved[3]}
        m.ORIGINAL_CONTROL_INPUTS={path:m.pin(data) for path,data in controls.items()}
        for path,data in controls.items():
            members["p196-zero-four-k2-control/"+path]=data
        members["p196-zero-four-k2-control/BOOTSTRAP.json"]=raw({
            "head":m.SELECTION["head"],"run":str(m.SELECTION["run"]),"attempt":"1",
            "status":"BOOTSTRAP_EXACT_FILES_READY","native_started":False,"downloads":[],
            "started_unix_ns":1798856787351289123})
        result={"schema":"p196-rank66-unrun-private-identities-native-result-v1",
                "head":m.SELECTION["head"],"run":str(m.SELECTION["run"]),"attempt":"1",
                "status":"FAILED_CONTROL_OR_BOUNDED_NATIVE_ATTEMPT","native_engine_started":False,
                "accepted_modules":[],"provider_compile":0,"provider_replay":0,
                "current_runner_charge_ns":17718258769,"current_runner_charge_seconds":"17.718258769",
                "prior_attempt_charge_ns":444530165504,
                "fresh_scope_measured_charge_ns":462248424273,
                "fresh_scope_budget_usage_ns":462248424273,
                "original_unrun_evidence_pin":m.ORIGINAL_PREPARED_INPUTS["ALL_THREE_UNRUN_CONTINUATION.json"],
                "repair_two_unrun_evidence_pin":m.ORIGINAL_PREPARED_INPUTS["RANK_REPAIR_TWO_UNRUN.json"],
                "two_rank_remaining_scope_pin":m.ORIGINAL_PREPARED_INPUTS["TWO_RANK_REMAINING_SCOPE.json"],
                "prior_native_accounting_pin":m.ORIGINAL_PREPARED_INPUTS["PRIOR_NATIVE_ACCOUNTING.json"],
                "rank66_unrun_evidence_pin":m.ORIGINAL_PREPARED_INPUTS["RANK66_UNRUN_CONTINUATION.json"],
                "original_twelve_consumed_records_preserved":True,
                "original_source_claims_preserved":True,"original_joint_continuation_preserved":True,
                "new_source_claims":1,"new_rank66_unrun_continuations":1,
                "new_two_unrun_continuations":0,"original_rank16_selected_again":False,
                "fresh_scope_cap_ns":750000000000,"fresh_scope":m.ORIGINAL_SCOPE,
                "remaining_ns":287751548857,
                "closed_prior_scope_pin":m.ORIGINAL_PREPARED_INPUTS["CLOSED_PRIOR_SCOPE.json"],
                "closed_prior_scope_measured_charge_ns":575305896158,
                "closed_prior_scope_unmeasured_reserve_ns":120000000000,
                "prior_scope_budget_transfer_ns":0,"prior_scope_refund_ns":0,"prior_scope_reset":False,
                "refund":False,"reset":False,
                "error_type":"ExampleError","error":"SYNTHETIC_ONLY_NOT_ORIGINAL_DIAGNOSIS",
                "traceback":"synthetic original trace; no actual cause is assumed\n"}
        members[result_path]=raw(result)
        count=m.SELECTION["original_files"]-len(members)
        check("coherent no-state fixture room",count==4)
        for i in range(count):
            members["p196-zero-four-k2-control/metadata-padding/"+str(i)+".txt"]=b"synthetic exact DATA\n"
        return members,indexed(members),result
    members,inventory,result=fixture()
    key=m.SELECTION["key"]
    outputs,facts=m.prepare_public_current(members,inventory,b"")
    check("exact28 original member fixture",len(members)==28)
    check("unknown original cause is not guessed",facts["original_error_type"]=="ExampleError")
    check("no-state is not a NOT_RUN claim",
          facts["original_engine_state"] is None and facts["all_selected_targets_unrun"] is None and
          facts["total_original_stage_records"] is None and
          all(x["exact_unrun_record"] is None for x in facts["original_target_observations"]))
    check("observed engine false comes only from receipt",facts["original_engine_started"] is False)
    check("original full RESULT and traceback literal",outputs[key+"/files/"+result_path]==members[result_path])
    check("all28 original text bytes literal",
          all(outputs[key+"/files/"+p]==body for p,body in members.items()))
    check("no native admission",facts["execution_by_recovery"]==0 and facts["new_mathematical_admissions"]==0)
    priority=m.compact_original_failure_public(members,None,b"")
    check("RESULT and BOOTSTRAP priority",set(priority)=={
        key+"/files/"+result_path,key+"/files/p196-zero-four-k2-control/BOOTSTRAP.json"})
    check("priority bytes are exact subset",all(outputs[p]==v for p,v in priority.items()))
    bad=copy.deepcopy(members)
    bad["p196-zero-four-k2-control/HOSTED_RUNNER.py"]+=b"changed"
    diagnostic_priority=m.compact_original_failure_public(bad,None,b"")
    check("RESULT survives later fixed-role failure",diagnostic_priority[key+"/files/"+result_path]==members[result_path])
    denied("full fixed-role guard still rejects",lambda:m.prepare_public_current(bad,indexed(bad),b""))

    for field,value in (
        ("head","0"*40),("run","1"),("attempt","2"),("status","ALL_SELECTED_TARGETS_PASS"),
        ("accepted_modules",[m.ORIGINAL_TARGETS[0]["module"]]),("native_engine_started","false"),
        ("current_runner_charge_ns",1),("current_runner_charge_seconds","0"),
        ("prior_attempt_charge_ns",0),("fresh_scope_measured_charge_ns",0),
        ("fresh_scope_budget_usage_ns",0),("fresh_scope_cap_ns",1000000000000),
        ("remaining_ns",287751575727),("fresh_scope",{}),
        ("original_twelve_consumed_records_preserved",False),("original_source_claims_preserved",False),
        ("original_joint_continuation_preserved",False),("new_source_claims",2),
        ("new_rank66_unrun_continuations",0),("new_two_unrun_continuations",1),
        ("original_rank16_selected_again",True),
        ("original_unrun_evidence_pin",{}),("repair_two_unrun_evidence_pin",{}),
        ("two_rank_remaining_scope_pin",{}),("prior_native_accounting_pin",{}),
        ("rank66_unrun_evidence_pin",{}),("closed_prior_scope_pin",{}),
        ("closed_prior_scope_measured_charge_ns",0),("closed_prior_scope_unmeasured_reserve_ns",0),
        ("prior_scope_budget_transfer_ns",1),("prior_scope_refund_ns",1),("prior_scope_reset",True),
        ("refund",True),("reset",True),("provider_compile",1),("provider_replay",1),
        ("error_type",None),("error",{}),("traceback",[]),
        ("stage_observation",[]),("stage_observation",{"first_failed_stage":{"gate":"compile"}})):
        bad=copy.deepcopy(members);bad[result_path]=raw({**result,field:value})
        denied("original RESULT rejects "+field,lambda bad=bad:m.prepare_public_current(bad,indexed(bad),b""))
    for role,paths in m.FIXED_MEMBER_PATHS[key].items():
        bad=copy.deepcopy(members);bad[paths[0]]+=b"changed"
        denied("mandatory role bytes "+role,lambda bad=bad:m.validate_original_failure(bad))
        bad=copy.deepcopy(members);bad["wrong-root/"+role]=bad.pop(paths[0])
        denied("mandatory role path "+role,lambda bad=bad:m.validate_original_failure(bad))
        bad=copy.deepcopy(members);bad["extra/"+role]=bad[paths[0]]
        denied("unreviewed duplicate basename "+role,lambda bad=bad:m.validate_original_failure(bad))
    for relative in m.ORIGINAL_PREPARED_INPUTS:
        bad=copy.deepcopy(members);bad["p196-zero-four-k2-control/"+relative]+=b"changed"
        denied("each prepared input "+relative,lambda bad=bad:m.validate_original_failure(bad))
    for relative in m.ORIGINAL_CONTROL_INPUTS:
        bad=copy.deepcopy(members);bad["p196-zero-four-k2-control/"+relative]+=b"changed"
        denied("actual activation/review "+relative,lambda bad=bad:m.validate_original_failure(bad))

    optional_fixture=copy.deepcopy(members)
    for role,paths in m.OPTIONAL_FIXED_MEMBER_PATHS[key].items():
        for path in paths:
            padding=next(p for p in optional_fixture if "metadata-padding/" in p)
            optional_fixture.pop(padding)
            optional_fixture[path]=members[m.FIXED_MEMBER_PATHS[key][role][0]]
    optional_outputs,optional_facts=m.prepare_public_current(optional_fixture,indexed(optional_fixture),b"")
    check("only two exact optional engine copies allowed",len(optional_fixture)==28 and
          all(x["valid"] for x in optional_facts["fixed_original_roles"]) and
          optional_facts["original_engine_state"] is None)
    bad=copy.deepcopy(optional_fixture);bad["p196-root95-evidence/run_exact.py"]+=b"changed"
    denied("optional engine pin unchanged",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(optional_fixture);bad.pop("p196-zero-four-k2-control/run_exact.py")
    denied("optional copy cannot replace mandatory role",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(members)
    bad["p196-root95-evidence/targets/Undeclared/source.lean.txt"]=b"synthetic\n"
    denied("target path cannot create missing STATE",lambda:m.validate_original_failure(bad))

    # Hypothetical entered-engine branches are offline only and do not infer the actual stage.
    entered=copy.deepcopy(optional_fixture)
    for kind in ("stdout","stderr"):
        entered["p196-zero-four-k2-control/engine."+kind+".log"]=b"synthetic engine output\n" if kind=="stdout" else b""
    entered_result={**result,"native_engine_started":True}
    entered[result_path]=raw(entered_result)
    seen=m.validate_original_failure(entered)
    check("engine entry without state stays unknown",seen["original_engine_started"] and
          seen["total_original_stage_records"] is None)
    state={"schema":"p196-root95-ci-durable-state-v1","head":m.SELECTION["head"],
           "run_id":str(m.SELECTION["run"]),"attempt":"1","status":"SETUP_OR_CONTROL_FAILED",
           "accepted_provider_builds":0,"accepted_provider_replays":0,
           "targets":[{"module":t["module"],"accepted":False,"status":"NOT_RUN"} for t in m.ORIGINAL_TARGETS]}
    entered[state_path]=raw(state);refresh_index(entered)
    seen=m.validate_original_failure(entered)
    check("actual exact NOT_RUN only when original STATE supplied",
          seen["all_selected_targets_unrun"] is True and seen["total_original_stage_records"]==0)
    denied("hypothetical larger fixture cannot bypass exact28 guard",
           lambda:m.prepare_public_current(entered,indexed(entered),b""))
    bad=copy.deepcopy(entered);bad["p196-root95-evidence/FILE_INDEX.json"]=raw({})
    denied("complete original index mismatch",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(entered);bad[result_path]=raw(result)
    denied("STATE with false engine flag",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(entered);st=copy.deepcopy(state);st["targets"].reverse();bad[state_path]=raw(st);refresh_index(bad)
    denied("STATE exact target order",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(entered);st=copy.deepcopy(state);st["accepted_provider_replays"]=1;bad[state_path]=raw(st);refresh_index(bad)
    denied("STATE provider replay rejected",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(entered)
    target_path="p196-root95-evidence/targets/"+m.ORIGINAL_TARGETS[0]["module"].rsplit(".",1)[-1]+"/compile.stdout.log"
    bad[target_path]=b"synthetic unexpected stage\n";refresh_index(bad)
    denied("NOT_RUN with true target path rejected",lambda:m.validate_original_failure(bad))
    bad=copy.deepcopy(members);boot=m.parse_json(bad["p196-zero-four-k2-control/BOOTSTRAP.json"])
    boot["head"]="0"*40;bad["p196-zero-four-k2-control/BOOTSTRAP.json"]=raw(boot)
    denied("BOOTSTRAP original head",lambda:m.validate_original_failure(bad))

    outer={"bytes":m.SELECTION["archive_bytes"],"sha256":m.SELECTION["archive_sha256"],"git_blob":"f"*40}
    diagnostic=m.parse_json(m.build_member_diagnostic(members,inventory,outer,b""))
    check("original28 diagnostic before validation",diagnostic["file_count"]==28 and not diagnostic["member_contents_exported"])
    denied("diagnostic wrong outer digest",lambda:m.build_member_diagnostic(members,inventory,{**outer,"sha256":"0"*64},b""))
    wrong_index=copy.deepcopy(inventory);wrong_index[0]["sha256"]="0"*64
    denied("diagnostic complete member identity",lambda:m.build_member_diagnostic(members,wrong_index,outer,b""))
    bad=copy.deepcopy(members);p=next(p for p in bad if "metadata-padding/" in p);bad[p]=b"SYNTHETIC_RUNTIME_TOKEN"
    denied("plaintext runtime token still rejected",lambda:m.prepare_public_current(bad,indexed(bad),b"SYNTHETIC_RUNTIME_TOKEN"))
    bad=copy.deepcopy(members);p=next(p for p in bad if "metadata-padding/" in p)
    bad[p[:-4]+".json"]=raw({"authorization":"not-public"});del bad[p]
    denied("JSON credential key still rejected",lambda:m.prepare_public_current(bad,indexed(bad),b""))
    bad=copy.deepcopy(members);p=next(p for p in bad if "metadata-padding/" in p);bad[p]=b"\xff\n"
    try:m.prepare_public_current(bad,indexed(bad),b"")
    except UnicodeDecodeError:check("text strict UTF8",True)
    else:check("text strict UTF8",False)

    encoded_probe=b"aKiA"+b"a1b2C3d4E5f6G7h8"
    raw_probe=m.base64.b64decode(encoded_probe,validate=True)
    m.reject_credentials(raw_probe)
    denied("legacy base64 representation still rejected",lambda:m.reject_credentials(encoded_probe+b"\n"))
    binary_fixture=copy.deepcopy(members);p=next(p for p in binary_fixture if "metadata-padding/" in p)
    binary_path=p[:-4]+".olean";del binary_fixture[p];binary_fixture[binary_path]=raw_probe
    exported,binary_facts=m.prepare_public_current(binary_fixture,indexed(binary_fixture),b"")
    carrier=exported[key+"/binary-carriers/"+binary_path+".hex.txt"]
    check("hex unchanged binary roundtrip",carrier==raw_probe.hex().encode("ascii")+b"\n" and
          bytes.fromhex(carrier[:-1].decode("ascii"))==raw_probe)
    check("hex not native acceptance",m.parse_json(exported[key+"/ORIGINAL_BINARY_CARRIERS.json"])["native_acceptance_by_recovery"] is False)
    denied("binary literal credential rejected",lambda:m.reject_credentials(b"ghp_"+b"A"*24))
    resource_path=next(iter(m.ORIGINAL_RESOURCE_LOG_PATHS))
    resource_raw=raw({"schema":"p196-scoped-child-accounting-v1","event":"start","stage":m.ORIGINAL_RESOURCE_LOG_PATHS[resource_path]})
    resource_members={resource_path:resource_raw};refresh_index(resource_members)
    check("exact allowed JSONL original index",m.validate_original_resource_log(resource_path,resource_raw,resource_members,b"")==m.pin(resource_raw))
    denied("unreviewed JSONL rejected",lambda:m.validate_original_resource_log("runtime/other.jsonl",resource_raw,resource_members,b""))
    denied("JSONL pin mismatch rejected",lambda:m.validate_original_resource_log(resource_path,resource_raw+b"{}",resource_members,b""))
    for name,payload in (("size",b" "*16385),("samples",b"{}\n"*35),("nonobject",b"[]\n"),
                         ("wrongstage",raw({"schema":"p196-scoped-child-accounting-v1","event":"start","stage":"wrong"})),
                         ("token",b'{"value":"SYNTHETIC_RUNTIME_TOKEN"}\n')):
        rm={resource_path:payload};refresh_index(rm)
        denied("JSONL "+name,lambda rm=rm,payload=payload:m.validate_original_resource_log(resource_path,payload,rm,b"SYNTHETIC_RUNTIME_TOKEN"))
    with tempfile.TemporaryDirectory() as td:
        root=Path(td);usage={"bytes":0,"wire":0}
        with redirect_stdout(io.StringIO()) as wire:
            m.write_public(root/"priority",priority,b"",usage)
        events=[json.loads(line.split(" ",1)[1]) for line in wire.getvalue().splitlines()]
        selected_chunks=[e for e in events if e["event"]=="CHUNK" and e["path"]==key+"/files/"+result_path]
        restored=b"".join(m.base64.b64decode(e["base64"],validate=True) for e in selected_chunks)
        check("bounded public RESULT full literal error/traceback",restored==members[result_path])
        check("wire bound covers exact emitted bytes",usage["wire"]==len(wire.getvalue()) and usage["bytes"]==sum(map(len,priority.values())))
        denied("public bytes bound",lambda:m.write_public(root/"over",{"x":b"x"},b"",{"bytes":m.MAX_PUBLIC_RAW,"wire":0}))
        denied("wire bytes bound",lambda:m.write_public(root/"overwire",{"x":b"x"},b"",{"bytes":0,"wire":m.MAX_WIRE}))
    m.FIXED_MEMBER_PINS,m.ORIGINAL_PREPARED_INPUTS,m.ORIGINAL_TARGETS,m.ORIGINAL_CONTROL_INPUTS,m.RECOVERY_SELECTION=saved
    m.SELECTION=m.RECOVERY_SELECTION["artifacts"][0]

    with tempfile.TemporaryDirectory() as td:
        head,parent="a"*40,"b"*40
        event={"after":head,"before":parent,"ref":"refs/heads/main","deleted":False,"forced":False,
               "repository":{"full_name":m.REPO,"id":1417407400},"sender":m.OWNER}
        event_path=Path(td)/"event.json";event_path.write_bytes(raw(event))
        workflow=b"synthetic immutable DATA workflow\n"
        review={"schema":"p196-original533229-control-failure-data-control-review-v1","result":"PASS",
                "program_pin":m.pin(program.read_bytes()),"workflow_pin":m.pin(workflow),
                "selection":m.RECOVERY_SELECTION,"native_authorization":False}
        review_raw=raw(review)
        now=int(time.time()*1000)
        activation={"schema":"p196-original533229-control-failure-data-activation-v1","enabled":True,
                    "mode":"DATA_ONLY","selection":m.RECOVERY_SELECTION,"owner":m.OWNER,
                    "native_invocations":0,"provider_invocations":0,"source_claim_mutations":0,
                    "original_job_log_refetches":0,"program_pin":review["program_pin"],
                    "workflow_pin":review["workflow_pin"],"issued_at_ms":now-1000,"expires_at_ms":now+60000,
                    "expected_parent":parent,"independent_review":{"commit":"c"*40,"commit_path":"review.json","pin":m.pin(review_raw)}}
        class Fake:
            def __init__(self,mutate=None):
                self.activation=copy.deepcopy(activation);self.used=False;self.extra=False;self.calls=[];self.claim_status="CONSUMED_FOR_ONE_DATA_RECOVERY"
                if mutate: mutate(self)
            def file_at(self,path,revision,maximum=m.MAX_API):
                self.calls.append(("FILE",path,revision))
                if path==m.ACTIVATION_PATH:return raw(self.activation)
                if path==m.WORKFLOW_PATH:return workflow
                if path=="review.json":return review_raw
                if path==m.CLAIM_PATH:
                    return raw({"schema":"p196-original533229-control-failure-data-claim-v1",
                      "status":self.claim_status,"activation":m.pin(raw(self.activation)),
                      "selection":m.RECOVERY_SELECTION,"program_pin":review["program_pin"],"workflow_pin":review["workflow_pin"],
                      "native_source_claim":False,"automatic_retry":False,"refund":False})
                raise AssertionError(path)
            def api(self,path,maximum=m.MAX_API):
                self.calls.append(("GET",path))
                if path.startswith("/actions/runs/"):
                    return {"head_sha":head,"run_attempt":1,"event":"push","path":m.WORKFLOW_PATH,
                      "actor":m.OWNER,"triggering_actor":m.OWNER,"repository":{"id":1417407400}}
                if path=="/commits/"+head:
                    names=[m.WORKFLOW_PATH,m.ACTIVATION_PATH,m.CLAIM_PATH]+(["extra.json"] if self.extra else [])
                    return {"parents":[{"sha":parent}],"files":[{"filename":p,"status":"added"} for p in names]}
                if path.startswith("/commits?"):return [{"sha":"d"*40}] if self.used else []
                raise AssertionError(path)
        env={"GITHUB_REPOSITORY":m.REPO,"GITHUB_REF_NAME":"main","GITHUB_RUN_ATTEMPT":"1",
             "GITHUB_EVENT_NAME":"push","GITHUB_ACTOR":"sodium-qed","GITHUB_TRIGGERING_ACTOR":"sodium-qed",
             "GITHUB_SHA":head,"GITHUB_EVENT_PATH":str(event_path),"GITHUB_RUN_ID":"999999"}
        with patch.dict(os.environ,env,clear=False):
            result=m.validate_owner_guard(Fake(),program)
            check("complete owner positive",result["mode"]=="DATA_ONLY")
            denied("owner disabled claim template",lambda:m.validate_owner_guard(Fake(lambda f:setattr(f,"claim_status","DISABLED_TEMPLATE")),program))
            denied("owner consumed claim",lambda:m.validate_owner_guard(Fake(lambda f:setattr(f,"used",True)),program))
            denied("owner extra activation path",lambda:m.validate_owner_guard(Fake(lambda f:setattr(f,"extra",True)),program))
            denied("owner native authorization",lambda:m.validate_owner_guard(Fake(lambda f:f.activation.update(native_invocations=1)),program))
            denied("owner original log refetch",lambda:m.validate_owner_guard(Fake(lambda f:f.activation.update(original_job_log_refetches=1)),program))
            denied("owner expiry",lambda:m.validate_owner_guard(Fake(lambda f:f.activation.update(expires_at_ms=now-1)),program))
    check("zero real I/O attempts",attempted==[])

failed=sum(not c["pass"] for c in checks)
print(json.dumps({"schema":"p196-original533229-evidence-recovery-offline-tests-v1",
                  "status":"PASS" if not failed else "FAIL","passed":len(checks)-failed,"failed":failed,
                  "checks":checks,"real_network_attempts":attempted,"native":0,"provider":0,
                  "original_artifact_downloads":0,"source_claim_mutations":0},separators=(",",":")))
raise SystemExit(1 if failed else 0)
