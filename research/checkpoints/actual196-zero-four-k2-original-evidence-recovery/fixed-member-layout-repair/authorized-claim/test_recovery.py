"""Offline negative controls only; no original artifact, process or network request."""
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
    check("two fixed selections", len(m.RECOVERY_SELECTION["artifacts"]) == 2)
    check("native fixed identity", m.RECOVERY_SELECTION["artifacts"][0]["artifact_id"] == 18444350516)
    check("data fixed identity", m.RECOVERY_SELECTION["artifacts"][1]["artifact_id"] == 18443905627)
    check("fixed byte aggregate", sum(x["archive_bytes"] for x in m.RECOVERY_SELECTION["artifacts"]) == 6117541)
    check("fixed files aggregate", sum(x["original_files"] for x in m.RECOVERY_SELECTION["artifacts"]) == 82)
    check("unchanged bounded CPU and wall", m.CPU_SECONDS == 60 and m.WALL_SECONDS == 180)
    check("no native guard", m.RECOVERY_SELECTION["native_execution"] == 0)
    denied("duplicate JSON", lambda: m.parse_json(b'{"a":1,"a":2}'))
    denied("NaN JSON", lambda: m.parse_json(b'{"a":NaN}'))
    for value in ("../x", "/absolute", "a/../b", "a\\b", "a\x00b"):
        denied("unsafe path:" + repr(value), lambda value=value: m.safe_member_name(value))
    original = b'{"epoch":1798856787351289123,"url":"https://x.blob.core.windows.net/p?sig=abc&se=xyz"}\n'
    _, public, changes, exceptions, _ = m.sanitize_json(original, allow_exact_continuation=False)
    check("one signed span", len(changes) == 1 and exceptions == [])
    check("big integer bytes preserved", b"1798856787351289123" in public)
    check("only query removed", public == b'{"epoch":1798856787351289123,"url":"https://x.blob.core.windows.net/p"}\n')
    denied("authorization prose stays rejected", lambda: m.sanitize_json(
        raw({"authorization": m.BENIGN_AUTHORIZATION}), allow_exact_continuation=False))
    denied("nested secret rejected", lambda: m.sanitize_json(raw({"x": {"token": "not-public"}})))
    denied("runtime secret rejected", lambda: m.reject_credentials(b"value=SYNTHETIC_RUNTIME_TOKEN", b"SYNTHETIC_RUNTIME_TOKEN"))
    denied("signed log rejected", lambda: m.reject_credentials(b"https://x.blob.core.windows.net/p?sig=abc"))

    def metadata(sel):
        return (
            {"id": sel["run"], "head_sha": sel["head"], "run_attempt": 1,
             "status": "completed", "conclusion": sel["conclusion"],
             "repository": {"id": 1417407400, "full_name": m.REPO}},
            {"id": sel["job"], "run_id": sel["run"], "status": "completed", "conclusion": sel["conclusion"]},
            {"id": sel["artifact_id"], "name": sel["artifact_name"],
             "size_in_bytes": sel["archive_bytes"], "digest": "sha256:" + sel["archive_sha256"],
             "expired": False, "workflow_run": {"id": sel["run"], "head_sha": sel["head"], "repository_id": 1417407400}})
    for sel in m.RECOVERY_SELECTION["artifacts"]:
        m.SELECTION = sel
        triple = metadata(sel)
        m.validate_original_metadata(*triple)
        check(sel["key"] + " metadata positive", True)
        for index, field, value in ((0,"head_sha","0"*40),(0,"run_attempt",2),(0,"status","in_progress"),
                                   (1,"run_id",1),(1,"conclusion","cancelled"),
                                   (2,"id",1),(2,"expired",True),(2,"size_in_bytes",1),(2,"digest",None)):
            changed=copy.deepcopy(triple);changed[index][field]=value
            denied(sel["key"]+" metadata reject "+str(index)+field,
                   lambda changed=changed:m.validate_original_metadata(*changed))

    m.SELECTION=m.RECOVERY_SELECTION["artifacts"][0]
    def archive(entries):
        out=io.BytesIO()
        with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_STORED) as z:
            for name,data,mode in entries:
                info=zipfile.ZipInfo(name);info.external_attr=mode<<16
                z.writestr(info,data)
        return out.getvalue()
    good=archive([("a.json",b"{}\n",0o100644)])
    members, inventory, size=m.inspect_zip_structure(good)
    check("bounded ZIP exact identity", members["a.json"]==b"{}\n" and inventory[0]["git_blob"]==m.pin(b"{}\n")["git_blob"] and size==3)
    denied("ZIP traversal", lambda:m.inspect_zip_structure(archive([("../x",b"x",0o100644)])))
    denied("ZIP symlink", lambda:m.inspect_zip_structure(archive([("x",b"target",0o120777)])))
    denied("ZIP special device", lambda:m.inspect_zip_structure(archive([("x",b"",0o020600)])))

    fixed_original=copy.deepcopy(m.FIXED_MEMBER_PINS)
    def fixture(sel):
        key=sel["key"];members={}
        m.FIXED_MEMBER_PINS[key]={}
        for name in fixed_original[key]:
            content=("synthetic "+key+" "+name+"\n").encode()
            for path in m.FIXED_MEMBER_PATHS[key][name]:
                members[path]=content
            m.FIXED_MEMBER_PINS[key][name]=m.pin(content)
        if key=="native532444":
            state=raw({"status":"FAILED","targets":[]})
            members["p196-root95-evidence/STATE.json"]=state
            members["p196-zero-four-k2-control/engine.stdout.log"]=b"original synthetic stdout\n"
            members["p196-zero-four-k2-control/engine.stderr.log"]=b"synthetic compiler failure\n"
            result={"schema":"p196-zero-four-k2-bounded-native-result-v1",
                    "head":sel["head"],"run":str(sel["run"]),"attempt":"1",
                    "status":"FAILED_NATIVE_ATTEMPT","accepted_modules":[],
                    "current_runner_charge_ns":37483640344,"prior_measured_charge_ns":492462930320,
                    "unmeasured_bootstrap_reserve_ns":120000000000,"original_cap_ns":750000000000,
                    "measured_cumulative_charge_ns":529946570664,"budget_usage_including_reserve_ns":649946570664,
                    "engine_state_pin":m.pin(state),"native_engine_started":True,"engine_status":"FAILED"}
        else:
            stdout=raw({"status":"PASS","passed":91,"failed":0})
            members["test.stdout.log"]=stdout;members["test.stderr.log"]=b""
            members["profile/fixtures/not_exported.json"]=raw({"authorization":"fixture-only"})
            result={"schema":"p196-zero-four-k2-isolated-test-job-result-v1","head":sel["head"],
                    "run":str(sel["run"]),"attempt":"1","status":"PASS_DATA_ONLY",
                    "native":0,"provider_execution":0,"runtime_execution":0,"source_claim_creation":0,
                    "live_ref_mutation":0,"python_test_returncode":0,"stdout_pin":m.pin(stdout),
                    "stderr_pin":m.pin(b""),"data_elapsed_ns":8560808445}
        result_path=("p196-zero-four-k2-control/RESULT.json" if key=="native532444" else "RESULT.json")
        members[result_path]=raw(result)
        for index in range(sel["original_files"]-len(members)):
            members["metadata-padding/"+str(index)+".txt"]=b"synthetic bounded metadata\n"
        inventory=[{"path":p,**m.pin(r)} for p,r in sorted(members.items())]
        return members,inventory,result,result_path
    for sel in m.RECOVERY_SELECTION["artifacts"]:
        m.SELECTION=sel
        members,inventory,result,result_path=fixture(sel)
        output,facts=m.prepare_public_current(members,inventory,b"")
        check(sel["key"]+" exports original result",sel["key"]+"/files/"+result_path in output)
        check(sel["key"]+" never admits",facts["new_mathematical_admissions"]==0 and facts["execution_by_recovery"]==0)
        check(sel["key"]+" full original index",sel["key"]+"/ORIGINAL_MEMBER_INDEX.json" in output)
        check(sel["key"]+" no fixture leak",not any("not_exported" in p for p in output))
        bad=copy.deepcopy(members);bad[result_path]=raw({**result,"head":"1"*40})
        denied(sel["key"]+" result head mismatch",lambda bad=bad,inventory=inventory:m.prepare_public_current(bad,inventory,b""))
        bad=copy.deepcopy(members)
        first=next(iter(m.FIXED_MEMBER_PINS[sel["key"]]))
        bad[m.FIXED_MEMBER_PATHS[sel["key"]][first][0]]+=b"changed"
        denied(sel["key"]+" fixed code mismatch",lambda bad=bad,inventory=inventory:m.prepare_public_current(bad,inventory,b""))
        if sel["key"]=="native532444":
            for field,value in (("accepted_modules",["unverified"]),("current_runner_charge_ns",1),
                                ("unmeasured_bootstrap_reserve_ns",0),("measured_cumulative_charge_ns",1)):
                bad=copy.deepcopy(members);bad[result_path]=raw({**result,field:value})
                denied("native result reject "+field,lambda bad=bad,inventory=inventory:m.prepare_public_current(bad,inventory,b""))
            bad=copy.deepcopy(members);bad["p196-root95-evidence/STATE.json"]=raw({"changed":True})
            denied("native state pin mismatch",lambda:m.prepare_public_current(bad,inventory,b""))
        else:
            bad=copy.deepcopy(members);bad[result_path]=raw({**result,"native":1})
            denied("DATA native activity rejected",lambda:m.prepare_public_current(bad,inventory,b""))

        def indexed(current):
            return [{"path":p,**m.pin(r)} for p,r in sorted(current.items())]
        expected_outer={"bytes":sel["archive_bytes"],"sha256":sel["archive_sha256"],"git_blob":"f"*40}
        diagnostic=m.build_member_diagnostic(members,inventory,expected_outer,b"")
        diagnosed=m.parse_json(diagnostic)
        check(sel["key"]+" diagnostic preserves exact original count",
              diagnosed["file_count"]==sel["original_files"])
        check(sel["key"]+" diagnostic has no member payload",
              not diagnosed["member_contents_exported"] and
              not diagnosed["archive_members_executed"] and
              all(set(row)<= {"path","bytes","sha256","git_blob"} for row in diagnosed["files"]))
        check(sel["key"]+" fixed original paths all bound",
              all(row["valid"] for row in diagnosed["fixed_original_roles"]))
        check(sel["key"]+" diagnostic explicitly precedes validation",
              diagnosed["status"]=="AUTHENTICATED_ARCHIVE_FIXED_ROLE_VALIDATION_PENDING" and
              diagnosed["new_mathematical_admissions"]==0)
        leaf=next(iter(m.FIXED_MEMBER_PATHS[sel["key"]]))
        exact=m.FIXED_MEMBER_PATHS[sel["key"]][leaf][0]
        moved=copy.deepcopy(members)
        moved["unexpected-root/"+leaf]=moved.pop(exact)
        bad_diag=m.parse_json(m.build_member_diagnostic(moved,indexed(moved),expected_outer,b""))
        check(sel["key"]+" path mismatch remains safely diagnosable",
              any(not row["valid"] for row in bad_diag["fixed_original_roles"]))
        denied(sel["key"]+" correct pin wrong directory rejected",
               lambda moved=moved:m.prepare_public_current(moved,indexed(moved),b""))
        extra_copy=copy.deepcopy(members)
        extra_copy["extra-copy/"+leaf]=members[exact]
        denied(sel["key"]+" undeclared duplicate same basename rejected",
               lambda extra_copy=extra_copy:m.prepare_public_current(extra_copy,indexed(extra_copy),b""))
        missing=copy.deepcopy(members);missing.pop(exact)
        denied(sel["key"]+" mandatory exact role absent rejected",
               lambda missing=missing:m.prepare_public_current(missing,indexed(missing),b""))
        denied(sel["key"]+" diagnostic original archive SHA mismatch",
               lambda:m.build_member_diagnostic(members,inventory,{**expected_outer,"sha256":"0"*64},b""))
        bad_index=copy.deepcopy(inventory);bad_index[0]["sha256"]="0"*64
        denied(sel["key"]+" diagnostic member pin mismatch",
               lambda:m.build_member_diagnostic(members,bad_index,expected_outer,b""))
        poisoned=copy.deepcopy(members)
        padding=next(p for p in poisoned if p.startswith("metadata-padding/"))
        poisoned["metadata-padding/SYNTHETIC_RUNTIME_TOKEN.txt"]=poisoned.pop(padding)
        denied(sel["key"]+" diagnostic runtime secret in path rejected",
               lambda:m.build_member_diagnostic(poisoned,indexed(poisoned),expected_outer,b"SYNTHETIC_RUNTIME_TOKEN"))
        if sel["key"]=="native532444":
            engines=m.FIXED_MEMBER_PATHS[sel["key"]]["run_exact.py"]
            check("real-layout duplicate engine originals both mandatory",
                  engines==["p196-zero-four-k2-control/run_exact.py","p196-root95-evidence/run_exact.py"] and
                  members[engines[0]]==members[engines[1]])
            divergent=copy.deepcopy(members);divergent[engines[1]]+=b"changed"
            denied("second engine copy differing pin rejected",
                   lambda:m.prepare_public_current(divergent,indexed(divergent),b""))
    with tempfile.TemporaryDirectory() as output_temp:
        output_root=Path(output_temp)
        usage={"bytes":0,"wire":0}
        with redirect_stdout(io.StringIO()) as wire:
            m.write_public(output_root/"diagnostic",{"diagnostic.json":b"{}\n"},b"",usage)
            first_wire=usage["wire"]
            m.write_public(output_root/"complete",{"result.json":b"{}\n"},b"",usage)
        check("diagnostic and complete bytes share unchanged global cap",usage["bytes"]==6)
        check("diagnostic and complete wire shares unchanged global cap",
              usage["wire"]>first_wire and usage["wire"]==len(wire.getvalue()))
        denied("global public byte limit applies across exports",
               lambda:m.write_public(output_root/"over-byte",{"x":b"x"},b"",
                                     {"bytes":m.MAX_PUBLIC_RAW,"wire":0}))
        denied("global wire limit applies across exports",
               lambda:m.write_public(output_root/"over-wire",{"x":b"x"},b"",
                                     {"bytes":0,"wire":m.MAX_WIRE}))
        denied("diagnostic writer retains runtime secret rejection",
               lambda:m.write_public(output_root/"secret",{"x":b"SYNTHETIC_RUNTIME_TOKEN"},
                                     b"SYNTHETIC_RUNTIME_TOKEN",{"bytes":0,"wire":0}))
    m.FIXED_MEMBER_PINS=fixed_original

    with tempfile.TemporaryDirectory() as td:
        head,parent="a"*40,"b"*40
        event={"after":head,"before":parent,"ref":"refs/heads/main","deleted":False,"forced":False,
               "repository":{"full_name":m.REPO,"id":1417407400},"sender":m.OWNER}
        event_path=Path(td)/"event.json";event_path.write_bytes(raw(event))
        workflow=b"synthetic immutable DATA workflow\n"
        review={"schema":"p196-minimal532444-data532432-recovery-path-repair-control-review-v1","result":"PASS",
                "program_pin":m.pin(program.read_bytes()),"workflow_pin":m.pin(workflow),
                "selection":m.RECOVERY_SELECTION,"native_authorization":False}
        review_raw=raw(review)
        now=int(time.time()*1000)
        activation={"schema":"p196-minimal532444-data532432-recovery-path-repair-activation-v1","enabled":True,
                    "mode":"DATA_ONLY","selection":m.RECOVERY_SELECTION,"owner":m.OWNER,
                    "native_invocations":0,"provider_invocations":0,"source_claim_mutations":0,
                    "original_job_log_refetches":0,"program_pin":review["program_pin"],
                    "workflow_pin":review["workflow_pin"],"issued_at_ms":now-1000,"expires_at_ms":now+60000,
                    "expected_parent":parent,"independent_review":{"commit":"c"*40,"commit_path":"review.json","pin":m.pin(review_raw)}}
        class Fake:
            def __init__(self,mutate=None):
                self.activation=copy.deepcopy(activation);self.used=False;self.extra=False;self.calls=[]
                if mutate: mutate(self)
            def file_at(self,path,revision,maximum=m.MAX_API):
                self.calls.append(("FILE",path,revision))
                if path==m.ACTIVATION_PATH:return raw(self.activation)
                if path==m.WORKFLOW_PATH:return workflow
                if path=="review.json":return review_raw
                if path==m.CLAIM_PATH:
                    return raw({"schema":"p196-two-fixed-original-artifacts-path-repair-claim-v1",
                      "status":"CONSUMED_FOR_ONE_DATA_RECOVERY","activation":m.pin(raw(self.activation)),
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
            denied("owner consumed claim",lambda:m.validate_owner_guard(Fake(lambda f:setattr(f,"used",True)),program))
            denied("owner extra activation path",lambda:m.validate_owner_guard(Fake(lambda f:setattr(f,"extra",True)),program))
            denied("owner native authorization",lambda:m.validate_owner_guard(Fake(lambda f:f.activation.update(native_invocations=1)),program))
            denied("owner original log refetch",lambda:m.validate_owner_guard(Fake(lambda f:f.activation.update(original_job_log_refetches=1)),program))
            denied("owner expiry",lambda:m.validate_owner_guard(Fake(lambda f:f.activation.update(expires_at_ms=now-1)),program))
    check("zero real I/O attempts",attempted==[])

failed=sum(not c["pass"] for c in checks)
print(json.dumps({"schema":"p196-two-fixed-original-artifact-path-repair-offline-tests-v1",
                  "status":"PASS" if not failed else "FAIL","passed":len(checks)-failed,"failed":failed,
                  "checks":checks,"real_network_attempts":attempted,"native":0,"provider":0,
                  "original_artifact_downloads":0,"source_claim_mutations":0},separators=(",",":")))
raise SystemExit(1 if failed else 0)
