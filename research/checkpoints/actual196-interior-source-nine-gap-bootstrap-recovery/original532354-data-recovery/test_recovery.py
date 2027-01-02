"""Offline negative/positive DATA-recovery tests; synthetic inputs, no network or processes."""
import base64
import hashlib
import importlib.util
import io
import json
import os
import pathlib
import socket
import stat
import subprocess
import sys
import urllib.request
import warnings
import zipfile
from unittest import mock

EXPECTED_PROGRAM = json.loads(r'''{"bytes":38288,"sha256":"fad362eda6219d57c7bec6cd7f464c69abe655e8e83bee7b54bb066e7e84d804","git_blob":"f2c5214f92eae969b865e2be740a2611b3cf0ce1"}''')
def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
program = pathlib.Path(sys.argv[1])
assert identity(program.read_bytes()) == EXPECTED_PROGRAM
spec = importlib.util.spec_from_file_location("fixed_original_recovery", program)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
checks, attempts = [], []
def blocked(*_args, **_kwargs):
    attempts.append("FORBIDDEN_NETWORK_OR_PROCESS")
    raise AssertionError("FORBIDDEN_NETWORK_OR_PROCESS")
def check(name, action):
    try:
        action()
        checks.append({"name":name,"passed":True})
    except BaseException as error:
        checks.append({"name":name,"passed":False,"error_type":type(error).__name__})
def require(value):
    assert value
def rejects(action):
    try:
        action()
    except (m.Rejected, ValueError, TypeError, UnicodeError, json.JSONDecodeError, zipfile.BadZipFile):
        return
    raise AssertionError("EXPECTED_REJECTION")
def raw(obj):
    return json.dumps(obj,separators=(",",":"),ensure_ascii=False).encode()
def sanitize(obj, allow=False):
    return m.sanitize_json(raw(obj),allow_exact_continuation=allow)
def receipt(extra=None):
    result={"unrun_continuation":dict(m.EXPECTED_CONTINUATION)}
    if extra: result.update(extra)
    return result
def archive(extra=None, count=31):
    b=io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(b,"w",compression=zipfile.ZIP_STORED) as z:
            for i in range(count):
                z.writestr("file_"+str(i)+".json",b"{}")
            if extra:
                for name,data,mode in extra:
                    zi=zipfile.ZipInfo(name)
                    zi.create_system=3
                    zi.external_attr=mode<<16
                    z.writestr(zi,data)
    return b.getvalue()
patches=[
    mock.patch.object(urllib.request.OpenerDirector,"open",blocked),
    mock.patch.object(urllib.request,"urlopen",blocked),
    mock.patch.object(socket,"create_connection",blocked),
    mock.patch.object(subprocess,"Popen",blocked),
    mock.patch.object(os,"system",blocked),
    mock.patch.object(os,"execv",blocked),
    mock.patch.object(os,"execve",blocked)
]
for p in patches: p.start()
try:
    check("program_exact_pin",lambda:require(identity(program.read_bytes())==EXPECTED_PROGRAM))
    check("exact_receipt_prose_allowed",lambda:require(sanitize(receipt(),True)[3][0]["path"]==
                                                       ["unrun_continuation","authorization"]))
    check("same_prose_wrong_path_rejected",lambda:rejects(lambda:sanitize({"authorization":m.BENIGN_AUTHORIZATION})))
    changed=receipt();changed["unrun_continuation"]["authorization"]+=" "
    check("changed_prose_rejected",lambda:rejects(lambda:sanitize(changed,True)))
    changed=receipt();changed["unrun_continuation"]["original_run"]=1
    check("changed_continuation_rejected",lambda:rejects(lambda:sanitize(changed,True)))
    check("nested_prose_rejected",lambda:rejects(lambda:sanitize({"x":receipt()},True)))
    check("receipt_exception_opt_in_required",lambda:rejects(lambda:sanitize(receipt())))
    check("second_authorization_rejected",lambda:rejects(lambda:sanitize(receipt({"x":{"authorization":m.BENIGN_AUTHORIZATION}}),True)))
    for key in sorted(m.SECRET_KEYS):
        check("nonempty_secret_"+key,lambda key=key:rejects(lambda:sanitize({key:"fictional_value_12345"})))
    for i,value in enumerate((None,False,"","[REDACTED]")):
        check("empty_secret_allowed_"+str(i),lambda value=value:require(sanitize({"token":value})[0]["token"]==value))
    check("duplicate_key_rejected",lambda:rejects(lambda:m.sanitize_json(b'{"x":1,"x":2}')))
    check("trailing_json_rejected",lambda:rejects(lambda:m.sanitize_json(b'{"x":1} false')))
    check("nonfinite_json_rejected",lambda:rejects(lambda:m.sanitize_json(b'{"x":NaN}')))
    check("invalid_utf8_rejected",lambda:rejects(lambda:m.sanitize_json(b'{"x":"\xff"}')))
    unsigned="https://example.test/path?plain=1"
    check("unsigned_url_literal",lambda:require(sanitize({"url":unsigned})[1]==raw({"url":unsigned})))
    for key in ("sig","signature","token","access_token","jwt","X-Amz-Credential","X-Goog-Signature"):
        value="https://example.test/path?"+key+"=SYNTHETIC#plain=1"
        check("signed_redaction_"+key,lambda value=value:require(
            json.loads(sanitize({"url":value})[1])["url"]=="https://example.test/path"))
    value="https://example.test/path#token=SYNTHETIC"
    check("fragment_redaction",lambda:require(sanitize({"url":value})[2][0]["removed_components"]==["fragment"]))
    spaced=b'{  "keep" : [1, true], "url" : "https://example.test/p?sig=SYNTHETIC", "last": 7 }\n'
    check("only_exact_url_token_changes",lambda:require(m.sanitize_json(spaced)[1]==
          b'{  "keep" : [1, true], "url" : "https://example.test/p", "last": 7 }\n'))
    unicode_raw=raw({"keep":"\u00e9","url":"https://example.test/p?sig=SYNTHETIC"})
    check("unicode_byte_and_character_spans",lambda:require(
          m.sanitize_json(unicode_raw)[2][0]["original_json_byte_span"][0]>
          m.sanitize_json(unicode_raw)[2][0]["original_json_character_span"][0]))
    check("userinfo_rejected",lambda:rejects(lambda:sanitize({"url":"https://user:fixture@example.test/p"})))
    check("embedded_signed_url_rejected",lambda:rejects(lambda:sanitize({"log":"text https://example.test/p?sig=SYNTHETIC"})))
    check("bearer_header_rejected",lambda:rejects(lambda:m.reject_credentials(b"Authorization: Bearer SYNTHETIC")))
    fake=("ghp_"+"X"*25).encode()
    check("credential_prefix_rejected",lambda:rejects(lambda:m.reject_credentials(fake)))
    check("runtime_token_rejected",lambda:rejects(lambda:m.reject_credentials(b"private-test-value",b"private-test-value")))
    check("original_authorization_prose_not_secret_pattern",lambda:m.reject_credentials(m.BENIGN_AUTHORIZATION.encode()))
    for path in ("../bad","a/../b","a//b","/absolute","a\\b","C:/file","a/./b","./a","a%2fb"):
        check("unsafe_path_"+path,lambda path=path:rejects(lambda:m.safe_member_name(path)))
    check("safe_exact_path",lambda:require(m.safe_member_name("control/ACTIVATION_CONSUMED.json")==
                                          "control/ACTIVATION_CONSUMED.json"))
    check("31_memory_members",lambda:require(len(m.inspect_zip_structure(archive())[0])==31))
    check("30_members_bounded",lambda:require(len(m.inspect_zip_structure(archive(count=30))[0])==30))
    check("32_members_bounded",lambda:require(len(m.inspect_zip_structure(archive(count=32))[0])==32))
    check("zero_members_rejected",lambda:rejects(lambda:m.inspect_zip_structure(archive(count=0))))
    check("65_members_rejected",lambda:rejects(lambda:m.inspect_zip_structure(archive(count=65))))
    check("duplicate_member_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("file_0.json",b"{}",stat.S_IFREG|0o644)]))))
    check("symlink_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("link",b"target",stat.S_IFLNK|0o777)],count=30))))
    check("traversal_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("../bad",b"x",stat.S_IFREG|0o644)],count=30))))
    check("special_file_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("fifo",b"",stat.S_IFIFO|0o644)],count=30))))
    check("large_member_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("large",b"x"*(m.MAX_MEMBER+1),stat.S_IFREG|0o644)],count=30))))
    check("exact_seconds",lambda:require(m.seconds(75553244617)=="75.553244617"))
    check("negative_ns_rejected",lambda:rejects(lambda:m.seconds(-1)))
    check("float_ns_rejected",lambda:rejects(lambda:m.seconds(1.0)))
    check("boolean_ns_rejected",lambda:rejects(lambda:m.seconds(True)))
    run={"id":m.SELECTION["run"],"head_sha":m.SELECTION["head"],"run_attempt":1,
         "status":"completed","conclusion":"failure","repository":{"id":1417407400,"full_name":m.REPO}}
    job={"id":m.SELECTION["job"],"run_id":m.SELECTION["run"],"status":"completed","conclusion":"failure"}
    art={"id":m.SELECTION["artifact_id"],"name":m.SELECTION["artifact_name"],
         "size_in_bytes":m.SELECTION["archive_bytes"],"digest":"sha256:"+m.SELECTION["archive_sha256"],
         "expired":False,"workflow_run":{"id":m.SELECTION["run"],"head_sha":m.SELECTION["head"],
                                        "repository_id":1417407400}}
    check("exact_original_metadata",lambda:m.validate_original_metadata(run,job,art))
    for field,value in (("id",1),("size_in_bytes",1),("digest","sha256:"+"0"*64),("expired",True)):
        changed=dict(art);changed[field]=value
        check("bad_artifact_"+field,lambda changed=changed:rejects(lambda:m.validate_original_metadata(run,job,changed)))
    wrong=dict(run);wrong["head_sha"]="0"*40
    check("wrong_original_head",lambda:rejects(lambda:m.validate_original_metadata(wrong,job,art)))
    fixture={"schema":"p196-manager-first-pair-source-seven-derived-native-result-v1",
        "github":{"GITHUB_REPOSITORY":m.REPO,"GITHUB_RUN_ID":str(m.SELECTION["run"]),
                  "GITHUB_RUN_ATTEMPT":"1","GITHUB_SHA":m.SELECTION["head"]},
        "target_order":[x["module"] for x in m.TARGETS],
        "modules":[{"module":x["module"]} for x in m.TARGETS],"stages":[],
        "status":"SYNTHETIC_UNKNOWN_OUTCOME","accepted_modules":[]}
    check("unknown_outcome_is_observed_not_promoted",lambda:require(
        m.validate_original_receipt(fixture,{})["new_mathematical_admissions"]==0))
    changed=dict(fixture);changed["accepted_modules"]=[m.TARGETS[0]["module"]]
    check("reported_acceptance_is_data_not_admission",lambda:require(
        m.validate_original_receipt(changed,{})["new_mathematical_admissions"]==0))
    bad=dict(fixture);bad["github"]=dict(fixture["github"]);bad["github"]["GITHUB_SHA"]="0"*40
    check("receipt_wrong_head_rejected",lambda:rejects(lambda:m.validate_original_receipt(bad,{})))
    bad=dict(fixture);bad["target_order"]=list(reversed(fixture["target_order"]))
    check("receipt_wrong_order_rejected",lambda:rejects(lambda:m.validate_original_receipt(bad,{})))
    log=b"synthetic compiler error\\n"
    label="01_"+m.TARGETS[0]["module"]+"_compile"
    stage={"label":label,"kind":"compile","role":"leaf","started":True,
        "status":"FAILED_ACTUAL_STAGE","returncode":1,
        "log":{"path":"logs/"+label+".log","bytes":len(log),"sha256":m.pin(log)["sha256"]}}
    observed=dict(fixture);observed["stages"]=[stage]
    members={"logs/"+label+".log":log,"resources/"+label+".json":raw(stage)}
    check("complete_failed_stage_is_retained",lambda:require(
        m.validate_original_receipt(observed,members)["original_stages"][0]["returncode"]==1))
    altered=dict(members);altered["logs/"+label+".log"]+=b"x"
    check("altered_original_log_rejected",lambda:rejects(lambda:m.validate_original_receipt(observed,altered)))
    altered=dict(members);altered["resources/"+label+".json"]=raw({})
    check("altered_resource_record_rejected",lambda:rejects(lambda:m.validate_original_receipt(observed,altered)))
    wrongSource={"source/"+m.TARGETS[0]["module"]+".lean":b"not the selected source"}
    check("wrong_selected_source_rejected",lambda:rejects(lambda:m.validate_original_receipt(fixture,wrongSource)))
    check("zero_network_process_attempts",lambda:require(attempts==[]))
finally:
    for p in reversed(patches): p.stop()
result={"schema":"p196-original532354-offline-recovery-tests-v1",
        "status":"PASS_OFFLINE_DATA_TESTS_NOT_AUTHORIZATION" if all(c["passed"] for c in checks) else "FAIL",
        "program":EXPECTED_PROGRAM,"passed":sum(c["passed"] for c in checks),
        "failed":sum(not c["passed"] for c in checks),"checks":checks,
        "real_network_or_process_attempts":attempts,"native_invocations":0,"provider_invocations":0}
print("P196_ORIGINAL532354_OFFLINE_TESTS "+json.dumps(result,separators=(",",":")),flush=True)
sys.exit(0 if result["failed"]==0 else 1)
