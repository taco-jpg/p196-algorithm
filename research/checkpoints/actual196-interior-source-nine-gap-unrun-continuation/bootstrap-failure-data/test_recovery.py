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

EXPECTED_PROGRAM = json.loads(r'''{"bytes":36197,"sha256":"0885e276fcdf6b422747bb493683ba61ffca5402c8504429655a8627412bd0c7","git_blob":"64d7d3e97417eb251d2ca0d4014395ef658c0a7c"}''')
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
def archive(extra=None, count=6):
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
    check("6_memory_members",lambda:require(len(m.inspect_zip_structure(archive())[0])==6))
    check("5_members_rejected",lambda:rejects(lambda:m.inspect_zip_structure(archive(count=5))))
    check("7_members_rejected",lambda:rejects(lambda:m.inspect_zip_structure(archive(count=7))))
    check("duplicate_member_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("file_0.json",b"{}",stat.S_IFREG|0o644)]))))
    check("symlink_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("link",b"target",stat.S_IFLNK|0o777)],count=5))))
    check("traversal_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("../bad",b"x",stat.S_IFREG|0o644)],count=5))))
    check("special_file_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("fifo",b"",stat.S_IFIFO|0o644)],count=5))))
    check("large_member_rejected",lambda:rejects(lambda:m.inspect_zip_structure(
          archive([("large",b"x"*(m.MAX_MEMBER+1),stat.S_IFREG|0o644)],count=5))))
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
    check("zero_network_process_attempts",lambda:require(attempts==[]))
    fixture_members = {r["path"]: ("fixture_" + str(i)).encode() for i,r in enumerate(m.EXPECTED_BOOTSTRAP_FILES)}
    fixture_rows = [dict(r, pin=identity(fixture_members[r["path"]])) for r in m.EXPECTED_BOOTSTRAP_FILES]
    fixture_boot = {"status":"FAILED_BOOTSTRAP_NO_NATIVE","native_started":False,
                    "error_type":"HTTPError","error":"HTTP Error 404: Not Found",
                    "started_monotonic_ns":100,"started_unix_ns":1000,"ended_unix_ns":3000,
                    "downloads":[{"url":"https://raw.githubusercontent.com/"+m.REPO+"/"+m.SELECTION["head"]+"/"+r["repository_path"],
                                  "bytes":r["pin"]["bytes"],"sha256":r["pin"]["sha256"],"elapsed_ns":1}
                                 for r in fixture_rows]}
    def fixture(boot=None):
        return dict(fixture_members, **{"control/BOOTSTRAP.json":raw(fixture_boot if boot is None else boot)})
    with mock.patch.object(m,"EXPECTED_BOOTSTRAP_FILES",fixture_rows):
        check("exact_six_bootstrap_zero_native",lambda:require(
            m.validate_bootstrap_failure(fixture())["native_invocations"]==0))
        check("unknown_monotonic_elapsed_retained",lambda:require(
            m.validate_bootstrap_failure(fixture())["bootstrap_actual_elapsed_ns"] is None))
        check("only_three_filtered_public_files",lambda:require(
            len(m.prepare_public(fixture(),[],b"")[0])==3))
        check("whole_bootstrap_bytes_literal",lambda:require(
            m.prepare_public(fixture(),[],b"")[0]["control/BOOTSTRAP.json"]==raw(fixture_boot)))
        for field,value in (("status","BOOTSTRAP_EXACT_FILES_READY"),("native_started",True),
                            ("error_type","ValueError"),("error","HTTP Error 503: Unavailable"),
                            ("elapsed_ns",1),("started_monotonic_ns",None),("ended_unix_ns",0)):
            changed=dict(fixture_boot);changed[field]=value
            check("bootstrap_reject_"+field,lambda changed=changed:rejects(
                lambda:m.validate_bootstrap_failure(fixture(changed))))
        changed=dict(fixture_boot);changed["downloads"]=fixture_boot["downloads"][::-1]
        check("bootstrap_wrong_download_order",lambda:rejects(lambda:m.validate_bootstrap_failure(fixture(changed))))
        changed=fixture();changed["LEAN_VERIFICATION.json"]=b"{}"
        check("bootstrap_extra_native_receipt",lambda:rejects(lambda:m.validate_bootstrap_failure(changed)))
        changed=fixture();changed[fixture_rows[0]["path"]]+=b"x"
        check("bootstrap_changed_original_input",lambda:rejects(lambda:m.validate_bootstrap_failure(changed)))
    check("zero_network_process_attempts_after_bootstrap_cases",lambda:require(attempts==[]))
finally:
    for p in reversed(patches): p.stop()
result={"schema":"p196-original532299-offline-recovery-tests-v1",
        "status":"PASS_OFFLINE_DATA_TESTS_NOT_AUTHORIZATION" if all(c["passed"] for c in checks) else "FAIL",
        "program":EXPECTED_PROGRAM,"passed":sum(c["passed"] for c in checks),
        "failed":sum(not c["passed"] for c in checks),"checks":checks,
        "real_network_or_process_attempts":attempts,"native_invocations":0,"provider_invocations":0}
print("P196_ORIGINAL532299_OFFLINE_TESTS "+json.dumps(result,separators=(",",":")),flush=True)
sys.exit(0 if result["failed"]==0 else 1)
