#!/usr/bin/env python3
"""Once-only custody of one fixed failed public reconciliation artifact. No payload execution or ref writes."""
from __future__ import annotations
import argparse, base64, codecs, datetime, hashlib, json, os, re, resource, signal, stat, time
from pathlib import Path
import urllib.error, urllib.parse, urllib.request
import zipfile, zlib
HERE=Path(__file__).resolve().parent
CONFIG_PIN={"bytes":13505,"sha256":"0ab0b768ee0f5e567b946add9d28c50d75b75b5de2185bbfbd517495f3b5a9e3","git_blob":"ed1ceaf09763bd7dd5bb08284e836ddaeb87e8a9"}
SCHEMA="p196.public-inspection-artifact-custody"
BLOCK=65536
CASE_NAMES=["test01_duplicate_json_and_nonfinite_refuse","test02_complete_current_source_and_control","test03_prior_requests_boolean_counts_and_native_refuse","test04_expired_or_oversized_grant_refuses","test05_exact_event_and_changed_actor","test06_retry_wrong_ref_and_forced_event_refuse","test07_exact_artifact_metadata_and_wrong_digest","test08_signed_storage_origin_and_credentials","test09_metadata_mock_and_consumption_before_dispatch","test10_failed_request_is_consumed_without_retry","test11_other_endpoints_and_ref_writes_refuse","test12_complete_mock_archive_and_no_storage_authorization","test13_wrong_archive_hash_retains_file_without_retry","test14_exact_same_job_case_domain_and_boolean_refusal","test15_complete_real_zip_census_and_all_reports","test16_explicit_directory_entries_are_read_and_hashed","test17_duplicate_member_refuses","test18_unsafe_names_links_and_unsupported_encoding_refuse","test19_corrupt_actual_member_crc_refuses","test20_wrong_selected_original_member_identity_refuses","test21_missing_members_and_clear_or_report_bounds_refuse","test22_complete_public_report_rows_and_phase_joins","test23_changed_runner_body_identity_refuses","test24_native_claim_or_missing_public_phase_refuses","test25_complete_binary_blob_post_and_readback","test26_wrong_ack_or_corrupt_or_boolean_readback_refuses","test27_exact_duplicate_blob_and_duplicate_path","test28_complete_ordered_archive_chunk_inverse","test29_wrong_whole_archive_inverse_refuses","test30_complete_detached_tree_commit_without_ref","test31_false_tree_or_wrong_commit_parent_refuses","test32_error_redaction_and_regular_source_immutability","test33_complete_single_gzip_identity_and_crc","test34_concatenated_trailing_truncated_or_bad_gzip_refuses","test35_decoded_wrong_hash_size_and_resource_cap_refuse","test36_utf8_parts_preserve_multibyte_boundaries_and_whole_inverse","test37_invalid_utf8_and_wrong_whole_text_identity_refuse","test38_original_phase_body_cannot_be_substituted","test39_original_stream_identity_and_cleanup_cannot_be_promoted","test40_unexpected_member_or_false_original_phase_count_refuses","test41_complete_reconciliation_reports_and_all_original_domains","test42_failed_derive_scope_cannot_be_promoted","test43_complete_derive_inventory_rejects_omission_or_substitution","test44_exact_original_command_and_forty_four_cases","test45_snapshot_bodies_and_original_manifest_remain_exact","test46_full_1696_member_census_keeps_payloads_archive_only","test47_exact_eighteen_chunk_inverse_and_resource_contract","test48_nonselected_payload_crc_and_unlisted_paths_refuse"]
API="https://api.github.com/repos/taco-jpg/p196-algorithm"
SUFFIXES=(".blob.core.windows.net",".actions.githubusercontent.com")
class Refuse(ValueError):pass
def need(ok,code):
    if not ok:raise Refuse(code)
def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def encoded(x):
    return (json.dumps(x,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False)+"\n").encode()
def parsed(raw):
    def pairs(items):
        out={}
        for k,v in items:
            need(k not in out,"DUPLICATE_JSON_KEY");out[k]=v
        return out
    def reject(_):raise Refuse("NONFINITE_JSON")
    return json.loads(raw.decode("utf-8"),object_pairs_hook=pairs,parse_constant=reject)
def regular(path,cap):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        before=os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and 0<=before.st_size<=cap,"BOUNDED_REGULAR_FILE")
        with os.fdopen(fd,"rb",closefd=False) as f:raw=f.read(cap+1)
        after=os.fstat(fd)
        need(len(raw)==before.st_size and len(raw)<=cap and
             (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns),"COMPLETE_UNCHANGED_FILE")
        return raw
    finally:os.close(fd)
def fresh(path,raw):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as out:out.write(raw);out.flush();os.fsync(out.fileno())
    need(regular(path,len(raw))==raw,"WHOLE_NEW_FILE_READBACK");return identity(raw)
def file_identity(path,size):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        a=os.fstat(fd)
        need(stat.S_ISREG(a.st_mode) and a.st_nlink==1 and a.st_size==size,"EXACT_ARCHIVE_FILE")
        h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(size).encode()+b"\0");n=0
        with os.fdopen(fd,"rb",closefd=False) as f:
            while True:
                b=f.read(BLOCK)
                if not b:break
                n+=len(b);need(n<=size,"ARCHIVE_SIZE_BOUND");h.update(b);g.update(b)
        z=os.fstat(fd)
        need(n==size and (a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns)==
             (z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns),"UNCHANGED_WHOLE_ARCHIVE")
        return {"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    finally:os.close(fd)
def timestamp(v):
    need(type(v) is str and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ",v),"CANONICAL_UTC_TIMESTAMP")
    return datetime.datetime.fromisoformat(v.replace("Z","+00:00")).timestamp()
def source_scope(raw,files):
    need(identity(raw)==CONFIG_PIN,"EXACT_CONFIG_SOURCE");c=parsed(raw)
    need(c["schema"]==SCHEMA+".configuration.v1" and c["requirements"]["ref_writes"]==0
         and c["requirements"]["native_acceptance"] is False,"FIXED_DATA_ONLY_CONFIG")
    need(set(files)=={"configuration.json","recover_public_inspection.py","test_public_inspection.py"},"EXACT_THREE_SOURCE_FILES")
    need(files["configuration.json"]==CONFIG_PIN,"CONFIG_MAP_JOIN");before={}
    for name,p in files.items():
        body=regular(HERE/name,131072);need(identity(body)==p,"WHOLE_SELECTED_SOURCE");before[name]=identity(body)
    return c,before
def control_scope(raw,pin,c,now):
    need(identity(raw)==pin,"WHOLE_ROOT_CONTROL");x=parsed(raw)
    need(x["schema"]==SCHEMA+".Root-INPUT.v1" and x["status"]=="ROOT_AUTHORIZED_SINGLE_DATA_ONLY_ACQUISITION"
         and x["original"]==c["original"] and x["current_owner"] is None and x["production_INPUT"] is None
         and x["native_acceptance"] is False,"ROOT_CONTROL_DATA_SCOPE")
    a=x["activation"]
    need(a["ref"]==c["activation_ref"] and a["workflow_path"]==c["workflow_path"]
         and a["workflow_name"]==c["workflow_name"] and a["job"]=="custody"
         and re.fullmatch(r"[0-9a-f]{40}",a["parent"]["commit"]) and re.fullmatch(r"[0-9a-f]{40}",a["parent"]["tree"])
         and type(a["actor_id"]) is str and re.fullmatch(r"[1-9][0-9]{0,19}",a["actor_id"])
         and type(a["actor"]) is str and re.fullmatch(r"[A-Za-z0-9-]{1,80}",a["actor"]),"EXACT_EXISTING_CI_SCOPE")
    if c["inspection"]["kind"]=="repository-reconciliation-failure":
        need(a["parent"]==c["activation_parent"],"EXACT_SELECTED_ACTIVATION_PARENT")
    g=x["acquisition"]
    for k in ("artifact_metadata_gets","original_ZIP_gets","signed_storage_gets"):
        need(type(g.get(k)) is int and g[k]==1,"ONE_ORIGINAL_REQUEST_OF_EACH_KIND")
    need(type(g.get("original_prior_requests")) is int and g["original_prior_requests"]==0
         and g["automatic_retry"] is False and g["native_execution"] is False,"NO_RETRY_OR_NATIVE")
    begin,end=timestamp(g["not_before"]),timestamp(g["expires"])
    need(begin<=now<end and 0<end-begin<=4*3600,"FINITE_CURRENT_GRANT")
    p=x["publication"]
    need(p["mode"]=="CREATE_DETACHED_CUSTODY_COMMIT_ONLY" and p["ref_writes"]==0
         and p["ordered_parents"]==[c["custody_parent"]],"DETACHED_ONLY_FIXED_PARENT")
    a=p["author"]
    need(set(a)=={"name","email","date"} and re.fullmatch(r"[A-Za-z0-9 ._-]{1,100}",a["name"])
         and re.fullmatch(r"[A-Za-z0-9._+-]{1,80}@[A-Za-z0-9.-]{1,100}",a["email"]),"SELECTED_CUSTODY_AUTHOR")
    timestamp(a["date"])
    need(type(p["message"]) is str and 1<=len(p["message"])<=1000 and p["message"].isascii()
         and "\0" not in p["message"] and str(c["original"]["artifact_id"]) in p["message"] and "DATA" in p["message"],"EXACT_DATA_MESSAGE")
    return x

def event_scope(x,c,env,event):
    a=x["activation"]
    need(env.get("GITHUB_EVENT_NAME")=="push" and env.get("GITHUB_RUN_ATTEMPT")=="1"
         and env.get("GITHUB_REF")==a["ref"] and env.get("GITHUB_JOB")==a["job"]
         and env.get("GITHUB_REPOSITORY")==c["repository"] and env.get("GITHUB_REPOSITORY_ID")==str(c["repository_id"])
         and env.get("GITHUB_REPOSITORY_OWNER_ID")==str(c["repository_owner_id"])
         and env.get("GITHUB_ACTOR")==a["actor"] and env.get("GITHUB_ACTOR_ID")==a["actor_id"]
         and env.get("GITHUB_WORKFLOW")==a["workflow_name"] and env.get("GITHUB_WORKFLOW_SHA")==env.get("GITHUB_SHA")
         and env.get("GITHUB_WORKFLOW_REF")==c["repository"]+"/"+a["workflow_path"]+"@"+a["ref"],"EXACT_CURRENT_WORKFLOW_EVENT")
    head,run=env.get("GITHUB_SHA"),env.get("GITHUB_RUN_ID")
    need(type(head) is str and re.fullmatch(r"[0-9a-f]{40}",head)
         and head not in (a["parent"]["commit"],c["original"]["head"])
         and type(run) is str and re.fullmatch(r"[1-9][0-9]{0,19}",run)
         and run!=str(c["original"]["run_id"]),"DISTINCT_CURRENT_FIRST_ATTEMPT")
    need(event.get("before")==a["parent"]["commit"] and event.get("after")==head and event.get("ref")==a["ref"]
         and event.get("forced") is False and event.get("deleted") is False and event.get("created") is False
         and event.get("repository",{}).get("full_name")==c["repository"]
         and event.get("repository",{}).get("id")==c["repository_id"]
         and event.get("sender",{}).get("id")==int(a["actor_id"]),"EXACT_PARENT_PUSH")
    return {"run_id":run,"attempt":"1","head":head,"job":a["job"]}
def cases_scope(raw,files,context):
    x=parsed(raw)
    need(x.get("schema")==SCHEMA+".owned-cases.v1" and x.get("status")=="PASS"
         and x.get("expected")==48 and x.get("run")==48 and x.get("failed")==0 and x.get("skipped")==0
         and x.get("original_endpoint_requests")==0 and x.get("native_execution") is False
         and x.get("source_files")==files and x.get("producer")==context,"SAME_JOB_48_CASES")
    need(all(type(x.get(k)) is int for k in ("expected","run","failed","skipped","original_endpoint_requests")),
         "INTEGER_OWNED_CASE_COUNTS")
    rows=x.get("cases")
    need(type(rows) is list and len(rows)==48 and all(type(r) is dict and set(r)=={"name","status"}
         and r["status"]=="PASS" and re.fullmatch(r"test[0-9]{2}_[a-z0-9_]+",r["name"]) for r in rows)
         and [r["name"] for r in rows]==CASE_NAMES,"EXACT_OWNED_CASE_DOMAIN")
    return identity(raw)
def artifact_scope(x,c):
    t=c["original"]
    need(type(x.get("id")) is int and x["id"]==t["artifact_id"] and x.get("name")==t["artifact_name"]
         and x.get("expired") is False and type(x.get("size_in_bytes")) is int and x["size_in_bytes"]==t["bytes"]
         and x.get("digest")=="sha256:"+t["sha256"] and x.get("workflow_run",{}).get("id")==t["run_id"]
         and x.get("workflow_run",{}).get("head_sha")==t["head"]
         and x.get("workflow_run",{}).get("repository_id")==c["repository_id"],"EXACT_ORIGINAL_ARTIFACT_METADATA")
def signed_url(v):
    need(type(v) is str and 0<len(v)<=16384 and not any(ord(ch)<33 for ch in v),"BOUNDED_SIGNED_URL")
    p=urllib.parse.urlsplit(v)
    need(p.scheme=="https" and p.port in (None,443) and not p.username and not p.password
         and not p.fragment and p.hostname and re.fullmatch(r"[a-z0-9.-]+",p.hostname)
         and any(p.hostname.endswith(s) and p.hostname!=s[1:] for s in SUFFIXES),"APPROVED_SIGNED_STORAGE_ORIGIN")
    return v
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):return None
class Network:
    def __init__(self,c,token,output,opener=None):
        need(type(token) is str and 20<=len(token)<=4096,"BOUNDED_CREDENTIAL")
        self.c,self.limits,self.token,self.output=c,c["limits"],token,Path(output)
        self.opener=opener or urllib.request.build_opener(NoRedirect())
        self.deadline=time.monotonic()+self.limits["wall_seconds"]
        self.used,self.counts,self.received,self.sent=set(),{},0,0
        self.last_post=0.0
    def journal(self,row):
        raw=encoded(row).replace(b"\n",b" ")+b"\n"
        fd=os.open(self.output/"network-journal.jsonl",os.O_WRONLY|os.O_APPEND|os.O_CREAT|os.O_NOFOLLOW,0o600)
        with os.fdopen(fd,"ab") as out:out.write(raw);out.flush();os.fsync(out.fileno())
    def remaining(self):
        n=self.deadline-time.monotonic();need(n>0,"FINITE_NETWORK_DEADLINE")
        return max(0.1,min(self.limits["request_seconds"],n))
    def once(self,kind,key,method,url,data=None,storage=False):
        l=self.limits
        need(kind in ("artifact_metadata","original_zip","storage","parent_commit","parent_tree",
                      "blob_posts","blob_gets","tree_posts","tree_gets","commit_posts","commit_gets"),"FINITE_REQUEST_KIND")
        need((kind,key) not in self.used and self.counts.get(kind,0)<l[kind]
             and sum(self.counts.values())<l["requests"],"ONCE_ONLY_REQUEST")
        t=self.c["original"];root=API+"/actions/artifacts/"+str(t["artifact_id"])
        if kind=="artifact_metadata":expected=("GET",root)
        elif kind=="original_zip":expected=("GET",root+"/zip")
        elif kind=="parent_commit":expected=("GET",API+"/git/commits/"+self.c["custody_parent"]["commit"])
        elif kind=="parent_tree":expected=("GET",API+"/git/trees/"+self.c["custody_parent"]["tree"])
        elif kind.endswith("_posts"):
            expected=("POST",API+"/git/"+{"blob_posts":"blobs","tree_posts":"trees","commit_posts":"commits"}[kind])
        elif kind.endswith("_gets"):
            need(re.fullmatch(r"[0-9a-f]{40}",key),"EXACT_GIT_GET_KEY")
            expected=("GET",API+"/git/"+{"blob_gets":"blobs","tree_gets":"trees","commit_gets":"commits"}[kind]+"/"+key)
        else:signed_url(url);expected=("GET",url)
        need((method,url)==expected and storage==(kind=="storage"),"EXACT_ENDPOINT_METHOD")
        need(data is None or type(data) is bytes and len(data)<=l["request_body_bytes"],"BOUNDED_REQUEST_BODY")
        self.used.add((kind,key));self.counts[kind]=self.counts.get(kind,0)+1
        self.sent+=len(data or b"");need(self.sent<=l["sent_bytes"],"TOTAL_SENT_BOUND")
        self.journal({"kind":kind,"key":key,"attempt":1,"consumed_before_dispatch":True,"sent":len(data or b"")})
        if method=="POST":
            gap=l["post_spacing_milliseconds"]/1000-(time.monotonic()-self.last_post)
            if gap>0:time.sleep(min(gap,self.remaining()))
            self.last_post=time.monotonic()
        headers={"Accept":"application/vnd.github+json","Accept-Encoding":"identity","User-Agent":"p196-public-inspection-custody-v1"}
        if not storage:headers.update({"Authorization":"Bearer "+self.token,"X-GitHub-Api-Version":"2022-11-28"})
        if data is not None:headers["Content-Type"]="application/json"
        request=urllib.request.Request(url,data=data,method=method,headers=headers)
        try:response=self.opener.open(request,timeout=self.remaining())
        except urllib.error.HTTPError as exc:response=exc
        need(response.headers.get("Content-Encoding","identity").lower() in ("","identity"),"NO_TRANSPARENT_RESPONSE_ENCODING")
        return response
    def read(self,response,cap):
        parts=[];n=0
        try:
            while True:
                self.remaining();b=response.read(min(BLOCK,cap-n+1))
                if not b:break
                n+=len(b);self.received+=len(b)
                need(n<=cap and self.received<=self.limits["received_bytes"],"BOUNDED_WHOLE_RESPONSE");parts.append(b)
            return b"".join(parts)
        finally:response.close()
    def json(self,kind,key,method,url,data=None,expected=200,cap=None):
        rawdata=None if data is None else json.dumps(data,separators=(",",":"),ensure_ascii=True,allow_nan=False).encode()
        r=self.once(kind,key,method,url,rawdata);status=r.code
        raw=self.read(r,cap or self.limits["metadata_bytes"]);need(status==expected,"EXACT_API_STATUS")
        return parsed(raw),raw
    def archive(self):
        t,l=self.c["original"],self.limits
        r=self.once("original_zip","original","GET",API+"/actions/artifacts/"+str(t["artifact_id"])+"/zip")
        status=r.code;location=r.headers.get("Location");self.read(r,l["error_bytes"])
        need(status==302,"SINGLE_ORIGINAL_REDIRECT");url=signed_url(location)
        r=self.once("storage","original","GET",url,storage=True)
        path=self.output/"original.zip";fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
        n=0;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(t["bytes"]).encode()+b"\0")
        try:
            need(r.code==200,"EXACT_STORAGE_STATUS")
            with os.fdopen(fd,"wb",closefd=False) as out:
                while True:
                    self.remaining();b=r.read(min(BLOCK,t["bytes"]-n+1))
                    if not b:break
                    n+=len(b);self.received+=len(b)
                    need(n<=t["bytes"] and self.received<=l["received_bytes"],"EXACT_ARCHIVE_STREAM_BOUND")
                    out.write(b);h.update(b);g.update(b)
                out.flush();os.fsync(out.fileno())
        finally:r.close();os.close(fd)
        p={"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
        need(n==t["bytes"] and p["sha256"]==t["sha256"],"WHOLE_ORIGINAL_ARCHIVE")
        need(file_identity(path,t["bytes"])==p,"COMPLETE_ARCHIVE_DISK_READBACK")
        return path,p

def tree_hash(rows):
    raw=b""
    for r in sorted(rows,key=lambda r:(r["path"]+("/" if r["type"]=="tree" else "")).encode()):
        need(re.fullmatch(r"[A-Za-z0-9._-]{1,120}",r["path"]) and r["mode"] in ("100644","100755","040000")
             and re.fullmatch(r"[0-9a-f]{40}",r["sha"]),"TYPED_FLAT_TREE_ENTRY")
        raw+=(r["mode"].lstrip("0")+" "+r["path"]).encode()+b"\0"+bytes.fromhex(r["sha"])
    return hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def preflight(n,control):
    p=n.c["custody_parent"]
    value,raw=n.json("parent_commit",p["commit"],"GET",API+"/git/commits/"+p["commit"])
    need(value.get("sha")==p["commit"] and value.get("tree",{}).get("sha")==p["tree"],"EXACT_CUSTODY_PARENT")
    fresh(n.output/"parent-commit.json",raw)
    value,raw=n.json("parent_tree",p["tree"],"GET",API+"/git/trees/"+p["tree"])
    need(value.get("sha")==p["tree"] and value.get("truncated") is False
         and tree_hash(value["tree"])==p["tree"],"COMPLETE_PARENT_ROOT")
    fresh(n.output/"parent-tree.json",raw)

def reconciliation_regular_name(name,c):
    if name in c["required_regular_members"]:return True
    if name.startswith(("before/","after/")):return True
    if re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+\.(started\.json|result\.json|stdout|stderr)",name):
        return any(name=="phases/"+label+"."+suffix for label in c["inspection"]["phase_labels"]
                   for suffix in ("started.json","result.json","stdout","stderr"))
    return re.fullmatch(
        r"derive/(selected-plan\.json|before-map\.json|after-map\.json|map-forward-inverse\.json|derivation\.json|public-validator\.json|exception\.txt|result\.json|trees/(baseline|inspected|target)\.ls-tree|inputs/(stale_rows|baseline_observations|relocations|prior_additions|extension-[0-9]{3})\.json|payloads/[0-9]{4}/(original\.bytes|prior\.bytes|current\.bytes|proof\.json))",
        name) is not None

def reconciliation_report_scope(selected,inventory,c,output):
    expected=c["inspection"];target=expected["target"]
    need(expected["kind"]=="repository-reconciliation-failure","EXACT_FAILED_RECONCILIATION_DOMAIN")
    by_path={r["path"]:r["identity"] for r in inventory["members"] if not r["directory"]}
    need(len(by_path)==inventory["regular_members"]==c["original"]["regular_members"],
         "EXACT_COMPLETE_RECONCILIATION_CENSUS")
    selected_names=set(c["selected_reports"])|(set(c["optional_selected_reports"])&set(by_path))
    need(set(selected)==selected_names,"EXACT_RECONCILIATION_DIAGNOSTIC_SELECTION")
    for name,row in selected.items():
        need(name in by_path and row["identity"]==by_path[name] and
             file_identity(Path(row["path"]),row["identity"]["bytes"])==row["identity"],
             "EVERY_ORIGINAL_RECONCILIATION_DIAGNOSTIC_BODY")
    runner_raw,runner=read_selected(selected,"result.json",c)
    need(runner.get("schema")=="p196.public.repository-maintenance.v1" and
         runner.get("mode")==expected["runner_mode"]=="final-maintenance" and
         runner.get("status")==expected["runner_status"]=="FAILED" and
         encoded(runner.get("target"))==encoded(target) and runner.get("checked_tree")==target["tree"] and
         runner.get("changed_paths")==[] and runner.get("native_acceptance") is None and
         runner.get("main_publication") is False,"ORIGINAL_FAILED_RECONCILIATION_RUNNER_SCOPE")
    for key in ("direct_native_commands","private_operations","remote_writes"):
        need(type(runner.get(key)) is int and runner[key]==0,"NO_ORIGINAL_NATIVE_PRIVATE_OR_REMOTE_OPERATION")
    for key in ("configuration","runtime","driver"):
        need(encoded(runner.get(key))==encoded(c["original_source"][key]),"EXACT_PUBLIC_RECONCILIATION_CONTROLS")
    commands=runner.get("commands")
    need(type(commands) is list and len(commands)==expected["commands"] and
         [p["label"] for p in commands]==expected["phase_labels"],"ALL_ORIGINAL_RECONCILIATION_PHASES")
    failed=[]
    for phase in commands:
        stem="phases/"+phase["label"]
        _,stored=read_selected(selected,stem+".result.json",c)
        _,started=read_selected(selected,stem+".started.json",c)
        need(encoded(stored)==encoded({k:v for k,v in phase.items() if k!="scope"}) and
             phase.get("scope")=="ordinary-public-repository-maintenance","COMPLETE_RECONCILIATION_PHASE_JOIN")
        need(started.get("status")=="STARTED" and started.get("exit_code") is None and
             all(encoded(started.get(k))==encoded(phase.get(k)) for k in ("label","argv","cwd","limits")),
             "COMPLETE_RECONCILIATION_START_JOIN")
        need(encoded(phase.get("limits"))==encoded(expected["phase_limits"]) and
             phase.get("stream_complete") is True and phase.get("cleanup",{}).get("complete") is True and
             phase["cleanup"].get("survivors")==[],"COMPLETE_RECONCILIATION_LIMITS_STREAMS_CLEANUP")
        if phase["label"]==expected["failed_phase"]:
            need(phase.get("status")=="FAILED" and type(phase.get("exit_code")) is int and
                 phase["exit_code"]==expected["exit_code"]==1 and
                 phase.get("failure")==expected["failure"]=="PROCESS_NONZERO","ORIGINAL_DERIVE_FAILURE_RETAINED")
            failed.append(phase)
        else:
            need(phase.get("status")=="PASS" and type(phase.get("exit_code")) is int and
                 phase["exit_code"]==0 and phase.get("failure") is None,"OTHER_ORIGINAL_RECONCILIATION_PHASE_SUCCESS")
        for stream in ("stdout","stderr"):
            need(encoded(phase["streams"][stream]["identity"])==encoded(by_path[stem+"."+stream]),
                 "COMPLETE_ORIGINAL_RECONCILIATION_STREAM")
    need(len(failed)==1,"EXACT_ONE_ORIGINAL_RECONCILIATION_FAILURE")
    argv=failed[0]["argv"]
    need(type(argv) is list and len(argv)==11 and all(type(a) is str for a in argv) and
         Path(argv[3]).name=="public_manifest_binding_cli.py" and Path(argv[3]).is_absolute() and
         Path(argv[10]).name=="derive" and Path(argv[10]).is_absolute(),"EXACT_DERIVE_ARGUMENT_SHAPE")
    controls=str(Path(argv[3]).parent);evidence=str(Path(argv[10]).parent)
    need(controls.endswith(expected["controls_suffix"]) and evidence.endswith(expected["evidence_suffix"]),
         "EXACT_ORIGINAL_RECONCILIATION_LOCATIONS")
    for phase,command in zip(commands[4:6],expected["original_selected_commands"]):
        tail=[a.replace("<public-controls>",controls).replace("<external-evidence>",evidence)
              for a in command["argv"][1:]]
        need(phase["label"][4:]==command["stage"] and command["critical"] is True and
             type(phase["argv"]) is list and
             re.fullmatch(r"python3(?:\.[0-9]+)?",Path(phase["argv"][0]).name) and
             phase["argv"][1:]==tail,"EXACT_FIRST_TWO_ORIGINAL_COMMANDS")
    owned=regular(Path(selected["phases/005-owned-manifest-binding-cases.stderr"]["path"]),
                  c["limits"]["selected_member_bytes"]).decode("utf-8")
    names=re.findall(r"^(test[0-9]{2}_[a-z0-9_]+) \([^\n]+\) \.\.\. ok[ \t]*$",owned,re.M)
    need(sorted(names)==expected["original_case_names"] and len(set(names))==expected["original_owned_cases"]==44 and
         len(re.findall(r"^Ran 44 tests in [0-9.]+s$",owned,re.M))==1 and owned.rstrip().endswith("\nOK"),
         "ALL_FORTY_FOUR_ORIGINAL_OWNED_CASES")
    controller={"phase":"controller","error_type":"Refusal","error":"REQUIRED_PHASE_"+expected["failed_phase"]}
    failures=[{"phase":expected["failed_phase"],"exit_code":1,"failure":"PROCESS_NONZERO",
               "cleanup":failed[0]["cleanup"],"stream_complete":True},controller]
    need(encoded(runner.get("failures"))==encoded(failures),"EXACT_ORIGINAL_RECONCILIATION_FAILURE_ROWS")
    before=by_path["phases/004-before-tree-inventory.stdout"];after=by_path["phases/011-after-tree-inventory.stdout"]
    need(encoded(runner.get("before_inventory"))==encoded(before) and
         encoded(runner.get("after_inventory"))==encoded(after) and before==after,
         "UNCHANGED_COMPLETE_RECONCILIATION_TREE_INVENTORIES")
    tree=regular(Path(selected["phases/009-after-write-tree.stdout"]["path"]),256)
    need(tree.decode("ascii").strip()==target["tree"] and by_path["phases/010-after-exact-diff.stdout"]==identity(b""),
         "ACTUAL_RECONCILIATION_TREE_AND_EMPTY_DIFF")
    exception=regular(Path(selected["controller-exception.txt"]["path"]),c["limits"]["selected_member_bytes"])
    need(controller["error"].encode() in exception and exception.decode("utf-8"),
         "COMPLETE_ORIGINAL_RECONCILIATION_CONTROLLER_EXCEPTION")
    domains=runner.get("generated_sources")
    need(type(domains) is dict and domains.get("catalog_authority")=="research_catalog.OUTPUTS" and
         domains.get("reference_authority")=="reference_audit_support.OUTPUTS" and
         domains.get("checkpoint_authority")=="unchanged audit_checkpoints.py write branch",
         "ORIGINAL_GENERATED_SOURCE_AUTHORITIES")
    names=[]
    for family in ("catalog","references","checkpoints"):
        value=domains.get(family);need(type(value) is list and all(type(p) is str and p for p in value),
                                     "COMPLETE_ORIGINAL_GENERATED_DOMAIN")
        names.extend(value)
    need(len(names)==len(set(names)) and "docs/history/physical_migration.json" not in names,
         "DISJOINT_ORIGINAL_GENERATED_PATHS")
    names=sorted(names)+["docs/history/physical_migration.json"];snapshots={};snapshot_members=set();copied=0
    for label in ("before","after"):
        rows=runner.get(label+"_generated")
        need(type(rows) is list and [r.get("path") for r in rows]==names,"COMPLETE_SNAPSHOT_PATH_DOMAIN")
        snapshots[label]={}
        for row in rows:
            name=row["path"]
            need(not name.startswith("/") and "\\" not in name and "\0" not in name and
                 all(p not in ("",".","..") for p in name.split("/")) and type(row.get("present")) is bool,
                 "SAFE_TYPED_ORIGINAL_SNAPSHOT")
            path=label+"/"+name
            if row["present"]:
                need(set(row)=={"path","present","identity","evidence_path"} and row["evidence_path"]==path and
                     path in by_path and encoded(row["identity"])==encoded(by_path[path]),
                     "COMPLETE_SNAPSHOT_BODY_IDENTITY")
                snapshots[label][name]=row["identity"];snapshot_members.add(path);copied+=row["identity"]["bytes"]
            else:
                need(set(row)=={"path","present"} and path not in by_path,"EXACT_ABSENT_SNAPSHOT")
                snapshots[label][name]=None
    need(encoded(snapshots["before"])==encoded(snapshots["after"]) and
         type(runner.get("complete_copied_body_bytes")) is int and runner["complete_copied_body_bytes"]==copied,
         "LITERAL_BEFORE_AFTER_GENERATED_SNAPSHOTS")
    derive_raw,derive=read_selected(selected,"derive/result.json",c)
    need(derive.get("schema")=="p196.public-manifest-binding-cli.v1.result" and derive.get("status")=="FAILED" and
         derive.get("operation")=="derive" and derive.get("map_written") is False and
         derive.get("native_acceptance") is False and encoded(derive.get("target"))==encoded(target),
         "EXACT_FAILED_DERIVATION_REPORT")
    for key in ("remote_writes","private_operations"):
        need(type(derive.get(key)) is int and derive[key]==0,"NO_DERIVATION_PRIVATE_OR_REMOTE_OPERATION")
    need(encoded(derive.get("plan"))==encoded(c["original_source"]["binding_plan"]) and
         by_path["derive/selected-plan.json"]==c["original_source"]["binding_plan"],"EXACT_ORIGINAL_DERIVATION_PLAN")
    manifest=snapshots["before"]["docs/history/physical_migration.json"]
    need(manifest is not None and encoded(derive.get("entry_manifest"))==encoded(manifest) and
         encoded(derive.get("observed_failure_manifest"))==encoded(manifest),"ORIGINAL_MANIFEST_WHOLE_IDENTITY_UNCHANGED")
    records=derive.get("evidence_records");need(type(records) is list,"COMPLETE_DERIVATION_EVIDENCE_RECORDS")
    derived_members=set();total=0
    for row in records:
        need(type(row) is dict and set(row)=={"file","identity","mode"} and row["mode"]=="100644" and
             type(row["file"]) is str and row["file"]!="result.json","TYPED_DERIVATION_EVIDENCE_RECORD")
        path="derive/"+row["file"]
        need(path not in derived_members and path in by_path and
             encoded(by_path[path])==encoded(row["identity"]),"COMPLETE_DERIVATION_MEMBER_IDENTITY")
        derived_members.add(path);total+=row["identity"]["bytes"]
    need(type(derive.get("complete_evidence_bytes_before_result")) is int and
         derive["complete_evidence_bytes_before_result"]==total and
         {p for p in by_path if p.startswith("derive/")}==derived_members|{"derive/result.json"},
         "COMPLETE_DERIVATION_INVENTORY_AND_BYTE_ACCOUNTING")
    need(type(derive.get("error_type")) is str and type(derive.get("error")) is str and
         derive["error_type"] and derive["error"],"ORIGINAL_DERIVATION_ERROR_RETAINED")
    derive_exception=regular(Path(selected["derive/exception.txt"]["path"]),c["limits"]["selected_member_bytes"])
    need((derive["error_type"]+": "+derive["error"]).encode() in derive_exception and
         derive_exception.decode("utf-8"),"COMPLETE_ORIGINAL_DERIVATION_EXCEPTION")
    phase_members={"phases/"+p["label"]+"."+s for p in commands for s in ("started.json","result.json","stdout","stderr")}
    domain={"result.json","controller-exception.txt","after.index"}|phase_members|snapshot_members|derived_members|{"derive/result.json"}
    need(domain==set(by_path),"EVERY_ORIGINAL_MEMBER_ACCOUNTED_WITHOUT_DUPLICATE_EXPORT")
    return {"original_runner":identity(runner_raw),"original_runner_status":"FAILED","phase_count":len(commands),
            "original_failed_phase":expected["failed_phase"],"original_derivation_exit_code":1,
            "original_owned_case_count":44,"original_owned_case_names":expected["original_case_names"],
            "original_derivation_result":identity(derive_raw),"original_derivation_error_type":derive["error_type"],
            "original_derivation_error":derive["error"],"original_derivation_evidence_files":len(records),
            "original_configured_commands":expected["configured_commands"],"original_selected_commands_reached":2,
            "later_configured_commands_executed":False,"preserved_original_diagnostics":len(selected),
            "before_inventory":before,"after_inventory":after,"after_index_original_member":by_path["after.index"],
            "all_original_streams_complete":True,"all_original_cleanup_complete":True,"target_unchanged":True,
            "duplicate_snapshots_preserved_in_archive":len(snapshot_members),"complete_original_regular_members":len(by_path),
            "stale_rows":None,"undeclared_current_files":None,"map_updated":False,
            "recovery_public_validator_executed":False,"original_validator_receipt_present":"derive/public-validator.json" in by_path,
            "native_acceptance":False,"private_authority":None,"current95_bridge_asserted":False},{}

def member_scope(info,c):
    name=info.filename
    need(type(name) is str and name and name.isascii() and "\0" not in name and "\\" not in name
         and not name.startswith("/") and all(x not in ("",".","..") for x in name.rstrip("/").split("/")),"SAFE_MEMBER_NAME")
    reconciliation=c["inspection"]["kind"]=="repository-reconciliation-failure"
    if reconciliation:
        need(len(name.encode("ascii"))<=c["limits"]["member_path_bytes"] and
             len(name.rstrip("/").split("/"))<=c["limits"]["member_path_depth"],"BOUNDED_RECONCILIATION_MEMBER_PATH")
    directory=info.is_dir()
    if directory:
        need(name in c["allowed_directory_members"] or reconciliation and name.startswith(("before/","after/","derive/")),
             "EXACT_DIRECTORY_DOMAIN")
    else:
        need(reconciliation_regular_name(name,c) if reconciliation else
             name in c["required_regular_members"] or
             re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+\.(started\.json|result\.json|stdout|stderr)",name) is not None,
             "EXACT_PUBLIC_INSPECTION_MEMBER_DOMAIN")
    mode=(info.external_attr>>16)&0o170000
    need(mode in ((0,stat.S_IFDIR) if directory else (0,stat.S_IFREG)),"NO_MEMBER_LINK_OR_DEVICE")
    need(not info.flag_bits&1 and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"SAFE_MEMBER_ENCODING")
    need(0<=info.file_size<=c["limits"]["member_bytes"] and (not directory or info.file_size==0),"FINITE_MEMBER_SIZE")
    return directory

def selected_member(name,c):
    if c["inspection"]["kind"]=="repository-reconciliation-failure":
        return name in c["selected_reports"] or name in c["optional_selected_reports"]
    return name in c["selected_reports"] or re.fullmatch(
        r"manifest-inspection/rows/(moves|edits|new_files)-[0-9]{6}\.json",name) is not None or re.fullmatch(
        r"phases/[0-9]{3}-[a-z0-9-]+\.(started|result)\.json",name) is not None

def census(path,c,output):
    l=c["limits"];seen=set();rows=[];selected={};total=0;selected_total=0
    with zipfile.ZipFile(path,"r") as archive:
        infos=archive.infolist();need(len(infos)<=l["member_entries"],"FINITE_MEMBER_COUNT")
        for info in infos:
            directory=member_scope(info,c)
            need(info.filename not in seen,"UNIQUE_MEMBER_NAME");seen.add(info.filename)
            need(0<=info.header_offset<archive.start_dir,"FINITE_LOCAL_HEADER")
            need(total+info.file_size<=l["total_clear_bytes"],"TOTAL_CLEAR_BOUND")
            take=selected_member(info.filename,c) and not directory
            if take:
                need(info.file_size<=l["selected_member_bytes"] and
                     selected_total+info.file_size<=l["selected_stored_bytes"],"FINITE_SELECTED_MEMBER_BYTES")
                target=Path(output)/("member-%05d.bin"%len(selected))
                fd=os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
                sink=os.fdopen(fd,"wb")
            else:sink=None
            h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0");size=0;crc=0
            try:
                with archive.open(info,"r") as stream:
                    while True:
                        b=stream.read(BLOCK)
                        if not b:break
                        size+=len(b);need(size<=info.file_size,"EXACT_MEMBER_STREAM_BOUND")
                        h.update(b);g.update(b);crc=zlib.crc32(b,crc)
                        if sink is not None:sink.write(b)
                if sink is not None:sink.flush();os.fsync(sink.fileno())
            finally:
                if sink is not None:sink.close()
            need(size==info.file_size and (crc&0xffffffff)==info.CRC,"FULL_MEMBER_CRC_AND_SIZE")
            pin={"bytes":size,"sha256":h.hexdigest(),"git_blob":g.hexdigest()};total+=size
            if info.filename in c["exact_member_identities"]:
                need(pin==c["exact_member_identities"][info.filename],"EXACT_ORIGINAL_MEMBER_IDENTITY")
            if take:
                need(file_identity(target,size)==pin,"WHOLE_SELECTED_MEMBER_READBACK")
                selected_total+=size;selected[info.filename]={"path":str(target),"identity":pin}
            rows.append({"path":info.filename,"directory":directory,"identity":pin,"CRC32":info.CRC,
                         "compression":info.compress_type,"compressed_bytes":info.compress_size,
                         "header_offset":info.header_offset,"flag_bits":info.flag_bits})
    regular_names={r["path"] for r in rows if not r["directory"]}
    need(set(c["required_regular_members"]).issubset(regular_names),"ALL_REQUIRED_INSPECTION_FILES")
    need(set(c["selected_reports"]).issubset(selected),"ALL_SELECTED_INSPECTION_REPORTS")
    stale_count=len([p for p in regular_names if p.startswith("manifest-inspection/rows/")])
    need(c["inspection"]["stale_rows"] is None or stale_count==c["inspection"]["stale_rows"],
         "EXACT_OBSERVED_STALE_ROW_MEMBER_COUNT")
    need(len([p for p in regular_names if p.startswith("phases/")])==4*c["inspection"]["commands"],
         "EXACT_PUBLIC_PHASE_MEMBER_COUNT")
    need(len(regular_names)==c["original"]["regular_members"],"EXACT_ORIGINAL_REGULAR_MEMBER_COUNT")
    if c["inspection"]["kind"]=="repository-reconciliation-failure":
        for row in rows:
            if row["directory"]:
                need(row["path"] in c["allowed_directory_members"] or
                     any(name.startswith(row["path"]) for name in regular_names),"EXACT_DIRECTORY_HAS_ORIGINAL_CHILD")
    else:
        need(len(regular_names)==len(c["required_regular_members"])+stale_count+
             4*c["inspection"]["commands"],"COMPLETE_INSPECTION_MEMBER_DOMAIN")
    return {"schema":SCHEMA+".complete-member-inventory.v1","regular_members":len(regular_names),"stale_row_members":stale_count,
            "directory_members":sum(r["directory"] for r in rows),"total_clear_bytes":total,
            "selected_stored_bytes":selected_total,"members":rows,
            "all_member_CRC_checked":True,"payload_execution":False},selected
def single_gzip(source,target,expected,c):
    need(type(expected) is dict and set(expected)=={"git_blob","bytes","sha256"} and
         type(expected["bytes"]) is int and 0<=expected["bytes"]<=c["limits"]["decoded_member_bytes"],
         "BOUNDED_DECLARED_GZIP_BODY")
    decoder=zlib.decompressobj(31);h=hashlib.sha256()
    g=hashlib.sha1(b"blob "+str(expected["bytes"]).encode()+b"\0");size=0
    fd=os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with open(source,"rb") as stream,os.fdopen(fd,"wb") as sink:
        while True:
            wire=stream.read(BLOCK)
            if not wire:break
            need(not decoder.eof,"NO_CONCATENATED_OR_TRAILING_GZIP")
            while wire:
                clear=decoder.decompress(wire,min(BLOCK,expected["bytes"]-size+1))
                size+=len(clear);need(size<=expected["bytes"],"EXACT_GZIP_BODY_BOUND")
                sink.write(clear);h.update(clear);g.update(clear)
                need(not decoder.unused_data,"NO_GZIP_TRAILING_BYTES")
                wire=decoder.unconsumed_tail
        need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,"COMPLETE_SINGLE_GZIP_CRC")
        clear=decoder.flush();size+=len(clear)
        need(size<=expected["bytes"],"EXACT_GZIP_FLUSH_BOUND");sink.write(clear);h.update(clear);g.update(clear)
        sink.flush();os.fsync(sink.fileno())
    got={"bytes":size,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    need(got==expected and file_identity(target,size)==expected,"WHOLE_GZIP_DECODE_AND_READBACK")
    return {"path":str(target),"identity":got,"single_gzip_CRC_checked":True}

def read_selected(selected,name,c):
    row=selected[name];raw=regular(Path(row["path"]),c["limits"]["selected_member_bytes"])
    need(identity(raw)==row["identity"],"EXACT_SELECTED_BODY_AFTER_CENSUS")
    return raw,parsed(raw)
def report_scope(selected,inventory,c,output):
    if c["inspection"]["kind"]=="repository-reconciliation-failure":
        return reconciliation_report_scope(selected,inventory,c,output)
    expected=c["inspection"];target=expected["target"]
    need(expected["kind"]=="repository-unittest-failure","EXACT_FAILED_UNITTEST_DOMAIN")
    by_path={r["path"]:r["identity"] for r in inventory["members"] if not r["directory"]}
    domain=set(c["required_regular_members"])|{"phases/"+label+"."+suffix
        for label in expected["phase_labels"] for suffix in ("started.json","result.json","stdout","stderr")}
    need(set(by_path)==domain and set(selected)==domain-{"after.index"},"ALL_ORIGINAL_UNITTEST_DIAGNOSTICS")
    for name,row in selected.items():
        need(row["identity"]==by_path[name] and file_identity(Path(row["path"]),row["identity"]["bytes"])==row["identity"],
             "EVERY_ORIGINAL_DIAGNOSTIC_WHOLE_BODY")
    runner_raw,runner=read_selected(selected,"result.json",c)
    need(runner.get("schema")=="p196.public.repository-maintenance.v1" and runner.get("mode")=="inspect"
         and runner.get("status")==expected["runner_status"]=="FAILED" and runner.get("target")==target
         and runner.get("checked_tree")==target["tree"] and runner.get("changed_paths")==[]
         and runner.get("before_generated")==[] and runner.get("after_generated")==[]
         and runner.get("native_acceptance") is None and runner.get("main_publication") is False,
         "ORIGINAL_FAILED_PUBLIC_RUNNER_SCOPE")
    for key in ("direct_native_commands","private_operations","remote_writes"):
        need(type(runner.get(key)) is int and runner[key]==0,"NO_ORIGINAL_NATIVE_PRIVATE_OR_REMOTE_OPERATION")
    need(runner.get("configuration")==c["original_source"]["configuration"]
         and runner.get("runtime")==c["original_source"]["runtime"]
         and runner.get("driver")==c["original_source"]["driver"],"EXACT_PUBLIC_RUNNER_CONTROLS")
    commands=runner.get("commands")
    need(type(commands) is list and len(commands)==expected["commands"]
         and [p["label"] for p in commands]==expected["phase_labels"],"ALL_ORIGINAL_PUBLIC_PHASES")
    failed=[]
    for phase in commands:
        stem="phases/"+phase["label"]
        _,stored_phase=read_selected(selected,stem+".result.json",c)
        _,started=read_selected(selected,stem+".started.json",c)
        need(encoded(stored_phase)==encoded({k:v for k,v in phase.items() if k!="scope"}) and
             phase.get("scope")=="ordinary-public-repository-maintenance","COMPLETE_PHASE_BODY_JOIN")
        need(started.get("status")=="STARTED" and started.get("exit_code") is None and
             all(encoded(started.get(k))==encoded(phase.get(k)) for k in ("label","argv","cwd","limits")),
             "COMPLETE_PHASE_START_JOIN")
        need(encoded(phase.get("limits"))==encoded(expected["phase_limits"])
             and phase.get("stream_complete") is True and phase.get("cleanup",{}).get("complete") is True
             and phase["cleanup"].get("survivors")==[],"ORIGINAL_PHASE_BOUNDS_AND_COMPLETE_CLEANUP")
        if phase["label"]==expected["failed_phase"]:
            need(phase.get("status")=="FAILED" and type(phase.get("exit_code")) is int
                 and phase["exit_code"]==expected["exit_code"]==1
                 and phase.get("failure")==expected["failure"]=="PROCESS_NONZERO","ORIGINAL_UNITTEST_FAILURE_RETAINED")
            argv=phase.get("argv")
            need(type(argv) is list and len(argv)==1+len(expected["argv_tail"])
                 and re.fullmatch(r"python3(?:\.[0-9]+)?",Path(argv[0]).name)
                 and argv[1:]==expected["argv_tail"],"EXACT_ORIGINAL_UNFILTERED_TEST_COMMAND")
            failed.append(phase)
        else:
            need(phase.get("status")=="PASS" and type(phase.get("exit_code")) is int
                 and phase["exit_code"]==0 and phase.get("failure") is None,"OTHER_ORIGINAL_PHASE_SUCCESS")
        for stream in ("stdout","stderr"):
            need(phase["streams"][stream]["identity"]==by_path[stem+"."+stream],
                 "COMPLETE_ORIGINAL_PHASE_STREAM")
    need(len(failed)==1,"EXACT_ONE_ORIGINAL_FAILED_PHASE")
    failures=runner.get("failures")
    need(type(failures) is list and len(failures)==2,"COMPLETE_ORIGINAL_FAILURE_ROWS")
    expected_failure={"phase":expected["failed_phase"],"exit_code":1,"failure":"PROCESS_NONZERO",
                      "cleanup":failed[0]["cleanup"],"stream_complete":True}
    controller={"phase":"controller","error_type":"Refusal","error":"REQUIRED_PHASE_"+expected["failed_phase"]}
    need(encoded(failures)==encoded([expected_failure,controller]),"FAILURE_ROWS_MATCH_ORIGINAL_PHASE_AND_CONTROLLER")
    before=by_path["phases/004-before-tree-inventory.stdout"]
    after=by_path["phases/010-after-tree-inventory.stdout"]
    need(runner.get("before_inventory")==before and runner.get("after_inventory")==after and before==after,
         "COMPLETE_UNCHANGED_ORIGINAL_TREE_INVENTORIES")
    tree=regular(Path(selected["phases/008-after-write-tree.stdout"]["path"]),256)
    need(tree.decode("ascii").strip()==target["tree"] and by_path["phases/009-after-exact-diff.stdout"]==identity(b""),
         "ACTUAL_TARGET_TREE_AND_EMPTY_DIFF")
    exception=regular(Path(selected["controller-exception.txt"]["path"]),c["limits"]["selected_member_bytes"])
    need(controller["error"].encode() in exception and exception.decode("utf-8"),"COMPLETE_ORIGINAL_CONTROLLER_EXCEPTION")
    return {"original_runner":identity(runner_raw),"original_runner_status":"FAILED","phase_count":len(commands),
            "original_failed_phase":expected["failed_phase"],"original_unittest_exit_code":1,
            "original_unittest_case_counts":None,"preserved_original_diagnostics":len(selected),
            "before_inventory":before,"after_inventory":after,"after_index_original_member":by_path["after.index"],
            "original_controller_exception":by_path["controller-exception.txt"],
            "all_original_streams_complete":True,"all_original_cleanup_complete":True,"target_unchanged":True,
            "stale_rows":None,"undeclared_current_files":None,"map_updated":False,"public_validator_executed":False,
            "native_acceptance":False,"private_authority":None,"current95_bridge_asserted":False},{}

def diagnostic_bundle(selected,decoded,target,c):
    sources=[]
    for name,row in sorted(selected.items()):
        if not name.endswith(".gz"):
            sources.append({"kind":"original_member","original_path":name,**row})
    for name,row in sorted(decoded.items()):
        sources.append({"kind":"decoded_single_gzip","original_path":"manifest-inspection/"+name+".gz",
                        "decoded_name":name,**row})
    need(len(sources)<=c["original"]["regular_members"]+2,"FINITE_DIAGNOSTIC_SOURCE_COUNT")
    total=sum(row["identity"]["bytes"] for row in sources)
    need(total<=c["limits"]["bundle_bytes"],"FINITE_DIAGNOSTIC_BUNDLE")
    h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(total).encode()+b"\0");offset=0;rows=[]
    fd=os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as out:
        for row in sources:
            pin=row["identity"];first=offset;rh=hashlib.sha256()
            rg=hashlib.sha1(b"blob "+str(pin["bytes"]).encode()+b"\0");n=0
            local=Path(row["path"]);need(file_identity(local,pin["bytes"])==pin,"EXACT_BUNDLE_INPUT")
            decoder=codecs.getincrementaldecoder("utf-8")("strict")
            with local.open("rb") as stream:
                while True:
                    raw=stream.read(BLOCK)
                    decoder.decode(raw,final=not raw)
                    if not raw:break
                    n+=len(raw);need(n<=pin["bytes"],"EXACT_BUNDLE_MEMBER_BOUND")
                    rh.update(raw);rg.update(raw);h.update(raw);g.update(raw);out.write(raw);offset+=len(raw)
            need({"bytes":n,"sha256":rh.hexdigest(),"git_blob":rg.hexdigest()}==pin,"WHOLE_BUNDLE_MEMBER_INVERSE")
            rows.append({k:v for k,v in row.items() if k not in ("path","single_gzip_CRC_checked")})
            rows[-1].update(byte_span=[first,offset],complete_inverse=True)
        out.flush();os.fsync(out.fileno())
    whole={"bytes":offset,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    need(offset==total and file_identity(target,total)==whole,"COMPLETE_BUNDLE_DISK_READBACK")
    return whole,rows

class Publisher:
    def __init__(self,n):
        self.n=n;self.files=[];self.blobs={};self.tree=None;self.commit=None
    def blob(self,raw):
        p=identity(raw);need(len(raw)<=self.n.limits["blob_bytes"],"BOUNDED_GIT_BLOB")
        need(self.n.token.encode() not in raw,"NO_CURRENT_CREDENTIAL_IN_PAYLOAD")
        if p["git_blob"] in self.blobs:
            need(self.blobs[p["git_blob"]]==p,"EXACT_DUPLICATE_BLOB");return p
        ack,_=self.n.json("blob_posts",p["git_blob"],"POST",API+"/git/blobs",
                         {"content":base64.b64encode(raw).decode("ascii"),"encoding":"base64"},201)
        need(ack.get("sha")==p["git_blob"],"CREATED_BLOB_IDENTITY")
        value,wire=self.n.json("blob_gets",p["git_blob"],"GET",API+"/git/blobs/"+p["git_blob"],cap=self.n.limits["api_response_bytes"])
        need(value.get("sha")==p["git_blob"] and type(value.get("size")) is int and value["size"]==p["bytes"]
             and value.get("encoding")=="base64" and type(value.get("content")) is str,"TYPED_WHOLE_BLOB_READBACK")
        b64=value["content"].replace("\r","").replace("\n","")
        need(len(b64)<=4*((p["bytes"]+2)//3),"FINITE_BLOB_BASE64")
        body=base64.b64decode(b64.encode("ascii"),validate=True)
        need(body==raw and identity(body)==p,"COMPLETE_GIT_BLOB_READBACK")
        self.blobs[p["git_blob"]]=p;self.n.journal({"created_and_read_back":p,"raw_provider_identity":identity(wire)})
        return p
    def add(self,name,raw):
        need(re.fullmatch(r"[A-Za-z0-9._-]{1,120}",name) and all(x["path"]!=name for x in self.files),"UNIQUE_FLAT_CUSTODY_PATH")
        p=self.blob(raw);self.files.append({"path":name,"mode":"100644","type":"blob","sha":p["git_blob"]});return p
    def archive_parts(self,path,whole):
        parts=[];offset=0;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(whole["bytes"]).encode()+b"\0")
        with open(path,"rb") as f:
            while True:
                raw=f.read(self.n.limits["chunk_bytes"])
                if not raw:break
                name="archive-part-%04d.bin"%len(parts);p=self.add(name,raw)
                parts.append({"path":name,"offset":offset,"identity":p});offset+=len(raw);h.update(raw);g.update(raw)
        need(len(parts)==self.n.limits["archive_parts"] and offset==whole["bytes"] and h.hexdigest()==whole["sha256"]
             and g.hexdigest()==whole["git_blob"],"COMPLETE_ORDERED_ARCHIVE_CHUNK_INVERSE")
        need(file_identity(path,whole["bytes"])==whole,"ORIGINAL_ARCHIVE_STILL_UNCHANGED");return parts
    def text_parts(self,path,whole,label):
        need(re.fullmatch(r"[a-z0-9-]{1,60}",label),"SAFE_TEXT_PART_LABEL")
        need(whole["bytes"]<=self.n.limits["bundle_bytes"],"BOUNDED_TEXT_MEMBER")
        fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
        before=os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size==whole["bytes"],
             "EXACT_TEXT_SOURCE_FILE")
        decoder=codecs.getincrementaldecoder("utf-8")("strict");rows=[];offset=0
        h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(whole["bytes"]).encode()+b"\0")
        cap=self.n.limits["text_part_bytes"];need(cap>=8,"FINITE_TEXT_PART_CAP")
        try:
            with os.fdopen(fd,"rb",closefd=False) as stream:
                while True:
                    wire=stream.read(cap-3)
                    body=decoder.decode(wire,final=not wire).encode("utf-8")
                    if body or not rows and not wire:
                        need(len(body)<=cap,"BOUNDED_UTF8_PART")
                        name="%s-part-%04d.utf8"%(label,len(rows))
                        pin=self.add(name,body);rows.append({"path":name,"offset":offset,"identity":pin})
                        offset+=len(body);h.update(body);g.update(body)
                    if not wire:break
            after=os.fstat(fd)
            need((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)==
                 (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns),"UNCHANGED_TEXT_SOURCE")
        finally:os.close(fd)
        need(offset==whole["bytes"] and h.hexdigest()==whole["sha256"] and g.hexdigest()==whole["git_blob"],
             "COMPLETE_UTF8_PART_INVERSE")
        return {"whole":whole,"encoding":"utf-8","parts":rows,"complete_inverse":True}

    def commit_tree(self,control):
        need(len(self.files)<=self.n.limits["custody_tree_files"],"FINITE_CUSTODY_TREE");sha=tree_hash(self.files)
        value,_=self.n.json("tree_posts",sha,"POST",API+"/git/trees",{"tree":self.files},201)
        need(value.get("sha")==sha,"CREATED_TREE_IDENTITY")
        value,raw=self.n.json("tree_gets",sha,"GET",API+"/git/trees/"+sha)
        expected=sorted((r["path"],r["mode"],r["type"],r["sha"]) for r in self.files)
        need(value.get("sha")==sha and value.get("truncated") is False and tree_hash(value["tree"])==sha
             and sorted((r["path"],r["mode"],r["type"],r["sha"]) for r in value["tree"])==expected,"WHOLE_CREATED_TREE_READBACK")
        fresh(self.n.output/"actual-custody-tree.json",raw);self.tree=sha
        p=control["publication"];parent=p["ordered_parents"][0]["commit"]
        body={"message":p["message"],"tree":sha,"parents":[parent],"author":p["author"],"committer":p["author"]}
        value,_=self.n.json("commit_posts","custody","POST",API+"/git/commits",body,201);commit=value.get("sha")
        need(type(commit) is str and re.fullmatch(r"[0-9a-f]{40}",commit),"CREATED_COMMIT_IDENTITY")
        value,raw=self.n.json("commit_gets",commit,"GET",API+"/git/commits/"+commit)
        need(value.get("sha")==commit and value["tree"]["sha"]==sha and [r["sha"] for r in value["parents"]]==[parent]
             and value["message"]==p["message"] and value["author"]==p["author"] and value["committer"]==p["author"],
             "WHOLE_DETACHED_COMMIT_READBACK")
        fresh(self.n.output/"actual-custody-commit.json",raw);self.commit=commit
        return {"commit":commit,"tree":sha,"ordered_parents":[parent],"ref_updates":0,
                "whole_blob_readbacks":len(self.blobs),"files":len(self.files)}
def install_limits(c):
    l=c["limits"]
    for key,v in ((resource.RLIMIT_AS,l["address_space_bytes"]),(resource.RLIMIT_CPU,l["cpu_seconds"]),
                  (resource.RLIMIT_FSIZE,l["file_bytes"]),(resource.RLIMIT_NOFILE,l["file_descriptors"])):
        resource.setrlimit(key,(v,v))
    def expire(signum,frame):raise Refuse("FINITE_WALL_TIMEOUT")
    signal.signal(signal.SIGALRM,expire);signal.alarm(l["wall_seconds"])
def safe_error(exc):
    if isinstance(exc,Refuse) and re.fullmatch(r"[A-Z0-9_]{1,80}",str(exc)):return str(exc)
    return "FAILED_"+type(exc).__name__

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--control",required=True,type=Path);p.add_argument("--control-pin",required=True)
    p.add_argument("--cases",required=True,type=Path);p.add_argument("--output",required=True,type=Path)
    args=p.parse_args();need(not os.path.lexists(args.output),"FRESH_CUSTODY_OUTPUT");args.output.mkdir(mode=0o700)
    network=publisher=archive_pin=publication=None;stage="control-and-source";status="FAILED";code=1
    try:
        control_raw=regular(args.control,32768);pin=parsed(args.control_pin.encode());provisional=parsed(control_raw)
        config_raw=regular(HERE/"configuration.json",32768);c,before=source_scope(config_raw,provisional["files"])
        install_limits(c);control=control_scope(control_raw,pin,c,time.time())
        event=parsed(regular(Path(os.environ["GITHUB_EVENT_PATH"]),2097152));context=event_scope(control,c,dict(os.environ),event)
        cases_raw=regular(args.cases,1048576);case_pin=cases_scope(cases_raw,control["files"],context)
        fresh(args.output/"Root-INPUT.json",control_raw);fresh(args.output/"owned-cases.json",cases_raw)
        fresh(args.output/"source-before.json",encoded(before))
        token=os.environ.pop("GH_TOKEN");network=Network(c,token,args.output)
        stage="preflight-before-original";preflight(network,control)
        stage="one-original-metadata"
        meta,meta_raw=network.json("artifact_metadata","original","GET",API+"/actions/artifacts/"+str(c["original"]["artifact_id"]))
        artifact_scope(meta,c);fresh(args.output/"original-artifact-metadata.json",meta_raw)
        stage="one-original-ZIP";archive,archive_pin=network.archive()
        need(not any(network.counts.get(k,0) for k in ("blob_posts","tree_posts","commit_posts")),
             "COMPLETE_ORIGINAL_BEFORE_ANY_GIT_CREATION")
        stage="whole-archive-Git-custody-before-diagnostic-processing"
        publisher=Publisher(network);parts=publisher.archive_parts(archive,archive_pin)
        archive_index={"whole":archive_pin,"parts":parts,"complete_inverse":True,
                       "original":c["original"],"payload_execution":False,"ref_updates":0}
        fresh(args.output/"archive-parts.json",encoded(archive_index))
        archive_index_pin=publisher.add("archive-parts.json",encoded(archive_index))
        stage="complete-member-census";inventory,selected=census(archive,c,args.output)
        inventory_raw=encoded(inventory);inventory_local=args.output/"complete-member-inventory.json"
        if c["inspection"]["kind"]=="repository-reconciliation-failure":
            need(len(inventory_raw)<=c["limits"]["inventory_bytes"],"BOUNDED_COMPLETE_MEMBER_INVENTORY")
        fresh(inventory_local,inventory_raw)
        inventory_descriptor=publisher.text_parts(inventory_local,identity(inventory_raw),"inventory")
        stage="complete-public-report-and-census-joins"
        report,decoded=report_scope(selected,inventory,c,args.output)
        after={name:identity(regular(HERE/name,131072)) for name in control["files"]}
        need(after==before,"ALL_RUNTIME_INPUTS_LITERAL_AFTER_CENSUS");fresh(args.output/"source-after.json",encoded(after))
        stage="bounded-complete-UTF8-diagnostic-custody"
        bundle_path=args.output/"diagnostic-bundle.utf8"
        bundle_pin,bundle_members=diagnostic_bundle(selected,decoded,bundle_path,c)
        bundle_descriptor=publisher.text_parts(bundle_path,bundle_pin,"diagnostics")
        diagnostic_index={"schema":SCHEMA+".diagnostic-bundle.v1","body":bundle_descriptor,
                          "members":bundle_members,"member_count":len(bundle_members),
                          "original_runner_status":report["original_runner_status"],
                          "complete_byte_inverse":True,"payload_execution":False}
        index_raw=encoded(diagnostic_index);fresh(args.output/"diagnostic-index.json",index_raw)
        diagnostic_index_pin=publisher.add("diagnostic-index.json",index_raw)
        records={"Root-INPUT.json":control_raw,"owned-cases.json":cases_raw,
                 "source-identities.json":encoded({"before":before,"after":after}),
                 "original-artifact-metadata.json":meta_raw,"public-report-joins.json":encoded(report)}
        record_rows={name:publisher.add(name,raw) for name,raw in sorted(records.items())}
        catalog={"schema":SCHEMA+".catalog.v1","original":c["original"],"current_job":context,
                 "original_archive":archive_pin,"archive_index":archive_index_pin,
                 "archive_parts":parts,"complete_chunk_inverse":True,
                 "all_original_members_hashed":True,"all_original_member_CRCs_checked":True,
                 "inventory":inventory_descriptor,"diagnostic_index":diagnostic_index_pin,
                 "diagnostic_bundle":bundle_descriptor,"diagnostic_member_count":len(bundle_members),
                 "records":record_rows,"original_report_scope":report,"current_owned_cases":case_pin,
                 "all_selected_original_diagnostics_exported":True,
                 "original_test_failure_preserved":c["inspection"]["kind"]=="repository-unittest-failure",
                 "original_derivation_failure_preserved":c["inspection"]["kind"]=="repository-reconciliation-failure",
                 "binary_after_index_access":"The complete original after.index is preserved in the exact original archive and authenticated by its full member identity. No standalone text decoding is asserted.",
                 "map_updated":False,"public_validator_executed":False,"production_INPUT":None,
                 "current_owner":None,"native_acceptance":False,"payload_execution":False,
                 "private_restore":False,"ref_updates":0}
        catalog_raw=encoded(catalog);catalog_pin=publisher.add("catalog.json",catalog_raw)
        fresh(args.output/"catalog.json",catalog_raw)
        stage="detached-custody-commit";publication=publisher.commit_tree(control)
        publication.update(catalog=catalog_pin,archive=archive_pin,parts=len(parts),
                           regular_members=inventory["regular_members"],
                           stale_rows=report["stale_rows"],undeclared_current_files=report["undeclared_current_files"])
        fresh(args.output/"publication.json",encoded(publication))
        total=sum(f.stat().st_size for f in args.output.iterdir() if f.is_file())
        need(total<=c["limits"]["local_disk_bytes"],"BOUNDED_LOCAL_RECOVERY_STORAGE")
        stage="complete";status=("PASS_PUBLIC_RECONCILIATION_FAILURE_DATA_CUSTODY_ONLY"
             if c["inspection"]["kind"]=="repository-reconciliation-failure" else
             "PASS_PUBLIC_UNITTEST_FAILURE_DATA_CUSTODY_ONLY");code=0
    except BaseException as exc:status=safe_error(exc)
    finally:
        signal.alarm(0)
        terminal={"schema":SCHEMA+".terminal.v1","status":status,"exit_code":code,"stage":stage,
                  "original_archive":archive_pin,"complete_publication":publication,
                  "network_counts":network.counts if network else {},"original_archive_retained":"original.zip",
                  "custody_progress":None if publisher is None else {"blobs":publisher.blobs,"tree":publisher.tree,"commit":publisher.commit},
                  "fallback":"Always upload the complete retained original ZIP and all recovery evidence. Never reacquire the original automatically.",
                  "ref_updates":0,"payload_execution":False,"private_restore":False,
                  "current_owner":None,"production_INPUT":None,"native_acceptance":False}
        fresh(args.output/"terminal.json",encoded(terminal))
        print(json.dumps({"status":status,"stage":stage,"terminal":identity(encoded(terminal)),"publication":publication,
                          "original_requests":network.counts.get("original_zip",0) if network else 0,
                          "ref_updates":0,"native_acceptance":False},sort_keys=True),flush=True)
    return code
if __name__=="__main__":raise SystemExit(main())
