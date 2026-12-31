#!/usr/bin/env python3
"""Review candidate: exact original maintenance publication by normal Git.
No remote operation occurs on import. Root owns activation of this controller.
The single permitted push changes fifteen non-workflow leaves; it does not run
maintenance or Lean. A later normal Root workflow-only activation is separate.
"""
from __future__ import annotations
import argparse
import base64
import copy
import hashlib
import http.client
import io
import json
import os
from pathlib import Path
import re
import resource
import selectors
import signal
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from native_common import atomic_json, identity, require, unique_json, VerificationError
from guard import load_activation, read_exact_tree_file
import stage_one_exact_blob as original

BASE = "7c912ad86cb8cb8c44b96c47d200cf54b3ec6ec9"
REPOSITORY = "taco-jpg/p196-algorithm"
REF = "refs/heads/research/direct196-terminal-three-5c8c"
REMOTE = "https://github.com/taco-jpg/p196-algorithm.git"
PACKET = "research/checkpoints/direct196-5c8c/terminal-three-ci"
WORKFLOW = ".github/workflows/p196-terminal-three.yml"
PLAN_KEY = "ordinary_git_publication"
HEX40 = re.compile(r"[0-9a-f]{40}")
OUTPUT_CAP = 4 * 1024 * 1024
WALL_SECONDS = 1200
LIMITS = {"wall_seconds":1200, "cpu_seconds":300, "memory_bytes":805306368,
          "file_bytes":134217728, "git_output_bytes":4194304,
          "new_object_bytes":134217728, "git_threads":1}
TARGET_PATHS = frozenset({
    "docs/ARCHIVE_CONTENTS.md", "docs/FILE_INDEX.md",
    "docs/FORMALIZATION_BACKLOG.md", "docs/audit/checkpoint_inventory.tsv",
    "docs/audit/external_links.tsv", "docs/audit/reference_audit.json",
    "docs/catalog/archives.csv.gz", "docs/catalog/duplicates.json",
    "docs/catalog/files.csv", "docs/catalog/projects.json",
    "docs/catalog/sources.json", "docs/catalog/summary.json",
    "docs/REFERENCE_DISPOSITIONS.json",
    PACKET + "/history/reference-contexts/run4-literal-provenance.json",
    PACKET + "/guard.py",
})
EVIDENCE_NAMES = ("BOOTSTRAP.json", "ACTIVATION.detached.json",
    "ACTIVATION_BINDING.json", "PURE_CHECKS.json", "GIT_PUBLICATION.json",
    "TREE_COMMIT_PREDICTION.json", "PRE_PUSH_HOOK.json", "COLLECTION.json")
SAFE_PHASES = frozenset({"START","ACTIVATION","PURE_CHECKS","ORIGINAL_BYTES",
    "TREE_COMMIT","LEASE","PUSH","REMOTE_READBACK","COMPLETE"})
IDENTITY_NAME = "P196 Original Artifact Publisher <p196-original-artifacts@users.noreply.github.com>"

def pin_only(row):
    return {k: row[k] for k in ("bytes","sha256","git_blob")}

def write_private(path, raw):
    original.private_write(Path(path), raw)

def save(path, value):
    atomic_json(Path(path), value)

def tighten():
    for kind, cap in ((resource.RLIMIT_AS,LIMITS["memory_bytes"]),
            (resource.RLIMIT_CPU,LIMITS["cpu_seconds"]),
            (resource.RLIMIT_FSIZE,LIMITS["file_bytes"]),
            (resource.RLIMIT_CORE,0)):
        soft,hard=resource.getrlimit(kind)
        h=cap if hard==resource.RLIM_INFINITY else min(hard,cap)
        s=cap if soft==resource.RLIM_INFINITY else min(soft,cap)
        resource.setrlimit(kind,(min(s,h),h))
    if hasattr(os,"sched_getaffinity"):
        allowed=os.sched_getaffinity(0)
        require(bool(allowed),"No allowed CPU")
        os.sched_setaffinity(0,{min(allowed)})

def safe_git_text(raw, token=""):
    text=raw.decode("utf-8","replace")
    secrets=[token,base64.b64encode(("x-access-token:"+token).encode()).decode()] if token else []
    for secret in secrets:
        if secret:
            text=text.replace(secret,"[REDACTED]")
    text="".join(c if c in "\n\t" or 32<=ord(c)<=126 else "?" for c in text)
    return text[:8192]

def git_env(token=None, push_hook=None):
    env={key:os.environ[key] for key in ("PATH","LANG","LC_ALL","TMPDIR")
         if key in os.environ}
    env.update({"GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
                "GIT_TERMINAL_PROMPT":"0","GIT_ASKPASS":"/bin/false",
                "GIT_OPTIONAL_LOCKS":"0"})
    settings=[
        ("credential.helper",""),("http.followRedirects","false"),
        ("protocol.allow","never"),("protocol.https.allow","always"),
        ("pack.threads","1"),("pack.window","0"),
        ("pack.deltaCacheSize","16777216"),("push.followTags","false")]
    if push_hook is not None:
        require(Path(push_hook).is_absolute(),"Hook path must be absolute")
        settings.append(("core.hooksPath",str(push_hook)))
    if token is not None:
        require(token and token==token.strip() and "\n" not in token
                and "\r" not in token and len(token)<=10000,"Invalid ephemeral token")
        auth=base64.b64encode(("x-access-token:"+token).encode()).decode()
        settings.append(("http.https://github.com/.extraheader","AUTHORIZATION: basic "+auth))
    env["GIT_CONFIG_COUNT"]=str(len(settings))
    for i,(key,value) in enumerate(settings):
        env["GIT_CONFIG_KEY_"+str(i)]=key
        env["GIT_CONFIG_VALUE_"+str(i)]=value
    return env

def git_call(root, args, deadline, token=None, cap=OUTPUT_CAP, seconds=120, push_hook=None):
    require(isinstance(args,list) and args and all(isinstance(s,str) for s in args),
            "Invalid Git command")
    limit=min(deadline,time.monotonic()+seconds)
    require(limit>time.monotonic(),"Git deadline elapsed")
    proc=subprocess.Popen(["git","-C",str(root),*args],stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=git_env(token,push_hook),
        start_new_session=True)
    buffers={"stdout":bytearray(),"stderr":bytearray()}
    selector=selectors.DefaultSelector()
    for pipe,name in ((proc.stdout,"stdout"),(proc.stderr,"stderr")):
        os.set_blocking(pipe.fileno(),False)
        selector.register(pipe,selectors.EVENT_READ,name)
    try:
        while selector.get_map():
            left=limit-time.monotonic()
            require(left>0,"Git command exceeded deadline")
            for key,_ in selector.select(min(left,0.5)):
                data=os.read(key.fileobj.fileno(),65536)
                if not data:
                    selector.unregister(key.fileobj)
                    continue
                buffers[key.data].extend(data)
                require(sum(len(v) for v in buffers.values())<=cap,"Git output bound exceeded")
        code=proc.wait(timeout=max(0.01,limit-time.monotonic()))
        return code,bytes(buffers["stdout"]),bytes(buffers["stderr"])
    except BaseException:
        if proc.poll() is None:
            os.killpg(proc.pid,signal.SIGKILL)
            proc.wait()
        raise
    finally:
        selector.close()
        proc.stdout.close()
        proc.stderr.close()

def git_ok(root,args,deadline,cap=OUTPUT_CAP):
    code,out,err=git_call(root,args,deadline,cap=cap)
    require(code==0,"Required local Git command failed: "+args[0])
    return out

def typed_id(kind, raw):
    return hashlib.sha1(kind.encode()+b" "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def parse_tree(raw):
    rows={}
    offset=0
    while offset<len(raw):
        end=raw.index(b"\0",offset)
        mode,name=raw[offset:end].split(b" ",1)
        require(mode in (b"40000",b"100644",b"100755",b"120000",b"160000")
                and name and b"/" not in name and name not in rows,"Invalid original tree")
        finish=end+21
        require(finish<=len(raw),"Truncated tree object")
        rows[name]=(mode,raw[end+1:finish].hex())
        offset=finish
    require(offset==len(raw),"Tree trailing bytes")
    return rows

def tree_bytes(rows):
    keys=sorted(rows,key=lambda name:name+(b"/" if rows[name][0]==b"40000" else b""))
    return b"".join(rows[name][0]+b" "+name+b"\0"+bytes.fromhex(rows[name][1])
                    for name in keys)

def build_commit(tree,parent,recipe):
    require(HEX40.fullmatch(tree) and HEX40.fullmatch(parent),"Invalid commit object link")
    actor=recipe["author"]
    require(actor==IDENTITY_NAME and recipe["committer"]==actor
            and recipe["timezone"]=="+0000" and type(recipe["timestamp"]) is int,
            "Unreviewed commit identity")
    require(isinstance(recipe["message"],str) and recipe["message"].endswith("\n")
            and "\x00" not in recipe["message"],"Commit message format")
    stamp=str(recipe["timestamp"])+" +0000"
    return ("tree "+tree+"\nparent "+parent+"\nauthor "+actor+" "+stamp+
            "\ncommitter "+actor+" "+stamp+"\n\n"+recipe["message"]).encode("utf-8")


EXPECTED_PLAN_SHA256 = "b0138b83acd5338773b1bad40def823528297bbe5e3b317935324c0293192868"

def canonical_plan(plan):
    return json.dumps(plan,sort_keys=True,separators=(",",":"),
                      ensure_ascii=True,allow_nan=False).encode("ascii")

def verify_plan(plan):
    require(hashlib.sha256(canonical_plan(plan)).hexdigest()==EXPECTED_PLAN_SHA256,
            "Exact reviewed publication plan differs")
    require(plan["schema"]=="p196.original-maintenance.normal-git-publication.v1"
            and plan["repository"]==REPOSITORY and plan["ref"]==REF
            and plan["activation_base"]==BASE,"Publication context differs")
    require(plan["publish_parent"]=="ACTUAL_GUARD_VERIFIED_GITHUB_SHA"
            and plan["limits"]==LIMITS,"Publication boundary differs")
    rows=plan["targets"]
    require(isinstance(rows,list) and len(rows)==15
            and {r["path"] for r in rows}==TARGET_PATHS,"Exact15 paths differ")
    require(WORKFLOW not in TARGET_PATHS
            and all(r["mode"]=="100644" for r in rows),"Workflow/mode out of scope")
    for row in rows:
        original.shape_pin(pin_only(row),64*1024*1024)
        old=row["old"]
        require(old is None or (set(old)=={"mode","git_blob"}
                and old["mode"]=="100644"
                and HEX40.fullmatch(old["git_blob"])),"Original leaf pin differs")
    member=plan["original_member"]
    require(member["path"]=="docs/catalog/sources.json"
            and pin_only(member)==original.MEMBER,"Original member differs")
    require(pin_only(next(r for r in rows if r["path"]==member["path"]))==original.MEMBER,
            "Original member target differs")
    require(plan["push"]=={
        "attempts_max":1,"force":False,"new_ref":False,"remote":REMOTE,
        "precheck_exact_ref":True,"postcheck_exact_ref":True,
        "automatic_retry":False,"pre_push_hook":{
            "reviewed":True,"exact_one_update":True,
            "expected_old":"ACTUAL_GUARD_VERIFIED_GITHUB_SHA",
            "expected_new":"LOCALLY_COMPUTED_EXACT15_CHILD",
            "expected_ref":REF,"expected_remote":REMOTE,
            "no_force_with_lease":True}},"Normal single-push boundary differs")
    require(plan["Git_blob_POST"]==plan["maintenance_actions"]==
            plan["native_actions"]==plan["provider_actions"]==0,"Unexpected action")
    return rows

def pure_checks(plan,evidence):
    result={"schema":"p196.normal-git.pure-checks.v1",
            "network_actions":0,"post_actions":0,"ref_mutations":0,
            "native_actions":0,"checks":[]}
    def check(name,value):
        result["checks"].append({"name":name,"passed":bool(value)})
        save(evidence/"PURE_CHECKS.json",result)
        require(value,"Pure check failed: "+name)
    buffer=io.StringIO()
    suite=unittest.defaultTestLoader.loadTestsFromName("test_original_blob_transport")
    legacy=unittest.TextTestRunner(stream=buffer,verbosity=2).run(suite)
    result["original9"]={"tests":legacy.testsRun,"failures":len(legacy.failures),
                         "errors":len(legacy.errors),"skips":len(legacy.skipped),
                         "output_pin":identity(buffer.getvalue().encode()),
                         "bounded_actual_output":buffer.getvalue()[:16384]}
    check("All9 original transport tests pass",
          legacy.testsRun==9 and not legacy.failures and not legacy.errors
          and not legacy.skipped)
    verify_plan(plan)
    check("Whole publication plan bound",True)
    rows={b"a":(b"100644","11"*20),b"a.txt":(b"100644","22"*20),
          b"a0":(b"100644","33"*20),b"dir":(b"40000","44"*20)}
    raw=tree_bytes(rows)
    check("Tree byte roundtrip",parse_tree(raw)==rows)
    ordered={b"a":(b"40000","11"*20),b"a.txt":(b"100644","22"*20)}
    check("Git tree slash order",
          tree_bytes(ordered).startswith(b"100644 a.txt\0"))
    bad=copy.deepcopy(plan)
    bad["targets"][0]["path"]=WORKFLOW
    rejected=False
    try:
        verify_plan(bad)
    except Exception:
        rejected=True
    check("Out-of-scope workflow rejected",rejected)
    bad=copy.deepcopy(plan)
    bad["push"]["force"]=True
    rejected=False
    try:
        verify_plan(bad)
    except Exception:
        rejected=True
    check("Force drift rejected",rejected)
    token="TEST_ONLY_NOT_A_CREDENTIAL_65F3D"
    encoded=base64.b64encode(("x-access-token:"+token).encode()).decode()
    safe=safe_git_text(("remote "+token+" "+encoded).encode(),token)
    check("Both credential forms redacted",token not in safe and encoded not in safe)
    commit=build_commit("12"*20,"34"*20,plan["commit_recipe"])
    check("Commit exact one parent",
          commit.split(b"\n\n",1)[0].count(b"\nparent ")==1
          and commit.startswith(b"tree "+b"12"*20+b"\nparent "+b"34"*20+b"\n"))
    check("Push exact single ordinary ref",
          push_args("56"*20)==["push","--porcelain","--no-force","--no-follow-tags",REMOTE,
                                "56"*20+":"+REF])
    import git_publication_pre_push as hook
    binding={"schema":"p196.exact15.pre-push-binding.v1","parent":"12"*20,
             "candidate":"34"*20,"ref":REF,"url":REMOTE,
             "exact_updates":1,"force":False}
    line=("34"*20+" "+"34"*20+" "+REF+" "+"12"*20+"\n").encode()
    check("Exact pre-push update accepted",
          hook.validate_update(binding,[REMOTE,REMOTE],line)["updates"]==1)
    bad_inputs=[
        ("Changed remote old rejected",line.replace(("12"*20).encode(),("56"*20).encode())),
        ("Changed remote new rejected",line.replace(("34"*20).encode(),("56"*20).encode())),
        ("Different ref rejected",line.replace(REF.encode(),b"refs/heads/main")),
        ("Multiple updates rejected",line+line),
        ("Deletion rejected",line.replace(("34"*20).encode(),b"0"*40)),
    ]
    for label,bad_line in bad_inputs:
        rejected=False
        try:
            hook.validate_update(binding,[REMOTE,REMOTE],bad_line)
        except Exception:
            rejected=True
        check(label,rejected)
    rejected=False
    try:
        hook.validate_update(binding,["origin",REMOTE],line)
    except Exception:
        rejected=True
    check("Unreviewed remote name rejected",rejected)
    result["status"]="PASS"
    result["passed"]=len(result["checks"])
    result["failed"]=0
    return result

def get_reviewed_blob(row, token, deadline, allowed):
    pin=pin_only(row)
    require(pin["git_blob"] in allowed,"GET outside reviewed15 targets")
    require(pin["bytes"]<=16*1024*1024,"Ordinary GET target too large")
    conn=original.connection(deadline)
    data=bytearray()
    try:
        conn.request("GET",original.BLOB_ENDPOINT+"/"+pin["git_blob"],
            headers=original.headers(token,"application/vnd.github.raw+json"))
        response=conn.getresponse()
        original.validate_response(response,200,pin["bytes"])
        original.read_response(response,conn,pin["bytes"],deadline,data.extend)
    finally:
        conn.close()
    original.exact(data,pin,"Reviewed complete target blob differs")
    return bytes(data)

def put_object(root, work, kind, raw, deadline):
    oid=typed_id(kind,raw)
    path=work/(kind+"-"+oid)
    if not path.exists():
        write_private(path,raw)
    else:
        require(path.is_file() and not path.is_symlink()
                and path.read_bytes()==raw,"Private object path differs")
    got=git_ok(root,["hash-object","-t",kind,"--no-filters","-w","--",str(path)],
               deadline,cap=65536).decode("ascii").strip()
    require(got==oid,"Git object identity differs")
    return oid

def patch_tree(root,work,old_sha,changes,deadline,trace,prefix=""):
    raw=git_ok(root,["cat-file","tree",old_sha],deadline) if old_sha else b""
    require(not old_sha or typed_id("tree",raw)==old_sha,"Original tree identity")
    original_rows=parse_tree(raw)
    rows=dict(original_rows)
    groups={}
    for path,row in changes.items():
        first,slash,rest=path.partition("/")
        require(first and first not in (".",".."),"Invalid relative target")
        groups.setdefault(first,[]).append((rest if slash else None,row))
    for first,entries in groups.items():
        key=first.encode("utf-8")
        if all(rest is None for rest,_ in entries):
            require(len(entries)==1,"Repeated target leaf")
            row=entries[0][1]
            old=original_rows.get(key)
            wanted=None if row["old"] is None else (row["old"]["mode"].encode(),
                                                   row["old"]["git_blob"])
            require(old==wanted,"Exact original target mode/blob differs: "+row["path"])
            rows[key]=(b"100644",row["git_blob"])
        else:
            require(all(rest is not None for rest,_ in entries),"File/directory collision")
            old=original_rows.get(key)
            require(old is None or old[0]==b"40000","Expected original directory")
            child=patch_tree(root,work,None if old is None else old[1],
                {rest:row for rest,row in entries},deadline,trace,prefix+first+"/")
            rows[key]=(b"40000",child)
    selected=tree_bytes(rows)
    oid=put_object(root,work,"tree",selected,deadline)
    require(len(trace)<64,"Changed tree count exceeded")
    trace.append({"path":prefix,"old":old_sha,"new":oid,
                  "bytes":len(selected),"sha256":hashlib.sha256(selected).hexdigest(),
                  "original_entries":len(original_rows),"selected_entries":len(rows)})
    return oid

def push_args(commit):
    require(HEX40.fullmatch(commit),"Invalid selected commit")
    return ["push","--porcelain","--no-force","--no-follow-tags",REMOTE,commit+":"+REF]

def remote_ref(root, token, deadline):
    code,out,err=git_call(root,["ls-remote","--exit-code","--refs",REMOTE,REF],
                         deadline,token=token,cap=65536,seconds=120)
    require(code==0,"Remote ref read failed")
    lines=out.decode("ascii","strict").splitlines()
    require(len(lines)==1,"Exact existing remote ref is required")
    sha,name=lines[0].split("\t")
    require(name==REF and HEX40.fullmatch(sha),"Remote ref identity differs")
    return sha

def check_changed_leaves(root,parent,commit,targets,deadline):
    raw=git_ok(root,["diff-tree","--no-commit-id","--raw","-r","-z","--no-renames",
                     "--no-abbrev",parent,commit,"--"],deadline,cap=262144)
    fields=raw.split(b"\0")
    if fields[-1:]==[b""]:
        fields.pop()
    require(len(fields)==2*len(targets),"Exact15 diff record count differs")
    observed={}
    for i in range(0,len(fields),2):
        header=fields[i].decode("ascii")
        path=fields[i+1].decode("utf-8")
        require(header.startswith(":") and path not in observed,"Invalid exact diff")
        oldmode,newmode,oldsha,newsha,status=header[1:].split()
        require(status in ("A","M") and newmode=="100644","Unexpected diff operation")
        observed[path]={"old":None if oldmode=="000000" else
                        {"mode":oldmode,"git_blob":oldsha},
                        "new":{"mode":newmode,"git_blob":newsha}}
    require(set(observed)==TARGET_PATHS,"Whole diff path scope differs")
    for row in targets:
        require(observed[row["path"]]=={"old":row["old"],
            "new":{"mode":"100644","git_blob":row["git_blob"]}},"Whole exact leaf diff differs")
    require(WORKFLOW not in observed,"Workflow mutation is prohibited in this job")
    return observed



def private_evidence(path):
    path=Path(path)
    base=Path(os.environ["RUNNER_TEMP"])
    require(base.is_absolute() and base.is_dir() and not base.is_symlink(),
            "Invalid runner temporary directory")
    require(path==base/"terminal-original-git-publication",
            "Unexpected publication evidence directory")
    require(path.is_dir() and not path.is_symlink()
            and stat.S_IMODE(path.stat().st_mode)==0o700,
            "Private evidence directory differs")
    return path

def alarm_expired(signum,frame):
    raise TimeoutError("Publication wall limit reached")

def verify_local_context(root,head,deadline):
    require(git_ok(root,["rev-parse","HEAD"],deadline).decode().strip()==head,
            "Checkout moved before publication")
    origin=git_ok(root,["remote","get-url","origin"],deadline).decode().strip()
    require(origin.rstrip("/") in (REMOTE,REMOTE[:-4]),"Unreviewed Git origin")
    code,out,err=git_call(root,["config","--get","core.hooksPath"],deadline,cap=65536)
    require(code==1 and not out,"Custom pre-existing Git hook path requires review")
    hook=Path(git_ok(root,["rev-parse","--git-path","hooks/pre-push"],
                     deadline).decode().strip())
    if not hook.is_absolute():
        hook=root/hook
    require(not hook.exists() and not hook.is_symlink(),
            "Existing pre-push hook requires separate review")
    require(not git_ok(root,["diff","--name-only","-z","HEAD","--"],deadline),
            "Tracked checkout changed")
    require(not git_ok(root,["ls-files","--others","--exclude-standard","-z"],
                       deadline),"Untracked checkout changed")

def make_hook(root,work,activation,head,selected_commit):
    path=PACKET+"/git_publication_pre_push.py"
    raw=read_exact_tree_file(root,path,activation["reviewed_files"][path])
    hookdir=work/"reviewed-hooks"
    hookdir.mkdir(mode=0o700)
    write_private(hookdir/"pre-push",raw)
    os.chmod(hookdir/"pre-push",0o755)
    binding={"schema":"p196.exact15.pre-push-binding.v1",
             "parent":head,"candidate":selected_commit,"ref":REF,
             "url":REMOTE,"exact_updates":1,"force":False}
    write_private(hookdir/"binding.json",
        (json.dumps(binding,sort_keys=True,indent=2)+"\n").encode())
    return hookdir

def stage(root,evidence):
    root=Path(root).resolve()
    evidence=private_evidence(evidence)
    os.umask(0o077)
    tighten()
    start=time.monotonic()
    deadline=start+WALL_SECONDS
    signal.signal(signal.SIGALRM,alarm_expired)
    signal.setitimer(signal.ITIMER_REAL,WALL_SECONDS)
    token=""
    receipt={
        "schema":"p196.original-maintenance.actual-git-publication.v1",
        "status":"STARTED_NO_REMOTE_WRITE","phase":"START",
        "repository":REPOSITORY,"ref":REF,"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
        "head":os.environ["GITHUB_SHA"],"original_member":original.MEMBER,
        "original_carrier":original.CARRIER,"original_layout":original.LAYOUT,
        "push_attempts":0,"automatic_retries":0,"Git_blob_POST":0,
        "ref_mutations":0,"local_git_object_write_calls":0,
        "native_actions":0,"maintenance_actions":0,"provider_actions":0,
        "source_regenerations":0,"original_gzip_recompressions":0,
        "workflow_file_changes_by_job":0,"workflow_dispatches":0,
        "limits":LIMITS,"verified_targets":[],"remote_before":None,
        "remote_immediately_before_push":None,"remote_after":None,
        "expected_after":None,
    }
    save(evidence/"GIT_PUBLICATION.json",receipt)
    def persist(phase,status=None):
        require(phase in SAFE_PHASES,"Unknown publication phase")
        receipt["phase"]=phase
        if status is not None:
            receipt["status"]=status
        receipt["elapsed_seconds"]=time.monotonic()-start
        save(evidence/"GIT_PUBLICATION.json",receipt)
    try:
        activation,binding=load_activation(root,evidence)
        require(activation["mode"]=="maintenance_only"
                and activation["base_commit"]==BASE
                and activation["parents"]==[BASE]
                and activation["event_before"]==BASE,
                "Publication activation base or mode differs")
        review=activation.get("independent_control_review")
        require(isinstance(review,dict) and review.get("status")=="PASS"
                and HEX40.fullmatch(review.get("map","")),
                "Actual distinct publication-controller PASS is required")
        head=binding["commit"]
        require(os.environ.get("GITHUB_WORKFLOW_REF")==
                REPOSITORY+"/"+WORKFLOW+"@"+REF,"Workflow ref differs")
        plan=activation[PLAN_KEY]
        targets=verify_plan(plan)
        require(plan["original_carrier"]==original.CARRIER["git_blob"]
                and plan["original_layout"]==original.LAYOUT["git_blob"],
                "Original codec inputs differ")
        receipt["activation"]=binding["manifest"]
        receipt["independent_control_review"]=review
        receipt["reviewed_plan_sha256"]=EXPECTED_PLAN_SHA256
        receipt["expected_before"]=head
        persist("ACTIVATION","ACTIVATION_BOUND_NO_REMOTE_WRITE")
        checks=pure_checks(plan,evidence)
        save(evidence/"PURE_CHECKS.json",checks)
        persist("PURE_CHECKS","ALL_ORIGINAL9_AND_GIT_PURE_CHECKS_PASS")
        token=os.environ.pop("GIT_PUBLICATION_TOKEN","")
        require(token and len(token)<=10000 and token==token.strip()
                and "\n" not in token and "\r" not in token,
                "Ephemeral job token is required")
        os.environ.pop("TERMINAL_ACTIONS_TOKEN",None)
        verify_local_context(root,head,deadline)
        before=remote_ref(root,token,deadline)
        receipt["remote_before"]=before
        require(before==head,"Existing ref moved before acquisition")
        persist("LEASE","EXACT_EXISTING_REF_CONFIRMED_NO_REMOTE_WRITE")

        work=Path(tempfile.mkdtemp(prefix="exact-git-maintenance-",dir=os.environ["RUNNER_TEMP"]))
        os.chmod(work,0o700)
        layout_raw=original.get_exact_blob(original.LAYOUT,token,deadline)
        carrier_raw=original.get_exact_blob(original.CARRIER,token,deadline)
        raw,chunk_records=original.decode_member(layout_raw,carrier_raw)
        receipt["original_chunks"]=chunk_records
        receipt["original_chunk_count"]=len(chunk_records)
        receipt["original_member_complete"]=identity(raw)
        require(put_object(root,work,"blob",raw,deadline)==original.MEMBER["git_blob"],
                "Original Git member identity differs")
        receipt["local_git_object_write_calls"]+=1
        receipt["verified_targets"].append({"path":"docs/catalog/sources.json",
                                            **identity(raw)})
        del layout_raw,carrier_raw,raw
        allowed={r["git_blob"] for r in targets
                 if r["git_blob"]!=original.MEMBER["git_blob"]}
        total=sum(r["bytes"] for r in targets)
        require(total<=LIMITS["new_object_bytes"],"New target bytes exceed bound")
        for row in targets:
            if row["git_blob"]==original.MEMBER["git_blob"]:
                continue
            raw=get_reviewed_blob(row,token,deadline,allowed)
            require(put_object(root,work,"blob",raw,deadline)==row["git_blob"],
                    "Ordinary target Git object differs")
            receipt["local_git_object_write_calls"]+=1
            receipt["verified_targets"].append({"path":row["path"],**identity(raw)})
            del raw
        require(len(receipt["verified_targets"])==15,"Missing verified targets")
        receipt["target_raw_bytes"]=total
        persist("ORIGINAL_BYTES","ALL15_ORIGINAL_SELECTED_BYTES_HASHED_LOCALLY")
        old_tree=git_ok(root,["rev-parse","HEAD^{tree}"],deadline).decode().strip()
        require(HEX40.fullmatch(old_tree),"Invalid original root tree")
        trace=[]
        selected_tree=patch_tree(root,work,old_tree,
            {r["path"]:r for r in targets},deadline,trace)
        commit_raw=build_commit(selected_tree,head,plan["commit_recipe"])
        selected_commit=put_object(root,work,"commit",commit_raw,deadline)
        receipt["local_git_object_write_calls"]+=len(trace)+1
        require(total+sum(t["bytes"] for t in trace)+len(commit_raw)
                <=LIMITS["new_object_bytes"],"New full object closure exceeds bound")
        observed=check_changed_leaves(root,head,selected_commit,targets,deadline)
        prediction={
            "schema":"p196.original-maintenance.actual-prepush-prediction.v1",
            "status":"COMPUTED_LOCALLY_BEFORE_ANY_PUSH","run_id":receipt["run_id"],
            "activation_head":head,"activation_manifest":binding["manifest"],
            "exact_plan_sha256":EXPECTED_PLAN_SHA256,"before_tree":old_tree,
            "after_tree":selected_tree,"after_commit":selected_commit,
            "sole_parent":head,"raw_commit":commit_raw.decode("utf-8"),
            "raw_commit_sha256":hashlib.sha256(commit_raw).hexdigest(),
            "raw_commit_bytes":len(commit_raw),"tree_changes":trace,
            "leaf_changes":observed,"changed_paths":15,
            "workflow_changed":False,"source_status_changes":0,
        }
        save(evidence/"TREE_COMMIT_PREDICTION.json",prediction)
        receipt["expected_after"]=selected_commit
        receipt["expected_after_tree"]=selected_tree
        receipt["prediction"]=identity((evidence/"TREE_COMMIT_PREDICTION.json").read_bytes())
        hookdir=make_hook(root,work,activation,head,selected_commit)
        receipt["pre_push_hook"]=identity((hookdir/"pre-push").read_bytes())
        receipt["pre_push_binding"]=identity((hookdir/"binding.json").read_bytes())
        persist("TREE_COMMIT","EXACT15_TREE_AND_SINGLE_PARENT_COMMIT_VERIFIED")
        verify_local_context(root,head,deadline)
        current=remote_ref(root,token,deadline)
        receipt["remote_immediately_before_push"]=current
        require(current==head,"Existing ref moved before the single push")
        persist("LEASE","EXACT_LEASE_CONFIRMED_IMMEDIATELY_BEFORE_PUSH")
        receipt["push_attempts"]=1
        receipt["ref_mutations"]=None
        receipt["push_argv"]=push_args(selected_commit)
        persist("PUSH","ONE_NORMAL_PUSH_ENTERED_OUTCOME_NOT_YET_KNOWN")
        push_error=None
        try:
            code,out,err=git_call(root,push_args(selected_commit),deadline,
                                 token=token,seconds=600,push_hook=hookdir)
            receipt["push_exit_code"]=code
            receipt["push_stdout"]={"bytes":len(out),
                "sha256":hashlib.sha256(out).hexdigest(),
                "safe_excerpt":safe_git_text(out,token)}
            receipt["push_stderr"]={"bytes":len(err),
                "sha256":hashlib.sha256(err).hexdigest(),
                "safe_excerpt":safe_git_text(err,token)}
        except BaseException as error:
            push_error=type(error).__name__
            receipt["push_transport_exception_type"]=push_error
        save(evidence/"GIT_PUBLICATION.json",receipt)
        if (hookdir/"receipt.json").exists():
            hook_raw=original.read_regular(hookdir/"receipt.json",32768)
            save(evidence/"PRE_PUSH_HOOK.json",unique_json(hook_raw))
            receipt["actual_pre_push_hook"]=identity(hook_raw)
        after=remote_ref(root,token,deadline)
        receipt["remote_after"]=after
        receipt["ref_mutations"]=1 if after==selected_commit else (
            0 if after==head and receipt.get("push_exit_code",0)!=0 else None)
        persist("REMOTE_READBACK","REMOTE_REF_READ_AFTER_SINGLE_PUSH")
        require(after==selected_commit,"Exact published commit not confirmed")
        require(push_error is None and receipt.get("push_exit_code")==0,
                "Push terminal result not successful; no automatic retry")
        hook_value=unique_json(original.read_regular(hookdir/"receipt.json",32768))
        require(hook_value["status"]=="PASS_EXACT_EXPECTED_OLD_NEW_EXISTING_REF"
                and hook_value["expected_old"]==head
                and hook_value["expected_new"]==selected_commit
                and hook_value["ref"]==REF and hook_value["remote"]==REMOTE
                and hook_value["updates"]==1 and hook_value["force"] is False,
                "Actual pre-push exact lease receipt is required")
        readback=original.get_exact_blob(original.MEMBER,token,deadline)
        receipt["original_member_remote_readback"]=identity(readback)
        require(receipt["original_member_remote_readback"]==original.MEMBER,
                "Whole original member remote readback differs")
        del readback
        receipt["GITHUB_TOKEN_push_workflow_events"]=(
            "No workflow run is expected from this token push; Root activation is separate.")
        persist("COMPLETE","GIT_PUBLICATION_CONFIRMED_WHOLE_MEMBER_READBACK_VERIFIED")
        return 0
    except BaseException as error:
        receipt["failure_type"]=type(error).__name__
        receipt["failure_phase"]=receipt["phase"]
        if isinstance(error,(VerificationError,original.StageError)):
            receipt["bounded_check_diagnostic"]=safe_git_text(str(error).encode(),token)
        if receipt.get("remote_after")==receipt.get("expected_after") and receipt.get("expected_after"):
            receipt["status"]="EXPECTED_COMMIT_OBSERVED_BUT_FINAL_GATE_INCOMPLETE"
        elif receipt["push_attempts"]:
            receipt["status"]="PUSH_OUTCOME_PRESERVED_NO_AUTOMATIC_RETRY"
        else:
            receipt["status"]="FAILED_BEFORE_ANY_PUSH"
        receipt["elapsed_seconds"]=time.monotonic()-start
        save(evidence/"GIT_PUBLICATION.json",receipt)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        token=""


def collect(evidence):
    evidence=private_evidence(evidence)
    record={"schema":"p196.original-maintenance.git-receipt-collection.v1",
            "run_id":os.environ["GITHUB_RUN_ID"],"head":os.environ["GITHUB_SHA"],
            "native_actions":0,"maintenance_actions":0,"Git_blob_POST":0,
            "ref_mutations_by_collection":0,"files":[]}
    workspaces=sorted(Path(os.environ["RUNNER_TEMP"]).glob("exact-git-maintenance-*"))
    require(len(workspaces)<=1,"Unexpected number of publication workspaces")
    if workspaces:
        work=workspaces[0]
        require(work.is_dir() and not work.is_symlink()
                and stat.S_IMODE(work.stat().st_mode)==0o700,
                "Unexpected publication workspace")
        hook=work/"reviewed-hooks"/"receipt.json"
        if hook.exists():
            hook_raw=original.read_regular(hook,32768)
            value=unique_json(hook_raw)
            require(value["schema"]=="p196.exact15.actual-pre-push.v1",
                    "Unexpected hook evidence")
            destination=evidence/"PRE_PUSH_HOOK.json"
            if destination.exists():
                require(destination.read_bytes()==hook_raw,"Hook evidence changed")
            else:
                write_private(destination,hook_raw)
    for name in EVIDENCE_NAMES:
        if name=="COLLECTION.json" or not (evidence/name).exists():
            continue
        raw=original.read_regular(evidence/name,512*1024)
        value=unique_json(raw)
        if name=="GIT_PUBLICATION.json":
            require(value["repository"]==REPOSITORY and value["ref"]==REF
                    and value["run_id"]==record["run_id"]
                    and value["head"]==record["head"]
                    and value["push_attempts"] in (0,1),"Receipt identity differs")
            require(all(value[k]==0 for k in ("automatic_retries","Git_blob_POST",
                    "native_actions","maintenance_actions","provider_actions",
                    "source_regenerations","original_gzip_recompressions",
                    "workflow_file_changes_by_job","workflow_dispatches")),
                    "Out-of-scope action in original receipt")
            record["publication_status"]=value["status"]
            record["push_attempts"]=value["push_attempts"]
            record["actual_remote_after"]=value.get("remote_after")
            record["actual_ref_mutations"]=value.get("ref_mutations")
        record["files"].append({"name":name,**identity(raw)})
    save(evidence/"COLLECTION.json",record)
    raw_total=0
    frame_total=0
    for name in EVIDENCE_NAMES:
        if not (evidence/name).exists():
            continue
        raw=original.read_regular(evidence/name,512*1024)
        raw_total+=len(raw)
        require(raw_total<=2*1024*1024,"Receipt set bound exceeded")
        pin=identity(raw)
        encoded=base64.b64encode(raw).decode("ascii")
        chunks=[encoded[i:i+3072] for i in range(0,len(encoded),3072)]
        meta={"name":name,**pin,"base64_characters":len(encoded),
              "chunks":len(chunks),"run_id":record["run_id"],"head":record["head"]}
        lines=["P196_GIT_MAINTENANCE_RECEIPT_BEGIN "+
               json.dumps(meta,sort_keys=True,separators=(",",":"))]
        lines.extend("P196_GIT_MAINTENANCE_RECEIPT_CHUNK "+
            json.dumps({"name":name,"index":i,"data":data},
                       sort_keys=True,separators=(",",":"))
            for i,data in enumerate(chunks))
        lines.append("P196_GIT_MAINTENANCE_RECEIPT_END "+
            json.dumps({"name":name,**pin},sort_keys=True,separators=(",",":")))
        frame_total+=sum(len(s.encode("utf-8"))+1 for s in lines)
        require(frame_total<=4*1024*1024,"Receipt log bound exceeded")
        for line in lines:
            print(line,flush=True)
    print("P196_GIT_MAINTENANCE_RECEIPT_SET "+
          json.dumps({"files":len(record["files"])+1,"raw_bytes":raw_total,
                      "frame_bytes":frame_total},sort_keys=True),flush=True)
    return 0

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("command",choices=("stage","collect"))
    parser.add_argument("--checkout",type=Path)
    parser.add_argument("--evidence",type=Path,required=True)
    args=parser.parse_args()
    if args.command=="collect":
        return collect(args.evidence)
    require(args.checkout is not None,"Exact checkout is required")
    return stage(args.checkout,args.evidence)

if __name__=="__main__":
    sys.exit(main())
