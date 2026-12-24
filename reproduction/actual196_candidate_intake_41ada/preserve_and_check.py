#!/usr/bin/env python3
"""Preserve completed readback receipts and syntax-check a dormant intake helper."""
import argparse, base64, gzip, hashlib, importlib.util, json, os
from pathlib import Path, PurePosixPath
import urllib.request
import zipfile

ARTIFACT_SHA = "5c7e08025771f8c3a97d3b0659eb05c1292cdcd7d1f0510bea1d969eaf382ca1"
HELPER_BLOB = "314f58a9028d6b3e00900b3cb07fa07345d37c40"
BRANCH = "research/41ada-saved-cnf21-readback"
PREFIX = "reproduction/actual196_saved_cnf21_41ada/results/raw_receipts/"
INTAKE_PREFIX = "reproduction/actual196_candidate_intake_41ada/"
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def encoded(x): return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def api(path, data=None, method=None):
    req=urllib.request.Request("https://api.github.com/repos/"+os.environ["GITHUB_REPOSITORY"]+"/"+path,
        data=None if data is None else json.dumps(data).encode(),
        method=method or ("GET" if data is None else "POST"),
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json",
                 "X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"})
    with urllib.request.urlopen(req,timeout=120) as response: return json.load(response)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--artifact",type=Path,required=True)
    ap.add_argument("--helper",type=Path,required=True)
    ap.add_argument("--base-payload",type=Path,required=True)
    ap.add_argument("--soundness-report",type=Path,required=True)
    a=ap.parse_args()
    need(__debug__,"Python assertions must remain enabled")
    raw=a.artifact.read_bytes()
    need(len(raw)==2703018 and sha(raw)==ARTIFACT_SHA,"Wrong completed readback artifact")
    top={"zip_readback.json","artifact_readback.json","archive_directory_restoration.json",
         "new_up_controls.json","unit_propagation_result.json"}
    summaries={"work/"+tag+".summary.json" for tag in ["bare","case0","case1","case2","case3"]}
    selected={}; members=[]
    with zipfile.ZipFile(a.artifact) as z:
        need(sum(x.file_size for x in z.infolist())<16*1024**2,"Unexpected artifact expansion")
        need(z.testzip() is None,"Readback artifact CRC failure")
        for info in z.infolist():
            if info.is_dir(): continue
            path=PurePosixPath(info.filename)
            need(not path.is_absolute() and ".." not in path.parts,"Unsafe artifact member")
            content=z.read(info)
            members.append({"path":info.filename,"bytes":len(content),"sha256":sha(content),"crc":info.CRC})
            if "cnf-readback/" not in info.filename: continue
            relative=info.filename.split("cnf-readback/",1)[1]
            if relative in top or relative in summaries or (relative.startswith("records/") and relative.endswith(".json")):
                need(relative not in selected,"Duplicate receipt")
                selected[relative]=content
    need(top|summaries <= set(selected),"Missing completed readback receipts")
    audit=json.loads(selected["artifact_readback.json"])
    need(audit["status"]=="PASS_EXACT_ZIP_CRC_SOURCE_ENCODING_AND_TERMINAL_AUDIT"
         and audit["artifact_sha256"]=="092f45a2fbd1b8efc393704e1862bb5f936ebaa2cfb3f486b3b2456492564cb1"
         and audit["terminal"]["total_clauses"]==17561575
         and audit["terminal"]["total_variables"]==328863,"Readback receipt scope differs")
    result=json.loads(selected["unit_propagation_result.json"])
    need(len(result["cases"])==5 and [x["assignments"] for x in result["cases"]]==[17556,18911,20626,19918,18626]
         and all(x["status"]=="NO_UNIT_CONFLICT_COMPUTED" for x in result["cases"])
         and result["solver_calls"]==0 and result["lean_verified"] is False,"Recorded unit result differs")
    source=a.helper.read_bytes()
    need(blob(source)==HELPER_BLOB,"Candidate intake helper changed")
    compile(source,str(a.helper),"exec")
    spec=importlib.util.spec_from_file_location("p196_dormant_candidate_intake",a.helper)
    helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper)
    terminal=json.loads(selected["records/terminal.json"])
    need(terminal["outcome"]=="UNSAT_COMPUTED_UNFORMALIZED","Wrong real negative control")
    try: helper.require_candidate_terminal(terminal)
    except ValueError as error:
        need("actual CANDIDATE_EXACT_CHECK_PASSED" in str(error),"Unexpected rejection")
    else: raise ValueError("Existing actual UNSAT terminal was accepted for candidate intake")
    exporter=gzip.decompress(base64.b64decode(a.base_payload.read_bytes()))
    need(sha(exporter)==helper.EXPORTER_SHA,"Original exporter bytes differ")
    need(sha(a.soundness_report.read_bytes())==helper.GATE_SHA,"Original canonical soundness receipt differs")
    prep={"schema":"p196-candidate-intake-preflight-v1","status":"PASS_SYNTAX_AND_REAL_UNSAT_REJECTION",
        "helper_git_blob":HELPER_BLOB,"helper_sha256":sha(source),"helper_bytes":len(source),
        "exporter_sha256":sha(exporter),"canonical_soundness_report_sha256":helper.GATE_SHA,
        "real_rejected_native_run":51579073824,"actual_candidate_supplied":False,
        "exporter_invoked":False,"lean_invocations":0,"solver_calls":0,
        "new_trajectories":0,"packet_status":"READY_FOR_A_REAL_EXACTLY_VALIDATED_CANDIDATE_ONLY"}
    readback={"schema":"p196-readback-receipt-preservation-v1","status":"PASS_EXACT_RECEIPT_COPY",
        "artifact":17766292788,"artifact_bytes":len(raw),"artifact_sha256":ARTIFACT_SHA,
        "members":members,"copied_receipts":{k:{"bytes":len(v),"sha256":sha(v)} for k,v in selected.items()},
        "query_audit_repeated":False,"unit_propagation_repeated":False,"solver_calls":0,"lean_invocations":0}
    files={PREFIX+k:v for k,v in selected.items()}
    files[PREFIX+"preservation.json"]=encoded(readback)
    files[INTAKE_PREFIX+"preflight_result.json"]=encoded(prep)
    need(os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH,"Wrong publication branch")
    expected=os.environ["GITHUB_SHA"]
    head=api("git/ref/heads/"+BRANCH)["object"]["sha"]
    need(head==expected,"Analysis branch advanced; do not overwrite")
    commit=api("git/commits/"+expected)
    entries=[]
    for path,content in sorted(files.items()):
        b=api("git/blobs",{"content":base64.b64encode(content).decode(),"encoding":"base64"})
        need(b["sha"]==blob(content),"Git blob readback identity differs")
        entries.append({"path":path,"mode":"100644","type":"blob","sha":b["sha"]})
    tree=api("git/trees",{"base_tree":commit["tree"]["sha"],"tree":entries})
    new=api("git/commits",{"message":"preserve exact completed CNF receipts and dormant candidate-intake preparation",
                         "tree":tree["sha"],"parents":[expected]})
    need(api("git/ref/heads/"+BRANCH)["object"]["sha"]==expected,"Analysis branch moved before publication")
    api("git/refs/heads/"+BRANCH,{"sha":new["sha"],"force":False},"PATCH")
    print(json.dumps({"status":"PUBLISHED_EXACT_RECEIPTS_AND_DORMANT_HELPER_PREFLIGHT",
          "commit":new["sha"],"receipt_files":len(selected),"intake":prep,"native_queries":0,"lean_invocations":0},indent=2))
if __name__=="__main__": main()
