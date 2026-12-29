#!/usr/bin/env python3
"""Preserve one completed native artifact. No proof commands or ref writes."""
import base64, hashlib, io, json, os, re, stat, time, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import PurePosixPath
REPO="taco-jpg/p196-algorithm"
BRANCH="p196-custody/f86-v163-recovery"
RUN=52454016810
HEAD="460ef868ec81edf4a688e6b62cbc10bb50179246"
ARTIFACT=18116851525
SIZE=15257530
SHA="13682580e04788078b619dea5dc80f2451f37c5676c87dc11535468d0e285341"
DEST="research/checkpoints/future17-native199"
TOKEN=os.environ["P196_EXPORT_TOKEN"]
API="https://api.github.com/repos/"+REPO
START=time.monotonic()
MAX=32*1024*1024
def require(value,message):
    if not value: raise RuntimeError(message)
def digest(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
      "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def raw_json(value):
    return (json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
AUTH=urllib.request.build_opener(NoRedirect())
def api(path,value=None):
    require(time.monotonic()-START<240,"Exporter time limit")
    require(path.startswith("/") and "?" not in path and ".." not in path,"Unsafe API path")
    req=urllib.request.Request(API+path,data=None if value is None else json.dumps(value).encode(),
      headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
      "X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json","User-Agent":"P196-fixed-artifact-export"})
    with AUTH.open(req,timeout=30) as response: data=response.read(MAX+1)
    require(len(data)<=MAX,"Oversized API response")
    return json.loads(data)
def fetch_archive():
    req=urllib.request.Request(API+"/actions/artifacts/"+str(ARTIFACT)+"/zip",
      headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
               "User-Agent":"P196-fixed-artifact-export"})
    try:
        with AUTH.open(req,timeout=30) as response: data=response.read(SIZE+1)
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),"Artifact download did not redirect")
        location=error.headers["Location"]
        parsed=urllib.parse.urlsplit(location)
        require(parsed.scheme=="https" and parsed.hostname and not parsed.username and not parsed.password,
                "Unsafe artifact redirect")
        # Authorization is intentionally omitted from the redirected request.
        with urllib.request.urlopen(urllib.request.Request(location,
             headers={"User-Agent":"P196-fixed-artifact-export"}),timeout=40) as response:
            data=response.read(SIZE+1)
    require(len(data)==SIZE and hashlib.sha256(data).hexdigest()==SHA,"Wrong original artifact bytes")
    return data
def main():
    require(os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_REF_NAME"]==BRANCH,"Wrong repository/branch")
    require(os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1","Only the single activated export")
    actual_head=os.environ["GITHUB_SHA"]
    require(re.fullmatch("[0-9a-f]{40}",actual_head),"Missing exporter commit")
    run=api("/actions/runs/"+str(RUN))
    require(run["head_sha"]==HEAD and run["conclusion"]=="success" and run["status"]=="completed","Wrong native run")
    metadata=api("/actions/artifacts/"+str(ARTIFACT))
    require(metadata["workflow_run"]["id"]==RUN and metadata["workflow_run"]["head_sha"]==HEAD,"Wrong artifact binding")
    require(metadata["size_in_bytes"]==SIZE and metadata["digest"]=="sha256:"+SHA and not metadata["expired"],"Wrong artifact metadata")
    archive=fetch_archive()
    members={}
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        for item in z.infolist():
            if item.is_dir(): continue
            path=PurePosixPath(item.filename)
            require(not path.is_absolute() and ".." not in path.parts and str(path)==item.filename and
                    item.filename not in members,"Unsafe ZIP name")
            require(not stat.S_ISLNK(item.external_attr>>16),"ZIP symlink")
            require(item.file_size<=MAX and sum(map(len,members.values()))+item.file_size<=MAX,"ZIP size limit")
            members[item.filename]=z.read(item)
    require(len(members)==29,"Unexpected native artifact inventory")
    report=json.loads(members["LEAN_VERIFICATION.json"])
    require(report["status"]=="PASS_LEAF_COMPILE_DEFAULT_REPLAY_FULL17_LITERAL_AUDIT" and
            report["leaf_accepted"] is True and report["canonical_pool_admission"] is False,"Wrong limited native success")
    require(report["github"]["GITHUB_SHA"]==HEAD and report["github"]["GITHUB_RUN_ID"]==str(RUN),"Receipt/run mismatch")
    require(report["source_queries_passed"]==2 and report["full_audit_queries_passed"]==4,"Incomplete query output")
    original={name:digest(data) for name,data in members.items()}
    redactions=[]
    text=members["LEAN_VERIFICATION.json"].decode("utf-8")
    for i,download in enumerate(report["downloads"]):
        value=download.get("resolved_url")
        if not isinstance(value,str): continue
        url=urllib.parse.urlsplit(value)
        if not (url.query or url.fragment): continue
        require(url.scheme=="https" and url.hostname=="release-assets.githubusercontent.com","Unexpected metadata URL")
        replacement=urllib.parse.urlunsplit((url.scheme,url.netloc,url.path,"",""))
        old_token,new_token=json.dumps(value),json.dumps(replacement)
        require(text.count(old_token)==1,"Ambiguous URL-only redaction")
        text=text.replace(old_token,new_token,1)
        redactions.append({"member":"LEAN_VERIFICATION.json","json_pointer":"/downloads/"+str(i)+"/resolved_url",
          "removed":"transient signed query and fragment only","original_url_sha256":hashlib.sha256(value.encode()).hexdigest(),
          "published_url":replacement})
    members["LEAN_VERIFICATION.json"]=text.encode()
    sanitized=json.loads(members["LEAN_VERIFICATION.json"])
    for i,download in enumerate(report["downloads"]):
        if any(r["json_pointer"]=="/downloads/"+str(i)+"/resolved_url" for r in redactions):
            download["resolved_url"]=sanitized["downloads"][i]["resolved_url"]
    require(report==sanitized,"Unexpected receipt modification")
    entries=[]
    manifest={"schema":"p196-native-artifact-preservation-v1","native_run_id":RUN,"native_commit":HEAD,
      "original_artifact_id":ARTIFACT,"original_artifact":{"bytes":SIZE,"sha256":SHA},
      "original_member_count":len(members),"native_rerun_performed":False,"redactions":redactions,
      "canonical_pool_admission":False,"original70705_status_not_reinterpreted":True,"members":[]}
    for name,data in sorted(members.items()):
        relative=name+".txt" if name.endswith(".lean") else name
        destination=DEST+"/"+relative
        current=digest(data)
        manifest["members"].append({"original_path":name,"repository_path":destination,
          "original":original[name],"published":current,"unchanged":original[name]==current})
        if name.endswith(".olean"):
            created=api("/git/blobs",{"encoding":"base64","content":base64.b64encode(data).decode()})
            require(created["sha"]==current["git_blob_sha1"],"Binary blob mismatch")
            entries.append({"path":destination,"mode":"100644","type":"blob","sha":created["sha"]})
        else:
            entries.append({"path":destination,"mode":"100644","type":"blob","content":data.decode("utf-8")})
    manifest_raw=raw_json(manifest)
    buffer=io.BytesIO()
    with zipfile.ZipFile(buffer,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted({**members,"PRESERVATION_MANIFEST.json":manifest_raw}.items()):
            info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,data)
    zipped=buffer.getvalue()
    zip_blob=api("/git/blobs",{"encoding":"base64","content":base64.b64encode(zipped).decode()})
    require(zip_blob["sha"]==digest(zipped)["git_blob_sha1"],"Preserved archive mismatch")
    entries.extend([
      {"path":DEST+"/P196_Future17_Checked_199.zip","mode":"100644","type":"blob","sha":zip_blob["sha"]},
      {"path":DEST+"/PRESERVATION_MANIFEST.json","mode":"100644","type":"blob","content":manifest_raw.decode()}])
    parent=api("/git/commits/"+actual_head)
    tree=api("/git/trees",{"base_tree":parent["tree"]["sha"],"tree":entries})
    commit=api("/git/commits",{"message":"Preserve actual future17 compile, replay and full literal audit evidence",
                             "tree":tree["sha"],"parents":[actual_head]})
    result={"status":"EXPORTED_DETACHED_CANDIDATE_NO_REF_CHANGE","candidate_commit":commit["sha"],"tree":tree["sha"],
      "parent_commit":actual_head,"native_run_id":RUN,"native_commit":HEAD,"file_count":len(entries),
      "manifest_path":DEST+"/PRESERVATION_MANIFEST.json","manifest":digest(manifest_raw),"archive":digest(zipped),
      "redaction_count":len(redactions),"receipt_status":sanitized["status"],"leaf_accepted":sanitized["leaf_accepted"],
      "canonical_pool_admission":False,"native_rerun_performed":False}
    print("P196_EXPORT_RESULT="+json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__": main()
