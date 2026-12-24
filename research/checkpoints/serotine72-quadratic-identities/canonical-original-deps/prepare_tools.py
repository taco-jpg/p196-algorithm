#!/usr/bin/env python3
"""Restore pinned official tools for the fixed canonical gate; no proof commands."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, urllib.parse, urllib.request, zipfile
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(path):
    h=hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""):h.update(block)
    return h.hexdigest()
class Redirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,request,fp,code,msg,headers,url):
        parsed=urllib.parse.urlsplit(url)
        need(parsed.scheme=="https" and parsed.hostname is not None and parsed.username is None,"Unsafe artifact redirect")
        host=parsed.hostname
        need(host=="github.com" or host=="api.github.com" or host.endswith(".githubusercontent.com")
             or host.endswith(".blob.core.windows.net") or host.endswith(".amazonaws.com"),
             "Unexpected artifact redirect host")
        forwarded=super().redirect_request(request,fp,code,msg,headers,url)
        if forwarded is not None:
            forwarded.remove_header("Authorization")
            forwarded.remove_header("X-Github-Api-Version")
        return forwarded
def retrieve(url,path,limit,token=None):
    headers={"User-Agent":"P196-Serotine72-canonical"}
    if token:
        need(urllib.parse.urlsplit(url).netloc=="api.github.com","Credential destination is not the GitHub API")
        headers.update(Authorization="Bearer "+token,Accept="application/vnd.github+json",**{"X-GitHub-Api-Version":"2022-11-28"})
    request=urllib.request.Request(url,headers=headers)
    with urllib.request.build_opener(Redirect()).open(request,timeout=90) as response, path.open("xb") as out:
        total=0
        while True:
            body=response.read(1024*1024)
            if not body:break
            total+=len(body);need(total<=limit,"Pinned download size exceeded");out.write(body)
    return total
def save(path,record):
    tmp=path.with_suffix(".pending")
    tmp.write_text(json.dumps(record,indent=2,sort_keys=True)+"\n");os.replace(tmp,path)
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--plan",type=Path,required=True);parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args(); plan=json.loads(args.plan.read_bytes()); out=args.out.resolve()
    need(sha(args.plan)==os.environ["P196_R72_EXPECTED_PLAN_SHA"],"Frozen workflow plan pin differs")
    need(sha(Path(__file__))==plan["helpers"]["prepare_tools.py"],"Frozen tool-intake helper differs")
    need(not out.exists(),"Tool intake needs a fresh evidence directory");out.mkdir(parents=True)
    record={"status":"RUNNING","plan_sha256":sha(args.plan),"proof_commands":0,"runner_sha256":sha(Path(__file__))}
    try:
        tools=plan["tools"];artifact=plan["accepted_artifact"]
        metadata=out/"artifact_metadata.json"
        token=os.environ.get("GITHUB_TOKEN");need(bool(token),"Read-only Actions token is absent")
        retrieve(artifact["url"],metadata,1024*1024,token)
        actual=json.loads(metadata.read_bytes())
        need(actual["id"]==artifact["id"] and actual["workflow_run"]["id"]==int(plan["accepted_run_id"])
             and actual["workflow_run"]["head_sha"]==plan["accepted_source_commit"]
             and actual["name"]==artifact["name"] and actual["size_in_bytes"]==artifact["size_in_bytes"]
             and actual["digest"]==artifact["digest"] and not actual["expired"],"Accepted artifact identity differs")
        archive=out/"original_accepted_artifact.zip"
        retrieve(artifact["archive_download_url"],archive,artifact["size_in_bytes"],token)
        need(archive.stat().st_size==artifact["size_in_bytes"] and sha(archive)==artifact["digest"].removeprefix("sha256:"),
             "Accepted artifact bytes differ")
        checker=out/"lean4checker"
        with zipfile.ZipFile(archive) as zipped:
            infos=zipped.infolist()
            need(len(infos)==107 and len({i.filename for i in infos})==107,"Wrong original artifact inventory")
            item=zipped.getinfo(tools["checker_member"])
            need(item.file_size==tools["checker_bytes"],"Wrong accepted checker size")
            with zipped.open(item) as source,checker.open("xb") as dest:shutil.copyfileobj(source,dest)
        need(sha(checker)==tools["checker_sha256"],"Actual accepted official checker differs")
        checker.chmod(0o555)
        release=out/"lean-4.19.0-linux.tar.zst"
        retrieve(tools["release_url"],release,tools["release_bytes"])
        need(release.stat().st_size==tools["release_bytes"] and sha(release)==tools["release_sha256"],
             "Official Lean release differs")
        if shutil.which("zstd") is None:
            with (out/"release_dependencies.log").open("wb") as stream:
                for command in (["sudo","apt-get","update"],
                                ["sudo","apt-get","install","--no-install-recommends","-y","zstd"]):
                    result=subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
                    need(result.returncode==0,"Official release decompressor installation failed")
        log=out/"release_extraction.log"
        with log.open("wb") as stream:
            result=subprocess.run(["tar","--zstd","-xf",str(release),"-C",str(out)],
                                  stdout=stream,stderr=subprocess.STDOUT,timeout=600)
        need(result.returncode==0,"Official release extraction failed")
        root=out/"lean-4.19.0-linux"; lean=root/"bin/lean"; lake=root/"bin/lake"
        need(sha(lean)==tools["compiler_sha256"] and lake.is_file(),"Pinned toolchain executable mismatch")
        record.update(status="PASS",compiler_sha256=sha(lean),lake_sha256=sha(lake),
                      checker_sha256=sha(checker),checker_source_commit=tools["checker_commit"],
                      lean_root=str(root),checker_path=str(checker),
                      release_sha256=sha(release),artifact_sha256=sha(archive),
                      artifact_metadata_sha256=sha(metadata),release_extraction_log_sha256=sha(log))
        save(out/"tool_receipt.json",record)
        with open(os.environ["GITHUB_PATH"],"a") as path:path.write(str(root/"bin")+"\n")
        with open(os.environ["GITHUB_ENV"],"a") as env:
            for key,value in {"LEAN_SYSROOT":str(root),"LEAN4CHECKER":str(checker),
                              "P196_R72_TOOL_RECEIPT":str(out/"tool_receipt.json"),
                              "LD_LIBRARY_PATH":str(root/"lib/lean")+":"+str(root/"lib")}.items():
                need("\n" not in value,"Unsafe tool environment value");env.write(key+"="+value+"\n")
    except BaseException as exc:
        record.update(status="FAILED",error=type(exc).__name__+": "+str(exc));raise
    finally:save(out/"tool_receipt.json",record)
if __name__=="__main__": main()
