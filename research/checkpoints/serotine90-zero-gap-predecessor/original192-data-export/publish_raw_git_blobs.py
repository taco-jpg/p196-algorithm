#!/usr/bin/env python3
"""Publish reviewed raw DATA as bounded immutable Git blobs; no ref writes."""
import base64, hashlib, json, os, sys, urllib.error, urllib.request
from pathlib import Path, PurePosixPath
REPO = "taco-jpg/p196-algorithm"
REF = "refs/heads/research/serotine90-zero-gap-predecessor-20261224"
API = "https://api.github.com/repos/"+REPO+"/git/blobs"
EXTRACTOR = "9748fce8b11b019eef3ec0f19d292a63d02ea0e3"
ORIGINAL = {"run_id":51879520723,"job_id":160395364662,"run_attempt":1,
 "source_commit":"584578508a163f051f00c79f41dcfe42854330e6","artifact_id":17885261653,
 "archive_bytes":1397815498,"archive_sha256":"e3cee3e363e509c4325924b84df736d2893ed31dd9d4030fc7b78f797d83e00d"}
PREFIX = "serotine90-nine-fifteen-central-zero-residual-controls"
SELECTED = ("artifact-bindings.json","lean/.lake/kernel-replay-ok.json",
 PREFIX+"-verification.json",PREFIX+"-verification.log",PREFIX+"-intake.json",
 PREFIX+"-acceptance.json",PREFIX+"-full-imported-audits.json",
 PREFIX+"-compiled-prefix-intake.json",PREFIX+"-compiled-prefix-after.json",PREFIX+"-host-boundary.json")
CHUNK = 2*1024*1024
MAX_FILE = 8*1024*1024
MAX_TOTAL = 520*1024*1024
MAX_POSTS = 300

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
      "computed_git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def unique(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def raw_file(root, relative):
    require(isinstance(relative,str) and relative and "\\" not in relative, "Invalid DATA path")
    p = PurePosixPath(relative)
    require(not p.is_absolute() and p.as_posix()==relative
      and all(x not in ("",".","..") for x in relative.split("/")), "Unsafe DATA path")
    target = root
    for component in p.parts:
        target = target/component
        require(not target.is_symlink(), "Symlink DATA component")
    require(target.is_file() and target.resolve(strict=True).is_relative_to(root), "DATA path escapes root")
    require(target.stat().st_size<=MAX_FILE, "Physical DATA file too large")
    return target

def save(path, record):
    raw = (json.dumps(record,indent=2,sort_keys=True,ensure_ascii=True)+"\n").encode()
    require(len(raw)<=2*1024*1024, "Publication metadata too large")
    temporary = path.with_name(path.name+".new")
    require(not temporary.exists() and not temporary.is_symlink(), "Unexpected temporary output")
    with temporary.open("xb") as handle:
        require(handle.write(raw)==len(raw), "Short metadata write")
        handle.flush()
        os.fsync(handle.fileno())
    temporary.replace(path)
    return raw

class RefuseRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None

def post(raw, token, counter):
    require(raw.isascii() and len(raw)<=3*1024*1024, "Non-ASCII or oversized transport")
    require(counter[0]<MAX_POSTS, "Immutable blob POST bound exceeded")
    data = json.dumps({"content":raw.decode("ascii"),"encoding":"utf-8"},
      separators=(",",":")).encode()
    request = urllib.request.Request(API,data=data,method="POST",headers={
      "Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
      "Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28",
      "User-Agent":"p196-original192-data-publisher"})
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), RefuseRedirect())
        with opener.open(request,timeout=30) as response:
            require(response.status==201, "Git blob creation status differs")
            body = response.read(65537)
            require(len(body)<=65536, "Oversized Git blob response")
    except urllib.error.HTTPError as error:
        raise RuntimeError("Git blob creation HTTP "+str(error.code)) from None
    result = json.loads(body.decode(),object_pairs_hook=unique)
    expected = identity(raw)["computed_git_blob"]
    require(result.get("sha")==expected, "Git blob returned a different content identity")
    counter[0] += 1
    return expected

def main():
    require(len(sys.argv)==2, "Usage: publish_raw_git_blobs.py SELECTED_DATA_DIRECTORY")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO, "Wrong repository")
    require(os.environ.get("GITHUB_REF")==REF and os.environ.get("GITHUB_EVENT_NAME")=="push",
      "Only the exact owned branch push is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1", "No automatic rerun")
    require(os.environ.get("RUNNER_ENVIRONMENT")=="github-hosted"
      and os.environ.get("RUNNER_OS")=="Linux", "Isolated hosted runner required")
    root = Path(sys.argv[1]).resolve(strict=True)
    expected = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)/"p196-original192-data-export"/"selected-data"
    require(root==expected and root.is_dir() and not root.is_symlink(), "Wrong DATA directory")
    manifest_raw = raw_file(root,"export-manifest.json").read_bytes()
    manifest = json.loads(manifest_raw.decode("utf-8"),object_pairs_hook=unique,parse_int=int)
    require(manifest.get("schema")=="p196-original192-selected-raw-data-export-v1", "Wrong export schema")
    require(manifest.get("original")==ORIGINAL and manifest.get("selected_member_allowlist")==list(SELECTED),
      "Original identity or DATA allowlist differs")
    require(manifest.get("export_run",{}).get("exporter_source",{}).get("computed_git_blob")==EXTRACTOR,
      "Unreviewed extractor")
    status = manifest.get("status")
    require(status in ("DATA_ONLY_EXPORT_COMPLETE","DATA_ONLY_EXPORT_INCOMPLETE","DATA_ONLY_EXPORT_FAILED_CLOSED"),
      "Exporter is not terminal")
    require(manifest.get("raw_data_reserialized") is False
      and manifest.get("original_json_integer_bytes_preserved") is True
      and manifest.get("binary_payloads_extracted")==0
      and manifest.get("native_compiler_replay_invocations")==0, "DATA-only boundary differs")
    selected = manifest.get("selected_members")
    require(isinstance(selected,list) and len(selected)<=10, "Invalid selected records")
    if status=="DATA_ONLY_EXPORT_COMPLETE":
        require([r.get("original_member") for r in selected]==list(SELECTED)
          and manifest.get("missing_selected_members")==[], "Incomplete original members")
    if status=="DATA_ONLY_EXPORT_FAILED_CLOSED":
        require(selected==[], "Failed staging is not publishable")
    files = [{"path":"export-manifest.json",**identity(manifest_raw)}]
    seen_names, seen_paths = set(), {"export-manifest.json"}
    for record in selected:
        name = record.get("original_member")
        require(name in SELECTED and name not in seen_names, "Duplicate or unselected original member")
        seen_names.add(name)
        require(record.get("reconstruction_verified") is True, "Unverified reconstruction")
        parts, size = record.get("parts"), record.get("bytes")
        require(isinstance(parts,list) and 1<=len(parts)<=64, "Invalid part count")
        require(type(size) is int and 0<=size<=256*1024*1024, "Invalid original size")
        whole, git = hashlib.sha256(), hashlib.sha1(b"blob "+str(size).encode()+b"\0")
        offset = 0
        for part in parts:
            relative = part.get("path")
            require(isinstance(relative,str) and relative.startswith("payload/")
              and relative not in seen_paths, "Duplicate or nonpayload part")
            seen_paths.add(relative)
            raw = raw_file(root,relative).read_bytes()
            require(identity(raw)=={k:part[k] for k in ("bytes","sha256","computed_git_blob")},
              "Physical raw part identity differs")
            require(part.get("offset")==offset, "Discontinuous original offsets")
            offset += len(raw)
            whole.update(raw)
            git.update(raw)
            files.append({"path":relative,**identity(raw)})
        require(offset==size and whole.hexdigest()==record.get("sha256")
          and git.hexdigest()==record.get("computed_git_blob"), "Original reconstruction differs")
    total = sum(f["bytes"] for f in files)
    require(total<=MAX_TOTAL, "Raw DATA total exceeds bound")
    token = os.environ.get("GH_TOKEN")
    require(isinstance(token,str) and bool(token), "Missing repository publication token")
    publication = {"schema":"p196-original192-raw-data-git-publication-v1","status":"IN_PROGRESS",
      "repository":REPO,"original":ORIGINAL,"export_status":status,
      "export_manifest_identity":identity(manifest_raw),"files":[],
      "publisher_run_id":os.environ.get("GITHUB_RUN_ID"),
      "publisher_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
      "publisher_source_commit":os.environ.get("GITHUB_SHA"),"extractor_git_blob":EXTRACTOR,
      "total_raw_bytes":total,"raw_chunk_bytes":CHUNK,"ref_tree_commit_mutations":0,
      "native_or_replay_invocations":0,"acceptance_claimed":False,
      "raw_integer_bytes_preserved":True,
      "transport":"Git blob contains ASCII base64 text; decode each chunk then concatenate raw bytes in offset order.",
      "hosted_byte_readback":"PENDING_ROOT; POST response content identities are verified."}
    counter = [0]
    progress = root/"git-publication-progress.json"
    try:
        for row in files:
            raw = raw_file(root,row["path"]).read_bytes()
            require(identity(raw)=={k:row[k] for k in ("bytes","sha256","computed_git_blob")},
              "Raw DATA changed before publication")
            output = {**row,"chunks":[]}
            publication["files"].append(output)
            for offset in range(0,max(1,len(raw)),CHUNK):
                block = raw[offset:offset+CHUNK]
                encoded = base64.b64encode(block)
                sha = post(encoded,token,counter)
                output["chunks"].append({"raw_offset":offset,**identity(block),
                  "transport_git_blob":sha,"transport_encoding":"base64_text",
                  "transport_bytes":len(encoded),"transport_sha256":hashlib.sha256(encoded).hexdigest()})
                publication["immutable_blob_posts_completed"] = counter[0]
                save(progress,publication)
                print(json.dumps({"status":"DATA_CHUNK_PUBLISHED","file":row["path"],
                  "raw_offset":offset,"raw_bytes":len(block),"transport_git_blob":sha}),flush=True)
        publication["status"] = "DATA_ONLY_GIT_PUBLICATION_COMPLETE"
        index_raw = save(progress,publication)
        index_sha = post(index_raw,token,counter)
        receipt = {"status":"DATA_ONLY_GIT_PUBLICATION_COMPLETE","publication_index_git_blob":index_sha,
          "publication_index_identity":identity(index_raw),"immutable_blob_posts_completed":counter[0],
          "original_run_id":ORIGINAL["run_id"],"original_artifact_id":ORIGINAL["artifact_id"],
          "export_status":status,"raw_files":len(files),"raw_bytes":total,"acceptance_claimed":False}
        save(root/"git-publication-receipt.json",receipt)
        print(json.dumps(receipt,sort_keys=True),flush=True)
        return 0
    except BaseException as error:
        publication["status"] = "DATA_ONLY_GIT_PUBLICATION_INCOMPLETE"
        publication["failure"] = {"type":type(error).__name__,"message":str(error)}
        publication["immutable_blob_posts_completed"] = counter[0]
        save(progress,publication)
        print(json.dumps({"status":publication["status"],"completed_posts":counter[0],
          "failure_type":type(error).__name__,"acceptance_claimed":False}),flush=True)
        raise

if __name__=="__main__":
    raise SystemExit(main())
