#!/usr/bin/env python3
"""Preserve completed workflow artifacts as immutable Git blobs; never move refs."""
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
RESTORER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
MAX_ARCHIVE = 90 * 1024 * 1024
MAX_EXPANDED = 200 * 1024 * 1024
DIRECTORY = "calculation/direct196_odd_overflow_5c8c"
PROOF_FILES = (
    "official.json", "official.log", "publication_receipt.json", "integrity-tests.log",
    "official_kernel_replay_ok.json", "transport/review.json", "transport/import.json",
    "original/A6.manifest.json", "original/A6.verification.json",
    "original/A6.native_replay_ledger_binding.json", "original/A6.kernel-replay-ok.json",
    "original/A6.restore_pins.original.json", "original/A6.restore_receipt.json",
    "original/A6.artifact_metadata.original.json", "original/A6.run_metadata.original.json",
    "original/Gate12.original.zip", "original/Gate12.verification.original.json",
    "original/Gate12.artifact_metadata.original.json", "original/Gate12.run_metadata.original.json",
    "original/recovery_receipt.json",
)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def parse(data):
    def pairs(items):
        answer={}
        for key,value in items:
            require(key not in answer, "duplicate JSON key")
            answer[key]=value
        return answer
    return json.loads(data,object_pairs_hook=pairs)

def encoded(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def safe_name(name):
    p=PurePosixPath(name)
    require(name and not p.is_absolute() and "\\" not in name and
            all(x not in ("", ".", "..") for x in name.split("/")) and str(p)==name,
            "unsafe artifact member: "+name)

def checked_archive(path):
    z=zipfile.ZipFile(path)
    names=z.namelist()
    require(len(names)==len(set(names)), "duplicate archive path")
    total=0
    for info in z.infolist():
        name=info.filename[:-1] if info.is_dir() else info.filename
        safe_name(name)
        require(not stat.S_ISLNK(info.external_attr>>16), "archive symlink")
        total+=info.file_size
    require(total<=MAX_EXPANDED, "expanded artifact limit")
    return z

def load_restorer(root):
    path=root/"calculation/x07_adaptive_collision/restore_accepted_objects.py"
    require(sha(path.read_bytes())==RESTORER_SHA, "original reader changed")
    spec=importlib.util.spec_from_file_location("original_artifact_reader",path)
    reader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    return reader

def blob(reader, raw):
    require(len(raw)<=MAX_ARCHIVE, "Git blob size limit")
    wanted=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs"
    request=urllib.request.Request(url,
        data=encoded({"encoding":"base64","content":base64.b64encode(raw).decode("ascii")}),
        method="POST",
        headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],
                 "Accept":"application/vnd.github+json",
                 "X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"})
    with urllib.request.build_opener(reader.SafeRedirect()).open(request,timeout=120) as response:
        answer=parse(response.read())
    require(answer["sha"]==wanted, "Git blob content identity")
    returned=parse(reader.get(url+"/"+wanted))
    require(returned["sha"]==wanted and returned["encoding"]=="base64"
            and returned["size"]==len(raw), "Git blob readback metadata")
    content=base64.b64decode("".join(returned["content"].split()),validate=True)
    require(content==raw, "Git blob byte readback")
    return {"git_blob":wanted,"sha256":sha(raw),"bytes":len(raw),"readback":"EXACT"}

def validate_publication_receipts(preflight, result, request):
    """Validate the original pre-push state; do not infer main installation."""
    source=request["source_commit"]
    expected=request["expected_main"]
    require(preflight["status"]=="SOURCE_LEASE_PREFLIGHT_PASS"
            and preflight["source_commit"]==source
            and preflight["expected_main"]==expected, "original source preflight")
    require(result["status"]=="STARTED" and result["source_commit"]==source
            and result["expected_main"]==expected
            and str(result["run_id"])==str(request["run_id"])
            and str(result["run_attempt"])==str(request["run_attempt"]),
            "original pre-push result")
    require(result["main_updates"]==0 and "main_update_attempts" not in result
            and "publication_commit" not in result and "push_returncode" not in result,
            "pre-push evidence only")
    require(result["modules"]==85 and result["endpoints"]==172
            and result["accepted_exact_reuses"]==85 and result["fresh_replays"]==0
            and result["gates_passed"]==
            ["tests","write","check","references","checkpoints","preservation"],
            "original passed maintenance scope")


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--request",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    root=Path.cwd().resolve()
    out=a.out.resolve()
    require(not out.is_relative_to(root), "artifact staging must stay outside checkout")
    out.mkdir(parents=True,exist_ok=True)
    request=parse(a.request.read_bytes())
    require(request["repository"]==REPOSITORY and request["phase"] in ("proof","catalog","failed_catalog","catalog_in_failed_workflow"),
            "fixed repository and phase")
    reader=load_restorer(root)
    base="https://api.github.com/repos/"+REPOSITORY
    metadata_raw=reader.get(base+"/actions/artifacts/"+str(request["artifact_id"]))
    meta=parse(metadata_raw)
    require(meta["id"]==request["artifact_id"] and meta["name"]==request["artifact_name"]
            and not meta["expired"], "original artifact identity")
    require(meta["digest"]=="sha256:"+request["artifact_sha256"]
            and meta["size_in_bytes"]==request["artifact_bytes"]<=MAX_ARCHIVE,
            "original artifact digest/size")
    require(meta["workflow_run"]["id"]==request["run_id"]
            and meta["workflow_run"]["head_sha"]==request["source_commit"], "original artifact origin")
    run_raw=reader.get(base+"/actions/runs/"+str(request["run_id"]))
    run=parse(run_raw)
    expected_conclusion = "failure" if request["phase"] in ("failed_catalog","catalog_in_failed_workflow") else "success"
    require(run["head_sha"]==request["source_commit"] and run["status"]=="completed"
            and run["conclusion"]==expected_conclusion
            and run["run_attempt"]==request["run_attempt"], "completed original gate")
    raw=reader.get(base+"/actions/artifacts/"+str(request["artifact_id"])+"/zip")
    require(len(raw)==request["artifact_bytes"] and sha(raw)==request["artifact_sha256"],
            "downloaded original artifact")
    archive=out/"original_workflow_artifact.zip"
    archive.write_bytes(raw)
    staged=[]
    with checked_archive(archive) as z:
        if request["phase"]=="proof":
            receipt_raw=z.read("publication_receipt.json")
            require(sha(receipt_raw)==request["receipt_sha256"], "original publication receipt")
            receipt=parse(receipt_raw)
            require(receipt["status"]=="PASS_EXACT_ACCEPTED_A85_PUBLICATION_GATE"
                    and receipt["source_commit"]==request["source_commit"], "publication gate binding")
            require(receipt["publication_modules"]==85 and receipt["audited_endpoints"]==172
                    and receipt["accepted_exact_reuses"]==85 and receipt["fresh_replays"]==0
                    and receipt["preexisting_keys_imported"]==68, "publication scope")
            report_raw=z.read("official.json")
            require(sha(report_raw)==receipt["report_sha256"], "original official report")
            report=parse(report_raw)
            require(report["status"]=="passed" and report["errors"]==[]
                    and report["source_commit"]==request["source_commit"], "official acceptance")
            for name in PROOF_FILES:
                staged.append({"role":"evidence","path":name,"raw":z.read(name)})
        elif request["phase"]=="failed_catalog":
            receipt_raw=z.read("receipt.json")
            if "receipt_sha256" in request:
                require(sha(receipt_raw)==request["receipt_sha256"], "original failed receipt")
            receipt=parse(receipt_raw)
            require(receipt["status"]=="FAILED" and
                    receipt["source_commit"]==request["source_commit"] and
                    receipt["checked_out_commit"]==request["source_commit"],
                    "failed maintenance binding")
            require([x["phase"] for x in receipt["invocations"]]==
                    ["tests","write","check","references","checkpoints","preservation"]
                    and [x["returncode"] for x in receipt["invocations"]]==
                    request["expected_returncodes"]
                    and any(x["returncode"]!=0 for x in receipt["invocations"]),
                    "exact original failed phases")
            require(receipt["unexpected_changed_paths"]==[] and receipt["head_unchanged"],
                    "failed maintenance source scope")
            for name in z.namelist():
                if not name.endswith("/"):
                    staged.append({"role":"failed_evidence","path":name,"raw":z.read(name)})
        else:
            receipt_raw=z.read("receipt.json")
            if "receipt_sha256" in request:
                require(sha(receipt_raw)==request["receipt_sha256"], "original maintenance receipt")
            receipt=parse(receipt_raw)
            require(receipt["status"]=="PASS" and receipt["source_commit"]==request["source_commit"],
                    "maintenance gate binding")
            require([x["phase"] for x in receipt["invocations"]]==
                    ["tests","write","check","references","checkpoints","preservation"]
                    and all(x["returncode"]==0 for x in receipt["invocations"]), "canonical commands")
            require(receipt["unexpected_changed_paths"]==[] and receipt["head_unchanged"],
                    "maintenance source scope")
            path=root/"tools/research_catalog.py"
            require(sha(path.read_bytes())==receipt["catalog_tool_sha256"], "same canonical generator")
            sys.path.insert(0,str(root/"tools"))
            from research_catalog import OUTPUTS, OBSOLETE_OUTPUTS
            outputs=list(OUTPUTS)
            require(outputs==receipt["declared_outputs"] and len(outputs)==14,
                    "current canonical output names")
            require(set(receipt["obsolete_outputs"])==set(OBSOLETE_OUTPUTS), "obsolete output identity")
            generated=z.read("generated-outputs.zip")
            require(sha(generated)==receipt["generated_archive"]["sha256"]
                    and len(generated)==receipt["generated_archive"]["bytes"], "original generated ZIP")
            inner=out/"generated-outputs.zip"
            inner.write_bytes(generated)
            with checked_archive(inner) as g:
                require(set(g.namelist())==set(outputs), "complete canonical output set")
                for name in outputs:
                    data=g.read(name)
                    require(sha(data)==receipt["after"][name], "canonical generated content")
                    staged.append({"role":"catalog_output","path":name,"raw":data})
            for name in z.namelist():
                if not name.endswith("/") and name!="generated-outputs.zip":
                    staged.append({"role":"evidence","path":name,"raw":z.read(name)})
    if request["phase"]=="catalog_in_failed_workflow":
        companion=request["publication_artifact"]
        companion_meta_raw=reader.get(base+"/actions/artifacts/"+str(companion["id"]))
        companion_meta=parse(companion_meta_raw)
        require(companion_meta["id"]==companion["id"]
                and companion_meta["name"]==companion["name"]
                and not companion_meta["expired"]
                and companion_meta["digest"]=="sha256:"+companion["sha256"]
                and companion_meta["size_in_bytes"]==companion["bytes"]<=MAX_ARCHIVE,
                "original publication artifact identity")
        require(companion_meta["workflow_run"]["id"]==request["run_id"]
                and companion_meta["workflow_run"]["head_sha"]==request["source_commit"],
                "same publication workflow origin")
        companion_raw=reader.get(base+"/actions/artifacts/"+str(companion["id"])+"/zip")
        require(len(companion_raw)==companion["bytes"] and sha(companion_raw)==companion["sha256"],
                "original publication artifact bytes")
        companion_path=out/"original_publication_result.zip"
        companion_path.write_bytes(companion_raw)
        with checked_archive(companion_path) as companion_zip:
            require(set(companion_zip.namelist())=={"preflight.json","result.json"},
                    "exact pre-push artifact members")
            preflight_raw=companion_zip.read("preflight.json")
            result_raw=companion_zip.read("result.json")
            validate_publication_receipts(parse(preflight_raw),parse(result_raw),request)
        staged.extend([
            {"role":"publication_evidence","path":"publication_result/original_workflow_artifact.zip",
             "raw":companion_raw},
            {"role":"publication_evidence","path":"publication_result/artifact_metadata.original.json",
             "raw":companion_meta_raw},
            {"role":"publication_evidence","path":"publication_result/preflight.json","raw":preflight_raw},
            {"role":"publication_evidence","path":"publication_result/result.json","raw":result_raw},
        ])
    # All original scope and digests are checked before the first immutable write.
    records=[]
    for role,path,data in [
        ("artifact","original_workflow_artifact.zip",raw),
        ("evidence","artifact_metadata.original.json",metadata_raw),
        ("evidence","run_metadata.original.json",run_raw),
        ("evidence","export_request.original.json",a.request.read_bytes()),
    ]+[(x["role"],x["path"],x["raw"]) for x in staged]:
        record={"role":role,"path":path,**blob(reader,data)}
        records.append(record)
        (out/"partial_blobs.json").write_bytes(encoded(records))
        print("P196_IMMUTABLE_BLOB "+json.dumps(record,sort_keys=True),flush=True)
    receipt={
        "schema":1,"status":"EXACT_ORIGINAL_ARTIFACT_AND_FILES_PRESERVED",
        "phase":request["phase"],"source_commit":request["source_commit"],
        "original_run_id":request["run_id"],"original_artifact_id":request["artifact_id"],
        "original_artifact_sha256":request["artifact_sha256"],
        "original_receipt_sha256":sha(receipt_raw),
        "original_gate_status":receipt["status"],
        "acceptance_inferred":request["phase"] in ("proof","catalog"),
        "maintenance_pass_preserved":request["phase"] in ("catalog","catalog_in_failed_workflow"),
        "main_installation_inferred":False,
        "export_run_id":os.environ["GITHUB_RUN_ID"],"export_run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
        "export_source_commit":os.environ["GITHUB_SHA"],
        "script_sha256":sha(Path(__file__).read_bytes()),"files":records,
        "refs_changed":False,"commits_created":False,"lean_calls":0,"checker_calls":0,
        "catalog_invocations":0,
    }
    receipt_raw=encoded(receipt)
    (out/"export_receipt.json").write_bytes(receipt_raw)
    final=blob(reader,receipt_raw)
    print("P196_IMMUTABLE_EXPORT_RECEIPT "+json.dumps(final,sort_keys=True),flush=True)

if __name__=="__main__":
    main()
