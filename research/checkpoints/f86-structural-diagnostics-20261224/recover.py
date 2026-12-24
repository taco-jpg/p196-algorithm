#!/usr/bin/env python3
"""Recover exact cached diagnostics; optionally reproduce only missing failed-leaf logs."""
import hashlib, json, os, re, shutil, signal, stat, subprocess, sys, time
from pathlib import Path, PurePosixPath
from urllib.parse import urlparse
from urllib.request import Request, build_opener, HTTPRedirectHandler
from zipfile import ZipFile

ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
OUT = Path(os.environ["RUNNER_TEMP"]) / "f86-structural-diagnostics"
CONTROL = OUT / "control"
CACHE = ROOT / "lean/.lake"
HERE = Path(__file__).resolve()
PINS_PATH = HERE.with_name("pins.json")
P = json.loads(PINS_PATH.read_text())
def sha(p):
    h=hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""): h.update(b)
    return h.hexdigest()
def write(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
def git(*a):
    return subprocess.check_output(["git",*a],cwd=ROOT,text=True).strip()
def checked_sources():
    assert git("rev-parse","HEAD")==P["source_commit"]
    assert git("rev-parse","HEAD^{tree}")==P["source_tree"]
    assert git("status","--porcelain","--untracked-files=no")==""
    result={}
    for path,digest in P["sources"].items():
        f=ROOT/path
        assert f.is_file() and not f.is_symlink(),path
        assert sha(f)==digest,path
        result[path]={"sha256":digest,"bytes":f.stat().st_size}
    return result
class SafeRedirect(HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        nxt=super().redirect_request(req,fp,code,msg,headers,newurl)
        assert urlparse(newurl).scheme=="https"
        if urlparse(req.full_url).netloc!=urlparse(newurl).netloc:
            for k in list(nxt.headers):
                if k.lower()=="authorization": del nxt.headers[k]
            for k in list(nxt.unredirected_hdrs):
                if k.lower()=="authorization": del nxt.unredirected_hdrs[k]
        return nxt
def api(path):
    return Request("https://api.github.com/repos/"+P["repository"]+path,
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],
                 "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
def prepare():
    assert os.environ["GITHUB_EVENT_NAME"]=="pull_request"
    event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pr=event["pull_request"]
    assert pr["base"]["ref"]=="research/f86-cap-structural-20261224"
    assert pr["base"]["sha"]==P["bootstrap"]
    assert pr["head"]["ref"]=="research/f86-structural-diagnostics-20261224"
    assert pr["head"]["repo"]["full_name"]==P["repository"]
    assert git("rev-parse","HEAD")==pr["head"]["sha"]
    subprocess.run(["git","merge-base","--is-ancestor",P["bootstrap"],"HEAD"],cwd=ROOT,check=True)
    changed=git("diff","--name-only",P["bootstrap"],"HEAD").splitlines()
    assert all(x.startswith("research/checkpoints/f86-structural-diagnostics-20261224/") or
       x==".github/workflows/research-f86-structural-diagnostics.yml" for x in changed)
    OUT.mkdir(exist_ok=False); CONTROL.mkdir()
    for name in ("recover.py","pins.json","trigger_review.json","original_job.log",
                 "cache_miss_receipt.json","cache_miss_run_51585416940.log"):
        shutil.copy2(HERE.with_name(name),CONTROL/name)
    write(OUT/"trigger_receipt.json",{"event":"pull_request","base_ref":pr["base"]["ref"],
       "base_sha":pr["base"]["sha"],"head_sha":pr["head"]["sha"],"draft":pr["draft"],
       "contents_permission":"read","actions_permission":"read","remote_mutations":False})
    opener=build_opener(SafeRedirect())
    with opener.open(api("/actions/artifacts/"+str(P["original_artifact_id"])),timeout=60) as f:
        meta=json.load(f)
    assert meta["id"]==P["original_artifact_id"] and not meta["expired"]
    assert meta["size_in_bytes"]==P["original_artifact_bytes"]
    assert meta["digest"]=="sha256:"+P["original_artifact_sha256"]
    assert meta["workflow_run"]["id"]==P["failed_run_id"]
    assert meta["workflow_run"]["head_sha"]==P["bootstrap"]
    write(OUT/"original_artifact_metadata.json",meta)
    z=OUT/"original_failed_gate.zip"
    with opener.open(api("/actions/artifacts/"+str(P["original_artifact_id"])+"/zip"),timeout=120) as f,z.open("xb") as dst:
        shutil.copyfileobj(f,dst)
    assert z.stat().st_size==P["original_artifact_bytes"]
    assert sha(z)==P["original_artifact_sha256"]
    original=OUT/"original";original.mkdir()
    records=[];seen=set()
    with ZipFile(z) as archive:
        for item in archive.infolist():
            name=PurePosixPath(item.filename)
            assert not name.is_absolute() and ".." not in name.parts
            assert name.parts and name.parts[0]=="round_0001"
            assert item.filename not in seen;seen.add(item.filename)
            assert not stat.S_ISLNK(item.external_attr>>16)
            if item.is_dir(): continue
            assert item.file_size<64*1024*1024
            dst=original.joinpath(*name.parts);dst.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(item) as src,dst.open("xb") as f:shutil.copyfileobj(src,f)
            records.append({"path":item.filename,"bytes":dst.stat().st_size,"sha256":sha(dst)})
    assert len(records)==5
    write(OUT/"original_members.json",records)
    rd=original/"round_0001"
    sr=json.loads((rd/"source_receipt.json").read_text())
    br=json.loads((rd/"bundle_receipt.json").read_text())
    assert sr["commit"]==P["source_commit"] and sr["tree"]==P["source_tree"]
    assert sr["bootstrap"]==P["bootstrap"] and sr["base"]==P["base"]
    assert br["head"]==P["source_commit"] and br["prerequisite"]==P["base"]
    bundle=rd/"checked_source.bundle"
    assert sha(bundle)==br["sha256"] and bundle.stat().st_size==br["bytes"]
    with (OUT/"bundle_verify.log").open("wb") as f:
        subprocess.run(["git","bundle","verify",str(bundle)],cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,check=True)
    assert P["source_commit"] in git("bundle","list-heads",str(bundle)).split()
    subprocess.run(["git","fetch",str(bundle),"refs/heads/f86-checked-cap-construction"],cwd=ROOT,check=True)
    subprocess.run(["git","checkout","--detach",P["source_commit"]],cwd=ROOT,check=True)
    write(OUT/"source_binding.json",{"source_commit":P["source_commit"],"tree":P["source_tree"],
        "source_pins":checked_sources(),"original_gate_status":P["old_gate_status"],
        "bundle_sha256":br["sha256"],"artifact_sha256":sha(z)})
    print("PINNED_FAILED_SOURCE_AND_ORIGINAL_ARTIFACT_VERIFIED",flush=True)
def export_cache(label):
    dest=OUT/label;dest.mkdir(exist_ok=False)
    records=[];by_module={}
    for module in P["failed_modules"]:
        stem=module.rsplit(".",1)[1]
        matches=sorted(p for p in CACHE.rglob(stem+".*") if p.is_file() and not p.is_symlink())
        found=False
        for path in matches:
            rel=path.relative_to(CACHE)
            # Match full module path, not another module sharing the final name.
            if "/".join(module.split("."))+"." not in str(rel):continue
            out=dest/rel;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,out)
            row={"module":module,"cache_path":str(rel),"sha256":sha(path),
                 "bytes":path.stat().st_size,"mode":stat.S_IMODE(path.stat().st_mode)}
            assert sha(out)==row["sha256"];records.append(row)
            if path.suffix in (".trace",".log",".json"):
                txt=out.read_text(errors="replace")
                if re.search(r'(?im)(^|\n).*?\berror\b|"severity"\s*:\s*"error"',txt):
                    found=True
                    print("RECOVERED_CACHE_LOG "+module+" "+str(rel),flush=True)
                    print(txt,flush=True)
        by_module[module]=found
    observation=json.loads((OUT/"cache_observation.json").read_text())
    write(dest/"manifest.json",{"cache_observation":observation,"files":records,
        "cached_error_text_found":by_module,"note":"Raw pre-existing cached evidence; no proof acceptance inferred."})
    return by_module
def inspect():
    restored=os.environ.get("RESTORED_CACHE_KEY","")
    exact=os.environ.get("ORIGINAL_CACHE_HIT","")=="true"
    if exact: assert restored==P["authentic_cache_key"]
    observation={"requested_original_cache_key":P["authentic_cache_key"],
        "restored_cache_key":restored or None,"original_cache_exact_hit":exact,
        "original_cached_diagnostics_available":exact,
        "fallback_scope":"Official current/base/default-branch cache access only; no cache save.",
        "cache_miss_cause":"UNPROVED" if not exact else None}
    write(OUT/"cache_observation.json",observation)
    checked_sources()
    found=export_cache("cache_before_any_reproduction")
    missing=[m for m in P["failed_modules"] if not exact or not found[m]]
    write(OUT/"diagnostic_plan.json",{"original_cache_exact_hit":exact,
        "cache_observation":observation,"modules_needing_log_reproduction":missing,
        "proof_gate_pass":False,"source_mutation":False})
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:f.write("needs_build="+("true" if missing else "false")+"\n")
    print(json.dumps({"original_cached_errors":found,"reproduce_only":missing}),flush=True)
def reproduce():
    checked_sources()
    modules=json.loads((OUT/"diagnostic_plan.json").read_text())["modules_needing_log_reproduction"]
    assert set(modules)<=set(P["failed_modules"])
    out=OUT/"reproduction";out.mkdir()
    env=dict(os.environ,LEAN_NUM_THREADS="1")
    with (out/"compiler_version.log").open("wb") as f:
        r=subprocess.run(["lake","env","lean","--version"],cwd=ROOT/"lean",env=env,stdout=f,stderr=subprocess.STDOUT)
    assert r.returncode==0
    for module in modules:
        folder=out/module;folder.mkdir()
        log=folder/"lake_build_full.log"
        started=time.monotonic();timed_out=False
        with log.open("wb") as f:
            child=subprocess.Popen(["lake","build",module],cwd=ROOT/"lean",env=env,
                                   stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
            try: code=child.wait(timeout=600)
            except subprocess.TimeoutExpired:
                timed_out=True;os.killpg(child.pid,signal.SIGKILL);code=child.wait()
        receipt={"module":module,"source_commit":P["source_commit"],"command":["lake","build",module],
            "returncode":code,"timeout_kill":timed_out,"wall_seconds":time.monotonic()-started,
            "log_sha256":sha(log),"log_bytes":log.stat().st_size,
            "original_gate_still_failed":True,"canonical_gate":False,"kernel_replay":False}
        write(folder/"receipt.json",receipt)
        print("BEGIN_FULL_LEAF_DIAGNOSTICS "+module,flush=True)
        print(log.read_text(errors="replace"),flush=True)
        print("END_FULL_LEAF_DIAGNOSTICS "+json.dumps(receipt,sort_keys=True),flush=True)
    checked_sources();export_cache("cache_after_reproduction")
def finish():
    checked_sources()
    plan=json.loads((OUT/"diagnostic_plan.json").read_text())
    rs=[]
    for p in sorted((OUT/"reproduction").glob("*/receipt.json")) if (OUT/"reproduction").exists() else []:
        rs.append(json.loads(p.read_text()))
    write(OUT/"diagnostic_receipt.json",{"status":"DIAGNOSTIC_COLLECTION_COMPLETE_NO_CANONICAL_PROOF_PASS",
        "failed_original_run":P["failed_run_id"],"source_commit":P["source_commit"],
        "cache_observation":json.loads((OUT/"cache_observation.json").read_text()),
        "plan":plan,"leaf_reproductions":rs,
        "source_pins_after":checked_sources(),"no_remote_push":True,"no_existing_source_edits":True,
        "no_new_kernel_replay_or_axiom_gate":True})
    print("DIAGNOSTIC_COLLECTION_COMPLETE_NO_CANONICAL_PROOF_PASS",flush=True)
if __name__=="__main__":
    {"prepare":prepare,"inspect":inspect,"reproduce":reproduce,"finish":finish}[sys.argv[1]]()
