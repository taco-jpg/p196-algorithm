#!/usr/bin/env python3
"""Verify and materialize a pinned tooling export; never execute a proof."""
import argparse
import hashlib
import json
import os
import shlex
import stat
import subprocess
import tarfile
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""):h.update(b)
    return h.hexdigest()

def safe_name(name):
    p=PurePosixPath(name)
    assert not p.is_absolute() and ".." not in p.parts and "\\" not in name,name
    assert p.parts and p.as_posix().rstrip("/")==name.rstrip("/"),name
    return p

def atomic_json(path,data):
    raw=(json.dumps(data,indent=2,sort_keys=True)+"\n").encode()
    fd,name=tempfile.mkstemp(dir=path.parent,prefix=path.name+".")
    with os.fdopen(fd,"wb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    os.replace(name,path)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--artifact",type=Path,required=True)
    parser.add_argument("--artifact-sha256",required=True)
    parser.add_argument("--destination",type=Path,required=True)
    args=parser.parse_args()
    assert digest(args.artifact)==args.artifact_sha256
    dest=args.destination.absolute()
    assert not dest.exists(),"fresh destination required"
    dest.mkdir(parents=True)
    evidence=dest/"export_evidence";evidence.mkdir()
    try:
        with zipfile.ZipFile(args.artifact) as z:
            assert z.testzip() is None
            seen=set()
            for info in z.infolist():
                rel=safe_name(info.filename)
                assert info.filename not in seen
                seen.add(info.filename)
                mode=info.external_attr>>16
                assert not stat.S_ISLNK(mode),"ZIP symlink rejected"
                if info.is_dir():
                    (evidence/rel).mkdir(parents=True,exist_ok=True);continue
                target=evidence/rel;target.parent.mkdir(parents=True,exist_ok=True)
                with z.open(info) as source,target.open("xb") as out:
                    for b in iter(lambda:source.read(1024*1024),b""):out.write(b)
        receipt=json.loads((evidence/"export_receipt.json").read_text())
        manifest_path=evidence/"runtime_manifest.json"
        assert receipt["status"]=="PASS_TOOL_EXPORT"
        assert receipt["p196_compilations"]==receipt["p196_replays"]==0
        assert digest(manifest_path)==receipt["manifest_sha256"]
        manifest=json.loads(manifest_path.read_text())
        assert manifest["lean_sha256"]==LEAN_SHA
        assert manifest["checker_sha256"]==CHECKER_SHA
        assert manifest["checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
        outcomes=json.loads((evidence/"job_outcomes.json").read_text())
        mandatory=["SCOPE_OUTCOME","MAINTENANCE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","PACKAGE_OUTCOME"]
        assert all(outcomes["outcomes"].get(k)=="success" for k in mandatory),outcomes
        assert outcomes["outcomes"].get("CATALOG_OUTCOME") in ("success","failure"),outcomes
        catalogue=json.loads((evidence/"catalog_outcomes.json").read_text())
        assert [x["name"] for x in catalogue]==["catalog-write","catalog-check","references-check"]
        catalogue_ok=all(x["returncode"]==0 for x in catalogue)
        assert catalogue_ok==(outcomes["outcomes"]["CATALOG_OUTCOME"]=="success")
        bundle=evidence/"runtime.tar.gz"
        assert bundle.stat().st_size==receipt["bundle_bytes"]
        assert digest(bundle)==receipt["bundle_sha256"]
        rows={r["path"]:r for r in manifest["files"]}
        assert len(rows)==len(manifest["files"])
        observed=set();links=[]
        with tarfile.open(bundle,"r:gz") as tar:
            for member in tar:
                rel=safe_name(member.name)
                assert len(rel.parts)>=2 and rel.parts[:2] in [
                    ("runtime","toolchain"),("runtime","checker"),("runtime","system-libraries")]
                assert member.name in rows and member.name not in observed
                observed.add(member.name);row=rows[member.name]
                target=dest/rel
                if row["type"]=="directory":
                    assert member.isdir()
                    target.mkdir(parents=True,exist_ok=True)
                elif row["type"]=="symlink":
                    assert member.issym() and member.linkname==row["target"]
                    links.append((target,row["target"],rel.parts[1]))
                else:
                    assert row["type"]=="file" and member.isfile()
                    assert member.size==row["bytes"]
                    assert not (row["mode"] & (stat.S_ISUID|stat.S_ISGID))
                    target.parent.mkdir(parents=True,exist_ok=True)
                    h=hashlib.sha256()
                    with tar.extractfile(member) as source,target.open("xb") as out:
                        for b in iter(lambda:source.read(1024*1024),b""):
                            h.update(b);out.write(b)
                    assert h.hexdigest()==row["sha256"],member.name
                    os.chmod(target,row["mode"])
        assert observed==set(rows)
        for target,link,part in links:
            assert not Path(link).is_absolute()
            target.parent.mkdir(parents=True,exist_ok=True)
            assert (target.parent/link).resolve().is_relative_to(dest/"runtime"/part)
            target.symlink_to(link)
        for target,link,part in links:
            assert target.resolve(strict=True).is_relative_to(dest/"runtime"/part)
        for row in manifest["files"]:
            if row["type"]=="file":
                path=dest/row["path"]
                assert path.stat().st_size==row["bytes"] and digest(path)==row["sha256"]
        lean=dest/manifest["lean_path"];checker=dest/manifest["checker_path"]
        assert digest(lean)==LEAN_SHA and digest(checker)==CHECKER_SHA
        env=dict(os.environ)
        env["LEAN_SYSROOT"]=str(dest/"runtime/toolchain")
        env["PATH"]=str(dest/"runtime/toolchain/bin")+os.pathsep+env.get("PATH","")
        env["LD_LIBRARY_PATH"]=str(dest/"runtime/toolchain/lib/lean")+os.pathsep+str(dest/"runtime/toolchain/lib")
        version=subprocess.run([str(lean),"--version"],env=env,text=True,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True,timeout=30).stdout
        assert "version 4.19.0" in version
        links_evidence=[]
        for binary in [lean,checker]:
            check=subprocess.run(["ldd",str(binary)],env=env,text=True,
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=30)
            assert "not found" not in check.stdout
            assert check.returncode==0 or any(t in check.stdout for t in
                ("not a dynamic executable","statically linked")),check.stdout
            links_evidence.append({"path":str(binary),"returncode":check.returncode,"output":check.stdout})
        envfile=dest/"runtime-env.sh"
        envfile.write_text("export P196_RUNTIME_ROOT="+shlex.quote(str(dest/"runtime"))+"\n"+
            "export LEAN_SYSROOT="+shlex.quote(str(dest/"runtime/toolchain"))+"\n"+
            "export PATH="+shlex.quote(str(dest/"runtime/toolchain/bin"))+':"$PATH"\n'+
            "export LD_LIBRARY_PATH="+shlex.quote(env["LD_LIBRARY_PATH"])+"\n"+
            "export P196_LEAN="+shlex.quote(str(lean))+"\n"+
            "export P196_CHECKER="+shlex.quote(str(checker))+"\n")
        ready={"status":"READY_PINNED_TOOLS_ONLY","artifact_sha256":args.artifact_sha256,
            "bundle_sha256":receipt["bundle_sha256"],"manifest_sha256":receipt["manifest_sha256"],
            "lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,"lean":str(lean),"checker":str(checker),
            "version_output":version.strip(),"dynamic_link_evidence":links_evidence,
            "records_verified":len(rows),"p196_compilations":0,"p196_replays":0,
            "tool_probes":["lean --version","ldd lean","ldd lean4checker"],
            "environment_file":str(envfile),"bundled_library_path":env["LD_LIBRARY_PATH"],
            "repository_catalog_outcome":outcomes["outcomes"]["CATALOG_OUTCOME"],
            "catalogue_results":catalogue,
            "whole_workflow_catalog_failure_preserved":not catalogue_ok}
        atomic_json(dest/"NATIVE_RUNTIME_READY.json",ready)
        print(json.dumps(ready,indent=2,sort_keys=True))
    except BaseException as error:
        atomic_json(dest/"NATIVE_RUNTIME_FAILED.json",{"status":"INCOMPLETE","error":str(error),
            "error_type":type(error).__name__,"p196_compilations":0,"p196_replays":0})
        raise

if __name__=="__main__":main()
