#!/usr/bin/env python3
"""Restore three already verified objects from one immutable public Actions artifact."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, sys, tempfile, zipfile
def digest(data):
    return hashlib.sha256(data).hexdigest()
def main():
    root=Path.cwd().resolve()
    plan_path=root/"research/ci/2fda_eight_width6_recovery/source_pins.json"
    assert digest(plan_path.read_bytes())==os.environ["PINS_SHA256"]
    plan=json.loads(plan_path.read_text())
    assert digest(Path(__file__).read_bytes())==plan["seed_script_sha256"]
    assert os.environ["GITHUB_REF_NAME"]==plan["branch"]
    archive_path=Path(sys.argv[1])
    h=hashlib.sha256()
    with archive_path.open("rb") as stream:
        for chunk in iter(lambda:stream.read(1048576),b""): h.update(chunk)
    assert h.hexdigest()==plan["seed_artifact"]["sha256"]
    cache=root/"lean/.lake/2fda-eight-width6-recovery-cache"
    restored=[]
    with zipfile.ZipFile(archive_path) as archive:
        names=[x.filename for x in archive.infolist()]
        assert len(names)==len(set(names))
        for name in names:
            p=PurePosixPath(name)
            assert not p.is_absolute() and ".." not in p.parts
        for module in plan["seed_artifact"]["modules"]:
            b=plan["modules"][module]
            suffix="reused/"+module.replace(".","_")+"/files.json"
            found=[n for n in names if n.endswith("/"+suffix) or n==suffix]
            assert len(found)==1, (module,found)
            member=found[0]
            prefix=member.removesuffix("files.json")
            files=json.loads(archive.read(member))
            expected={"source.lean","object.olean","receipt.json","build.log","replay.log","audit.log"}
            assert set(files)==expected
            data={name:archive.read(prefix+name) for name in expected}
            assert all(digest(data[name])==files[name] for name in expected)
            r=json.loads(data["receipt.json"])
            assert r==plan["seed_artifact"]["receipts"][module]
            assert r["status"]=="passed" and r["strict_object_and_replayed_object_identical"]
            assert digest(data["source.lean"])==b["source_sha256"]==r["source_sha256"]
            assert digest(data["object.olean"])==r["object_sha256"]
            for field,name in (("build","build.log"),("replay","replay.log"),("endpoint_audit","audit.log")):
                assert r[field]["status"]=="passed" and r[field]["exit_code"]==0 and not r[field]["wall_timeout"]
                assert digest(data[name])==r[field]["log_sha256"]
            target=cache/module.replace(".","_")/b["source_sha256"]
            if target.exists():
                actual=json.loads((target/"files.json").read_text())
                assert set(actual)==expected
                assert all(digest((target/name).read_bytes())==actual[name] for name in expected)
                assert json.loads((target/"receipt.json").read_text())==r
            else:
                target.parent.mkdir(parents=True,exist_ok=True)
                tmp=Path(tempfile.mkdtemp(prefix=b["source_sha256"]+".seed-",dir=target.parent))
                for name,body in data.items(): (tmp/name).write_bytes(body)
                (tmp/"files.json").write_bytes(archive.read(member))
                tmp.rename(target)
            restored.append({"module":module,"source_sha256":b["source_sha256"],"object_sha256":r["object_sha256"]})
    print(json.dumps({"status":"passed","artifact_sha256":plan["seed_artifact"]["sha256"],
      "restored":restored,"compiler_invocations":0,"mathematical_queries":0}),flush=True)
if __name__=="__main__":
    main()
