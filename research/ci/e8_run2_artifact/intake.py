#!/usr/bin/env python3
"""Verify the exact accepted run2 artifact without rebuilding any proof."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, stat, zipfile
ARTIFACT_ID = 17762454519
ARCHIVE_SHA = "79d78f3c2e27546aced201e6d599ddf23fc8a87900498cdab3069b831f0bf989"
ARCHIVE_BYTES = 21776385
MANIFEST_SHA = "8e92f29d525ee35065004f6335958cf1143a524ff33bd8294af8e347e8985900"
MASTER_SHA = "8d4b2b68a8f4dccdac30b7eb2e58a778590cc5f006c5cc9ff375d24576ac1ecb"
PLAN_SHA = "7ca587ade449525ddb6ff194878cf9f7c763738a01e72092f6056831a09eb477"
BASE_PINS_SHA = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BASE_ZIP_SHA = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
SOURCE_COMMIT = "f51512662027259ed620a0c1b2fbb69c7ad852ac"
DRIVER_SHA = "e986b4720e9fdd290eafddbec0f6d01c496df0f4f777b23fb431e2822f39a8f7"
PREFIX = [
 "P196.MovingWall.NineWireCore",
 "P196.NeutralNineCap.FrontierZeroCycle",
 "P196.NeutralNineCap.EightBulkRotation",
 "P196.NeutralNineCap.EightBulkShiftOneHeadTrace",
 "P196.NeutralNineCap.EightBulkShiftOneTwoColumnTrace",
 "P196.NeutralNineCap.EightBulkShiftOneHeadSupport",
 "P196.NeutralNineCap.EightBulkShiftOneThreeColumn",
]
CACHE_FILES = {"source.lean","object.olean","receipt.json","build.log","replay.log","audit.log"}
def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda:stream.read(1048576),b""): h.update(block)
    return h.hexdigest()
def imports(path):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",Path(path).read_text(),re.M)
def identity(name,b):
    return {"schema":2,"module":name,"source":b["source"],"object":b["object"],
      "imports":b["imports"],"source_sha256":b["source_sha256"],"endpoints":b["endpoints"],
      "base_pins_sha256":BASE_PINS_SHA,"base_zip_sha256":BASE_ZIP_SHA,"utility_sha256":UTILITY_SHA}
def verify_and_extract(archive_path,destination,audit_axioms):
    archive_path,destination=Path(archive_path),Path(destination)
    assert archive_path.stat().st_size==ARCHIVE_BYTES and sha(archive_path)==ARCHIVE_SHA
    assert not destination.exists(),"Never overwrite an earlier intake."
    destination.mkdir(parents=True)
    with zipfile.ZipFile(archive_path) as archive:
        infos=archive.infolist()
        names=[x.filename for x in infos]
        assert len(names)==len(set(names))==440
        manifest_name="e8-eight-head/artifact_files.json"
        raw=archive.read(manifest_name)
        assert hashlib.sha256(raw).hexdigest()==MANIFEST_SHA
        manifest=json.loads(raw)
        assert len(manifest)==438
        expected={"e8-eight-head/"+n:h for n,h in manifest.items()}
        expected[manifest_name]=MANIFEST_SHA
        expected["e8-eight-head-driver.log"]=DRIVER_SHA
        assert set(names)==set(expected)
        assert sum(x.file_size for x in infos)<=1024**3
        for info in infos:
            rel=PurePosixPath(info.filename)
            assert not rel.is_absolute() and ".." not in rel.parts
            assert not info.is_dir() and stat.S_ISREG(info.external_attr>>16)
            assert not(info.flag_bits&1)
            target=destination.joinpath(*rel.parts); target.parent.mkdir(parents=True,exist_ok=True)
            h=hashlib.sha256(); count=0
            with archive.open(info) as src,target.open("xb") as dst:
                for block in iter(lambda:src.read(1048576),b""):
                    dst.write(block); h.update(block); count+=len(block)
            assert count==info.file_size and h.hexdigest()==expected[info.filename]
            target.chmod(0o444)
    root=destination/"e8-eight-head"; payload=root/"payload"
    assert sha(root/"strict-object-verification.json")==MASTER_SHA
    assert sha(root/"source_pins.json")==PLAN_SHA and sha(root/"base-pins.json")==BASE_PINS_SHA
    master=json.loads((root/"strict-object-verification.json").read_text())
    plan=json.loads((root/"source_pins.json").read_text())
    base=json.loads((root/"base-pins.json").read_text())
    assert master["status"]=="passed" and master["source_commit"]==SOURCE_COMMIT
    assert master["compiler_sha256"]==COMPILER_SHA and master["checker_sha256"]==CHECKER_SHA
    assert master["checker_commit"]==CHECKER_COMMIT
    assert master["base_pins_sha256"]==BASE_PINS_SHA and master["base_zip_sha256"]==BASE_ZIP_SHA
    assert master["source_plan_sha256"]==PLAN_SHA and master["base_imports_rebuilt"] is False
    assert master["all_input_bytes_unchanged"] is True
    assert master["strict_objects_and_replayed_objects_identical"] is True
    assert plan["order"]==PREFIX and set(plan["modules"])==set(PREFIX)
    assert set(master["cached_verified_modules"])==set(PREFIX[:5])
    assert master["completed_targets"]==PREFIX[5:] and master["cache_completed_modules"]==PREFIX[5:]
    assert not master.get("cache_persistence_errors")
    assert len(base["modules"])==116 and base["payload_sha256"]==BASE_ZIP_SHA
    for member,b in base["files"].items():
        path=payload/member
        assert manifest["payload/"+member]==b["sha256"]
        assert path.stat().st_size==b["bytes"] and sha(path)==b["sha256"]
    modules=dict(base["modules"])
    for name,b in base["modules"].items():
        assert imports(payload/b["source"])==b["imports"]
        assert all(d in base["modules"] for d in b["imports"] if d.startswith("P196."))
        assert sha(payload/b["source"])==b["source_sha256"]
        assert sha(payload/b["object"])==b["object_sha256"]
    previous={}; receipts={}; materials={}
    for index,name in enumerate(PREFIX):
        b=plan["modules"][name]
        assert name not in modules and imports(payload/b["source"])==b["imports"]
        assert all(d in modules for d in b["imports"] if d.startswith("P196."))
        assert sha(payload/b["source"])==b["source_sha256"]
        if index<5:
            directory=root/"reused"/name.replace(".","_")
            files=json.loads((directory/"files.json").read_text())
            assert set(files)==CACHE_FILES
            for filename,pinned in files.items(): assert sha(directory/filename)==pinned
            r=json.loads((directory/"receipt.json").read_text())
            assert r==master["cached_verified_modules"][name]
            assert r["recovery_compiler_sha256"]==COMPILER_SHA
            assert r["recovery_checker_sha256"]==CHECKER_SHA
            assert r["recovery_previous_objects"]==previous
            assert r["recovery_cache_identity"]==identity(name,b)
            materials[name]={"kind":"COPY_EXACT_ACCEPTED_CACHE","directory":str(directory)}
            logs={"build":directory/"build.log","replay":directory/"replay.log",
              "endpoint_audit":directory/"audit.log"}
            assert sha(directory/"source.lean")==b["source_sha256"]
            assert sha(directory/"object.olean")==r["object_sha256"]
        else:
            original=root/("target-"+str(index-5)+".json")
            r=json.loads(original.read_text())
            assert r==master["targets"][name]
            logs={key:root/Path(r[key]["log"]).name for key in ("build","replay","endpoint_audit")}
            materials[name]={"kind":"DERIVE_ONLY_CONTROLLER_RECOVERY_METADATA",
              "original_receipt":str(original),"original_receipt_sha256":sha(original),
              "source":str(payload/b["source"]),"object":str(payload/b["object"]),
              "logs":{key:str(value) for key,value in logs.items()}}
        assert r["module"]==name and r["status"]=="passed"
        assert r["source_sha256"]==b["source_sha256"]
        assert r["source_unchanged"] is True and r["object_unchanged"] is True
        assert r["strict_object_and_replayed_object_identical"] is True
        assert r["endpoints"]==b["endpoints"] and sha(payload/b["object"])==r["object_sha256"]
        for key,path in logs.items():
            a=r[key]
            assert a["status"]=="passed" and a["exit_code"]==0 and a["wall_timeout"] is False
            assert sha(path)==a["log_sha256"]
        assert "-j1" in r["build"]["command"] and "-DwarningAsError=true" in r["build"]["command"]
        assert r["replay"]["command"][-1]==name
        assert audit_axioms(logs["endpoint_audit"].read_text(),b["endpoints"])==r["axioms"]
        assert r["build_axioms"]==r["axioms"]
        receipts[name]=r
        modules[name]=dict(b,object_sha256=r["object_sha256"])
        previous[name]=r["object_sha256"]
    actual={p.relative_to(payload).as_posix() for p in (payload/"lib").rglob("*.olean")}
    assert actual=={b["object"] for b in modules.values()} and len(modules)==123
    return {"root":root,"payload":payload,"base":base,"plan":plan,"master":master,
      "modules":modules,"receipts":receipts,"materials":materials,"manifest":manifest,
      "destination":destination}
