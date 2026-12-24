#!/usr/bin/env python3
"""Verify the exact accepted run5 artifact without rebuilding any proof."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, stat, zipfile
ARTIFACT_ID = 17766669732
ARCHIVE_SHA = "3e790468f5105e3dcfd0b2907c2ea5f853307cac16accdb5fa6da2944f03a3ac"
ARCHIVE_BYTES = 70429361
MANIFEST_SHA = "fde91c26253743fcca1865d81ec3d92838a05da76f7f7f11359da45b40a95a25"
MASTER_SHA = "c56c69b6a002c626edc6af06f0d78c4c877cfa2047a100de2962f8c95cf60a07"
PLAN_SHA = "5b9b6ac0dce4db8e52110feaab37b596280627bf52818b6857df93b4579872c2"
BASE_PINS_SHA = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BASE_ZIP_SHA = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
SOURCE_COMMIT = "1f6bc60e58c1359f1208cf4a058731872b9e84f5"
PREFIX = [
 "P196.MovingWall.NineWireCore",
 "P196.NeutralNineCap.FrontierZeroCycle",
 "P196.NeutralNineCap.EightBulkRotation",
 "P196.NeutralNineCap.EightBulkShiftOneHeadTrace",
 "P196.NeutralNineCap.EightBulkShiftOneTwoColumnTrace",
 "P196.NeutralNineCap.EightBulkShiftOneHeadSupport",
 "P196.NeutralNineCap.EightBulkShiftOneThreeColumn",
 "P196.UniformCapGluing.SixChecker",
 "P196.UniformCapAccounting.Charge",
 "P196.UniformCapGluing.Right114",
 "P196.NeutralNineCap.EightBulkMass",
 "P196.NeutralNineCap.EightBulkCuts",
 "P196.NeutralNineCap.EightBulkPeriod",
 "P196.NeutralNineCap.EightBulkCutPeriod",
 "P196.NeutralNineCap.EightBulkWidth",
 "P196.NeutralNineCap.EightBulkSmallCapStep",
 "P196.NeutralNineCap.EightBulkSmallCapRun",
 "P196.NeutralNineCap.EightBulkSuccessor",
 "P196.NeutralNineCap.EightBulkOpeningHeadArithmetic",
 "P196.NeutralNineCap.EightBulkOpeningHead",
 "P196.NeutralNineCap.EightBulkFirstCropLowerBound",
 "P196.NeutralNineCap.EightBulkOpeningSecondNineArithmetic",
 "P196.NeutralNineCap.EightBulkOpeningSecondNine",
 "P196.NeutralNineCap.EightBulkFirstCropSupport"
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
def safe_relative(name):
    assert isinstance(name,str) and name and "\\" not in name and "\x00" not in name
    rel=PurePosixPath(name)
    assert not rel.is_absolute() and ".." not in rel.parts and ":" not in rel.parts[0]
    assert rel.as_posix()==name and all(p not in ("",".","..") for p in rel.parts)
    return rel
def verify_and_extract(archive_path,destination,audit_axioms):
    archive_path,destination=Path(archive_path),Path(destination)
    assert archive_path.is_file() and not archive_path.is_symlink()
    assert archive_path.stat().st_size==ARCHIVE_BYTES and sha(archive_path)==ARCHIVE_SHA
    assert not destination.exists(),"Never overwrite an earlier intake."
    destination.mkdir(parents=True)
    with zipfile.ZipFile(archive_path) as archive:
        infos=archive.infolist()
        names=[x.filename for x in infos]
        assert len(names)==len(set(names)),"Duplicate ZIP member."
        assert sum(x.file_size for x in infos)<=2*1024**3
        main_files=set()
        for info in infos:
            path_name=info.filename[:-1] if info.is_dir() else info.filename
            rel=safe_relative(path_name)
            allowed=(rel.parts[0] in {"e8-eight-head","e8-cache-restoration"} or
              path_name in {"e8-eight-head-driver.log","e8-cache-preflight.json","e8-run2-original.zip"})
            assert allowed,("Unexpected transport member",info.filename)
            mode=info.external_attr>>16
            assert not(info.flag_bits&1),"Encrypted ZIP member."
            if info.is_dir(): assert stat.S_IFMT(mode) in (0,stat.S_IFDIR)
            else:
                assert stat.S_IFMT(mode) in (0,stat.S_IFREG),"Non-regular ZIP member."
                if rel.parts[0]=="e8-eight-head": main_files.add(info.filename)
        manifest_name="e8-eight-head/artifact_files.json"
        raw=archive.read(manifest_name)
        assert hashlib.sha256(raw).hexdigest()==MANIFEST_SHA
        manifest=json.loads(raw)
        assert isinstance(manifest,dict) and len(manifest)==604
        for name,digest in manifest.items():
            safe_relative(name)
            assert isinstance(digest,str) and re.fullmatch(r"[0-9a-f]{64}",digest)
        expected={"e8-eight-head/"+name:digest for name,digest in manifest.items()}
        expected[manifest_name]=MANIFEST_SHA
        assert main_files==set(expected),"The complete main payload must match its exact manifest."
        for name,digest in expected.items():
            info=archive.getinfo(name); rel=safe_relative(name)
            assert not info.is_dir()
            target=destination.joinpath(*rel.parts); target.parent.mkdir(parents=True,exist_ok=True)
            h=hashlib.sha256(); count=0
            with archive.open(info) as src,target.open("xb") as dst:
                for block in iter(lambda:src.read(1048576),b""):
                    dst.write(block); h.update(block); count+=len(block)
            assert count==info.file_size and h.hexdigest()==digest,(name,"Byte mismatch")
            target.chmod(0o444)
        zip_inventory={"total_entries":len(infos),"main_manifest_files":604,
          "main_manifest_and_payload_files":len(expected),
          "unloaded_transport_entries":[n for n in names if n not in expected],
          "all_entries_path_and_type_checked":True,
          "whole_zip_sha256":ARCHIVE_SHA}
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
    assert set(master["cached_verified_modules"])==set(PREFIX[:9])
    assert master["completed_targets"]==PREFIX[9:] and master["cache_completed_modules"]==PREFIX[9:]
    assert set(master["targets"])==set(PREFIX[9:])
    assert not master.get("cache_persistence_errors")
    assert len(base["modules"])==116 and base["payload_sha256"]==BASE_ZIP_SHA
    for member,b in base["files"].items():
        safe_relative(member)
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
        relative="/".join(name.split("."))
        assert b["source"]=="sources/"+relative+".lean" and b["object"]=="lib/"+relative+".olean"
        assert name not in modules and imports(payload/b["source"])==b["imports"]
        assert all(d in modules for d in b["imports"] if d.startswith("P196."))
        assert sha(payload/b["source"])==b["source_sha256"]
        if index<9:
            directory=root/"reused"/name.replace(".","_")
            assert {p.name for p in directory.iterdir()}==CACHE_FILES|{"files.json"}
            files=json.loads((directory/"files.json").read_text())
            assert set(files)==CACHE_FILES
            for filename,pinned in files.items(): assert sha(directory/filename)==pinned
            r=json.loads((directory/"receipt.json").read_text())
            assert r==master["cached_verified_modules"][name]
            assert r["recovery_compiler_sha256"]==COMPILER_SHA
            assert r["recovery_checker_sha256"]==CHECKER_SHA
            assert r["recovery_previous_objects"]==previous
            assert r["recovery_cache_identity"]==identity(name,b)
            if index<5:
                original_commit="1f03cabd4ec823d8e67bd02e32308c5015f4a882"; predecessor_start=0
            elif index<7:
                original_commit="f51512662027259ed620a0c1b2fbb69c7ad852ac"; predecessor_start=5
            else:
                original_commit="e0f95725d73eff202076341d923524d86f77e39a"; predecessor_start=7
            assert r["recovery_source_commit"]==original_commit
            materials[name]={"kind":"COPY_EXACT_ACCEPTED_CACHE","directory":str(directory),
              "original_source_commit":original_commit,"original_receipt_sha256":sha(directory/"receipt.json")}
            logs={"build":directory/"build.log","replay":directory/"replay.log",
              "endpoint_audit":directory/"audit.log"}
            assert sha(directory/"source.lean")==b["source_sha256"]
            assert sha(directory/"object.olean")==r["object_sha256"]
        else:
            original=root/("target-"+str(index-9)+".json")
            r=json.loads(original.read_text())
            assert r==master["targets"][name]
            predecessor_start=9
            logs={key:root/Path(r[key]["log"]).name for key in ("build","replay","endpoint_audit")}
            materials[name]={"kind":"DERIVE_ONLY_CONTROLLER_RECOVERY_METADATA",
              "original_receipt":str(original),"original_receipt_sha256":sha(original),
              "original_source_commit":SOURCE_COMMIT,
              "source":str(payload/b["source"]),"object":str(payload/b["object"]),
              "logs":{key:str(value) for key,value in logs.items()}}
            assert sha(root/("AuditTarget"+str(index-9)+".lean"))==r["audit_source_sha256"]
        predecessors=PREFIX[predecessor_start:index]
        assert r["completed_predecessors"]==predecessors
        assert r["predecessor_objects"]=={n:previous[n] for n in predecessors}
        assert r["module"]==name and r["status"]=="passed" and r["stage"]=="complete"
        assert r["source_sha256"]==b["source_sha256"]
        assert r["source"].endswith("/payload/"+b["source"])
        assert r["object"].endswith("/payload/"+b["object"])
        assert r["source_unchanged"] is True and r["object_unchanged"] is True
        assert r["object_unchanged_after_replay"] is True
        assert r["strict_object_and_replayed_object_identical"] is True
        assert r["endpoints"]==b["endpoints"] and sha(payload/b["object"])==r["object_sha256"]
        for key,path in logs.items():
            action=r[key]
            assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
            assert sha(path)==action["log_sha256"]
            assert action["LEAN_NUM_THREADS"]=="1" and len(action["cpu_affinity"])==1
            assert action["address_space_limit_bytes"]==8*1024**3
        assert r["build"]["command"][1:]==["-j1","-DwarningAsError=true","-o",r["object"],r["source"]]
        assert len(r["replay"]["command"])==2 and r["replay"]["command"][-1]==name
        assert Path(r["replay"]["command"][0]).name=="lean4checker"
        assert r["endpoint_audit"]["command"][1:3]==["-j1","-DwarningAsError=true"]
        audit_text="import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in b["endpoints"])
        assert hashlib.sha256(audit_text.encode()).hexdigest()==r["audit_source_sha256"]
        assert audit_axioms(logs["endpoint_audit"].read_text(),b["endpoints"])==r["axioms"]
        assert audit_axioms(logs["build"].read_text(),b["endpoints"])==r["build_axioms"]==r["axioms"]
        receipts[name]=r
        modules[name]=dict(b,object_sha256=r["object_sha256"])
        previous[name]=r["object_sha256"]
    actual={p.relative_to(payload).as_posix() for p in (payload/"lib").rglob("*.olean")}
    assert actual=={b["object"] for b in modules.values()} and len(modules)==140
    assert sha(archive_path)==ARCHIVE_SHA
    return {"root":root,"payload":payload,"base":base,"plan":plan,"master":master,
      "modules":modules,"receipts":receipts,"materials":materials,"manifest":manifest,
      "destination":destination,"zip_inventory":zip_inventory}
