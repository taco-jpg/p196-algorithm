#!/usr/bin/env python3
"""Restore absent accepted caches from run5; never invoke Lean or lean4checker."""
from pathlib import Path
import hashlib, importlib.util, json, os, shutil, sys, tempfile, traceback
INTAKE_SHA = "038496ec04e6b1d3037dcd6d4161831677cb7da39c188e15730f2042ce298ad8"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
CONTROLLER_SHA = "2ce867d9a2fdb3fe0990ff07e0979a677c2957e391a87770758d64edf1943306"
def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as source:
        for b in iter(lambda:source.read(1048576),b""): h.update(b)
    return h.hexdigest()
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module
def write_json(path,value):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    temporary=path.with_name(path.name+".tmp")
    temporary.write_text(json.dumps(value,indent=2)+"\n"); temporary.replace(path)
def present(path):
    return os.path.lexists(path)
def check_cache(directory,prepared,cache_files):
    assert directory.is_dir() and not directory.is_symlink()
    assert {p.name for p in directory.iterdir()}==cache_files|{"files.json"}
    assert (directory/"files.json").is_file() and not (directory/"files.json").is_symlink()
    files=json.loads((directory/"files.json").read_text())
    assert set(files)==cache_files
    for name,h in files.items():
        assert (directory/name).is_file() and not(directory/name).is_symlink()
        assert sha(directory/name)==h
        if name=="receipt.json":
            assert json.loads((directory/name).read_text())==json.loads((prepared/name).read_text())
        else: assert sha(directory/name)==sha(prepared/name)
def main():
    repo=Path.cwd().resolve()
    archive=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]).resolve()
    assert sha(__file__)==sys.argv[3]
    assert not present(out),"Preserve earlier restoration output."
    out.mkdir(parents=True)
    report={"schema":1,"status":"running","source_commit":os.environ.get("GITHUB_SHA"),
      "compiler_invoked":False,"checker_invoked":False,"restored":[],"existing_unchanged":[],
      "historical_failed_preflight":{"run_id":51590626693,
        "receipt_commit":"47b95609384553c18af1884a67efbf25c3eb4c49",
        "preflight_sha256":"0fb3bc37916e71580de402a354cf5e3475beb5973bffdac20a16549b6c7ef813",
        "pending_target_compilers_started":False}}
    result=out/"restoration.json"
    write_json(result,report)
    try:
        assert os.environ["GITHUB_REF_NAME"]=="research/e8-eight-head-recovery"
        assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        helper=repo/"research/ci/e8_run5_artifact/intake.py"
        utility=repo/"research/ci/d13_spatial4_periodfree/gate.py"
        controller=repo/"research/ci/e8_eight_head_recovery/gate.py"
        plan_path=repo/"research/ci/e8_eight_head_recovery/source_pins.json"
        assert sha(helper)==INTAKE_SHA and sha(utility)==UTILITY_SHA and sha(controller)==CONTROLLER_SHA
        assert sha(plan_path)==os.environ["PINS_SHA256"]
        intake=load("e8_run5_intake",helper); util=load("e8_prior_gate_utility",utility)
        verified=intake.verify_and_extract(archive,out/"original-artifact",util.audit_axioms)
        plan=json.loads(plan_path.read_text())
        assert plan["controller_sha256"]==CONTROLLER_SHA and plan["utility_sha256"]==UTILITY_SHA
        assert plan["base_pins_sha256"]==intake.BASE_PINS_SHA
        assert plan["required_cached_prefix"]==intake.PREFIX
        assert plan["order"][:24]==intake.PREFIX
        assert set(plan["required_cached_objects"])==set(intake.PREFIX)
        cache=repo/"lean/.lake/e8-eight-head-recovery-cache"
        if present(cache): assert cache.is_dir() and not cache.is_symlink()
        prepared_root=out/"prepared-caches"; prepared_root.mkdir()
        previous={}; prepared={}
        for name in intake.PREFIX:
            b=verified["plan"]["modules"][name]; r=verified["receipts"][name]
            assert intake.identity(name,b)==intake.identity(name,plan["modules"][name])
            pin=plan["required_cached_objects"][name]
            assert pin["source_sha256"]==r["source_sha256"] and pin["object_sha256"]==r["object_sha256"]
            assert pin["axioms"]==r["axioms"]
            assert pin["log_sha256"]=={k:r[k]["log_sha256"] for k in ("build","replay","endpoint_audit")}
            material=verified["materials"][name]
            target=prepared_root/name.replace(".","_")
            if material["kind"]=="COPY_EXACT_ACCEPTED_CACHE":
                shutil.copytree(material["directory"],target)
            else:
                target.mkdir()
                shutil.copyfile(material["source"],target/"source.lean")
                shutil.copyfile(material["object"],target/"object.olean")
                for key,filename in (("build","build.log"),("replay","replay.log"),("endpoint_audit","audit.log")):
                    shutil.copyfile(material["logs"][key],target/filename)
                wrapped=dict(r,recovery_compiler_sha256=intake.COMPILER_SHA,
                  recovery_checker_sha256=intake.CHECKER_SHA,recovery_previous_objects=dict(previous),
                  recovery_source_commit=intake.SOURCE_COMMIT,
                  recovery_cache_identity=intake.identity(name,b))
                write_json(target/"receipt.json",wrapped)
                files={p.name:sha(p) for p in sorted(target.iterdir()) if p.is_file()}
                assert set(files)==intake.CACHE_FILES
                write_json(target/"files.json",files)
            check_cache(target,target,intake.CACHE_FILES)
            previous[name]=r["object_sha256"]; prepared[name]=target
        # Detect every conflict before mutating any canonical cache directory.
        for name,target in prepared.items():
            b=verified["plan"]["modules"][name]
            destination=cache/name.replace(".","_")/b["source_sha256"]
            if present(destination.parent):
                assert destination.parent.is_dir() and not destination.parent.is_symlink()
            if present(destination):
                check_cache(destination,target,intake.CACHE_FILES)
        report.update(status="all_inputs_verified_before_cache_writes",artifact_sha256=intake.ARCHIVE_SHA,
          manifest_files=604,base_pairs=116,accepted_objects=24,
          original_reused_caches=9,original_new_target_receipts=15,
          zip_inventory=verified["zip_inventory"],
          original_source_commit=intake.SOURCE_COMMIT,
          metadata_scope="First9 exact accepted cache copies; last15 only controller recovery fields reconstructed from unchanged original paired receipts.")
        write_json(result,report)
        for name,target in prepared.items():
            b=verified["plan"]["modules"][name]
            destination=cache/name.replace(".","_")/b["source_sha256"]
            if present(destination):
                check_cache(destination,target,intake.CACHE_FILES)
                report["existing_unchanged"].append(name)
            else:
                destination.parent.mkdir(parents=True,exist_ok=True)
                temporary=Path(tempfile.mkdtemp(prefix=b["source_sha256"]+".restore-",dir=destination.parent))
                report.setdefault("temporary_directories",[]).append(str(temporary))
                write_json(result,report)
                for p in target.iterdir():
                    assert p.is_file() and not p.is_symlink()
                    shutil.copyfile(p,temporary/p.name)
                check_cache(temporary,target,intake.CACHE_FILES)
                assert not present(destination),"A concurrent cache writer appeared; refuse overwrite."
                temporary.rename(destination)
                report["restored"].append(name)
            check_cache(destination,target,intake.CACHE_FILES)
            report.setdefault("entries",[]).append({"module":name,"path":str(destination),
              "source_sha256":b["source_sha256"],"object_sha256":verified["receipts"][name]["object_sha256"],
              "receipt_sha256":sha(destination/"receipt.json"),"manifest_sha256":sha(destination/"files.json"),
              "origin":verified["materials"][name]})
            write_json(result,report)
        report["status"]="passed"
        report["original_paired_receipts_unchanged"]=True
        assert sha(archive)==intake.ARCHIVE_SHA
    except BaseException as error:
        report.update(status="failed",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        write_json(result,report)
        write_json(out/"artifact_files.json",{p.relative_to(out).as_posix():sha(p)
          for p in out.rglob("*") if p.is_file()})
        print(json.dumps({"status":report["status"],"receipt":str(result)}),flush=True)
if __name__=="__main__":
    main()
