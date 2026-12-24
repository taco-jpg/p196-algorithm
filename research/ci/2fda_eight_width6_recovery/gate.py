#!/usr/bin/env python3
"""Exact-source recovery after host loss. The 116 committed imports are never rebuilt."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, re, shutil, stat, subprocess, sys, tempfile, time, traceback, zipfile
REPO=Path.cwd().resolve()
ROOT=REPO/"research/ci/2fda_eight_width6_recovery"
PLAN=ROOT/"source_pins.json"
BRANCH="research/2fda-eight-width6-recovery"
CS="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
KC="e11f65c651edd58d68ba260015d2bfde5102cd7f"
BP="71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BZ="50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
def sha(p):
    h=hashlib.sha256()
    with Path(p).open("rb") as source:
        for chunk in iter(lambda:source.read(1048576),b""): h.update(chunk)
    return h.hexdigest()
def cache_identity(name,b,plan):
    return {"schema":2,"module":name,"source":b["source"],"object":b["object"],
      "imports":b["imports"],"source_sha256":b["source_sha256"],"endpoints":b["endpoints"],
      "base_pins_sha256":BP,"base_zip_sha256":BZ,"utility_sha256":plan["utility_sha256"]}
def atomic(p,v):
    p=Path(p); p.parent.mkdir(parents=True,exist_ok=True)
    t=p.with_name(p.name+".tmp"); t.write_text(json.dumps(v,indent=2)+"\n"); t.replace(p)
def query(args,cwd=REPO): return subprocess.check_output(args,cwd=cwd,text=True).strip()
def imports(p): return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",Path(p).read_text(),re.M)

def verified_cached_receipt(directory,name,b,plan,previous_objects,util):
    manifest=directory/"files.json"
    assert manifest.is_file() and not manifest.is_symlink()
    files=json.loads(manifest.read_text())
    assert set(files)=={"source.lean","object.olean","receipt.json","build.log","replay.log","audit.log"}
    for filename,h in files.items():
        p=directory/filename
        assert p.is_file() and not p.is_symlink() and sha(p)==h
    r=json.loads((directory/"receipt.json").read_text())
    assert r["module"]==name and r["status"]=="passed" and r["stage"]=="complete"
    assert r["source_sha256"]==b["source_sha256"] and r["endpoints"]==b["endpoints"]
    assert r["source_unchanged"] and r["object_unchanged"] and r["object_unchanged_after_replay"]
    assert r["strict_object_and_replayed_object_identical"]
    assert r["recovery_compiler_sha256"]==CS and r["recovery_checker_sha256"]==KS
    assert r["recovery_previous_objects"]==previous_objects
    assert r["recovery_cache_identity"]==cache_identity(name,b,plan)
    assert sha(directory/"source.lean")==b["source_sha256"]
    assert sha(directory/"object.olean")==r["object_sha256"]
    for key,log in (("build","build.log"),("replay","replay.log"),("endpoint_audit","audit.log")):
        assert r[key]["status"]=="passed" and r[key]["exit_code"]==0 and not r[key]["wall_timeout"]
        assert sha(directory/log)==r[key]["log_sha256"]
    assert util.audit_axioms((directory/"build.log").read_text(),b["endpoints"])==r["build_axioms"]
    assert util.audit_axioms((directory/"audit.log").read_text(),b["endpoints"])==r["axioms"]
    return r

def require_verified_prefix(plan,cache,util):
    required=plan["required_verified_prefix"]
    assert required and len(required)<=len(plan["order"])
    assert [b["module"] for b in required]==plan["order"][:len(required)]
    previous={}
    for bound in required:
        name=bound["module"]; b=plan["modules"][name]
        assert b["source_sha256"]==bound["source_sha256"]
        directory=cache/name.replace(".","_")/b["source_sha256"]
        r=verified_cached_receipt(directory,name,b,plan,previous,util)
        assert r["object_sha256"]==bound["object_sha256"]
        previous[name]=r["object_sha256"]
    return previous

def main():
    out=Path(sys.argv[1]).resolve(); assert not out.exists(); out.mkdir(parents=True)
    record={"status":"running","source_commit":os.environ["GITHUB_SHA"],"actions":[],
      "targets":{},"completed_targets":[],"p196_status":"UNDECIDED","base_imports_rebuilt":False,
      "native_arithmetic_gate2315":"UNOBSERVED_NOT_RESTARTED",
      "restoration_scope":"Preserve exact verified prefix; append reviewed finite and symbolic proof targets without external census or solver"}
    receipt=out/"strict-object-verification.json"
    atomic(receipt,record)
    c=None; payload=None; generated={}; previous_objects={}
    cache=REPO/"lean/.lake/2fda-eight-width6-recovery-cache"
    try:
        assert os.environ["GITHUB_REF_NAME"]==BRANCH
        assert sha(PLAN)==os.environ["PINS_SHA256"]
        plan=json.loads(PLAN.read_text())
        assert plan["branch"]==BRANCH and sha(__file__)==plan["controller_sha256"]
        util_path=REPO/plan["utility_path"]; assert sha(util_path)==plan["utility_sha256"]
        spec=importlib.util.spec_from_file_location("old_gate_util",util_path)
        util=importlib.util.module_from_spec(spec); spec.loader.exec_module(util)
        # Abort before any compiler or checker build if a previously accepted object is missing.
        mandatory_objects=require_verified_prefix(plan,cache,util)
        record["required_verified_prefix_preflight"]={"status":"passed","objects":mandatory_objects}
        atomic(receipt,record)
        assert query(["git","rev-parse","HEAD"])==os.environ["GITHUB_SHA"]
        subprocess.run(["git","merge-base","--is-ancestor",plan["base_commit"],os.environ["GITHUB_SHA"]],check=True)
        pins=REPO/plan["base_pins_path"]; assert sha(pins)==BP
        base=json.loads(pins.read_text()); assert len(base["modules"])==116 and base["payload_sha256"]==BZ
        zip_path=out.parent/(out.name+"-base.zip")
        with zip_path.open("wb") as dest:
            for part in base["payload_parts"]:
                p=REPO/part["path"]
                assert dest.tell()==part["offset"] and p.stat().st_size==part["bytes"] and sha(p)==part["sha256"]
                with p.open("rb") as src: shutil.copyfileobj(src,dest)
        assert zip_path.stat().st_size==base["payload_bytes"] and sha(zip_path)==BZ
        payload=out/"payload"; payload.mkdir()
        with zipfile.ZipFile(zip_path) as archive:
            info=archive.infolist()
            assert len(info)==len({i.filename for i in info}) and {i.filename for i in info}==set(base["files"])
            for item in info:
                rel=PurePosixPath(item.filename)
                assert not rel.is_absolute() and ".." not in rel.parts and stat.S_ISREG(item.external_attr>>16)
                data=archive.read(item); b=base["files"][item.filename]
                assert len(data)==b["bytes"] and hashlib.sha256(data).hexdigest()==b["sha256"]
                p=payload.joinpath(*rel.parts); p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data); p.chmod(0o444)
        for name,b in base["modules"].items():
            assert imports(payload/b["source"])==b["imports"]
            assert all(d in base["modules"] for d in b["imports"] if d.startswith("P196."))
        ready=set(base["modules"])
        assert len(plan["order"])==len(set(plan["order"])) and set(plan["order"])==set(plan["modules"])
        for name in plan["order"]:
            b=plan["modules"][name]; src=REPO/b["public_source_path"]
            assert name not in ready and all(d in ready for d in b["imports"] if d.startswith("P196."))
            assert sha(src)==b["source_sha256"] and imports(src)==b["imports"]
            rel=Path(*name.split("."))
            assert b["source"]=="sources/"+rel.with_suffix(".lean").as_posix()
            assert b["object"]=="lib/"+rel.with_suffix(".olean").as_posix()
            target=payload/b["source"]; assert not target.exists()
            target.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,target); target.chmod(0o444); ready.add(name)
        shutil.copyfile(PLAN,out/"source_pins.json"); shutil.copyfile(pins,out/"base-pins.json")
        env=dict(os.environ,LEAN_NUM_THREADS="1")
        compiler=Path(query(["elan","which","lean"],REPO/"lean")); assert sha(compiler)==CS
        checker_root=REPO/"lean/.lake/lean4checker"
        if not (checker_root/".git").exists():
            assert not checker_root.exists(); checker_root.parent.mkdir(parents=True,exist_ok=True)
            a=util.run("fetch-checker",["git","clone","--depth","1","--branch","v4.19.0",
              "https://github.com/leanprover/lean4checker",str(checker_root)],out,env,REPO)
            record["actions"].append(a); assert a["status"]=="passed"
        assert query(["git","rev-parse","HEAD"],checker_root)==KC
        assert query(["git","remote","get-url","origin"],checker_root).removesuffix(".git")=="https://github.com/leanprover/lean4checker"
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,check=True)
        checker=checker_root/".lake/build/bin/lean4checker"
        if not checker.exists():
            a=util.run("build-checker",["lake","build","lean4checker"],out,env,checker_root)
            record["actions"].append(a); assert a["status"]=="passed"
        assert sha(checker)==KS
        env.update(LEAN_PATH=str(payload/"lib"),LEAN_SYSROOT=str(compiler.parent.parent))
        c={"modules":dict(base["modules"]),"targets":dict(plan["modules"]),"target_order":list(plan["order"])}
        cached={}
        for name in plan["order"]:
            b=plan["modules"][name]; directory=cache/name.replace(".","_")/b["source_sha256"]
            manifest=directory/"files.json"
            if not manifest.exists(): break
            try:
                r=verified_cached_receipt(directory,name,b,plan,previous_objects,util)
            except (AssertionError,KeyError,ValueError,OSError): break
            obj=payload/b["object"]; obj.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(directory/"object.olean",obj); obj.chmod(0o444)
            previous_objects[name]=r["object_sha256"]; cached[name]=r
            c["modules"][name]=dict(b,object_sha256=r["object_sha256"])
            del c["targets"][name]; c["target_order"].remove(name)
            dest=out/"reused"/name.replace(".","_"); shutil.copytree(directory,dest)
        assert all(n in cached and cached[n]["object_sha256"]==h for n,h in mandatory_objects.items())
        record.update(cached_verified_modules=cached,roles={n:b["role"] for n,b in plan["modules"].items()},
          new_target_names=plan["new_targets"],source_plan_sha256=sha(PLAN),
          compiler_sha256=CS,checker_sha256=KS,checker_commit=KC,base_pins_sha256=BP,base_zip_sha256=BZ)
        def check_inputs():
            assert sha(PLAN)==os.environ["PINS_SHA256"] and sha(__file__)==plan["controller_sha256"]
            assert sha(util_path)==plan["utility_sha256"]
            for member,b in base["files"].items():
                p=payload/member; assert p.is_file() and not p.is_symlink()
                assert p.stat().st_size==b["bytes"] and sha(p)==b["sha256"]
            for name,b in plan["modules"].items():
                assert sha(payload/b["source"])==b["source_sha256"] and sha(REPO/b["public_source_path"])==b["source_sha256"]
                obj=payload/b["object"]
                if name in cached: assert sha(obj)==cached[name]["object_sha256"]
                elif name in generated: assert sha(obj)==generated[name]
                else: assert not obj.exists()
            expected={b["object"] for b in c["modules"].values()}
            expected.update(c["targets"][n]["object"] for n in generated)
            actual={p.relative_to(payload).as_posix() for p in (payload/"lib").rglob("*.olean")}
            assert actual==expected
        check_inputs(); atomic(receipt,record)
        util.run_targets(c,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)
        # This established file has no embedded print commands; audit its foundation explicitly.
        nw="P196.MovingWall.NineWireCore"
        extra=["MovingWall.NineWire.WireWalk.lower_bound","MovingWall.NineWire.no_sustained_wire_of_strict",
          "MovingWall.NineWire.wire_half_gap_bounded_of_eq"]
        audit=out/"AuditNineWire.lean"; audit.write_text("import "+nw+"\n"+"".join("#print axioms "+n+"\n" for n in extra))
        a=util.run("audit-nine-wire-foundation",[str(compiler),"-j1","-DwarningAsError=true",str(audit)],out,env,payload/"sources")
        record["actions"].append(a); assert a["status"]=="passed"
        record["nine_wire_axioms"]=util.audit_axioms(Path(a["log"]).read_text(),extra)
        transport_extra=["N76LiteralBridge.AlternatingCharge.normalize_eq",
          "N76LiteralBridge.AlternatingCharge.normalization_charge",
          "N76LiteralBridge.AlternatingCharge.frame_charge"]
        ta=out/"AuditAlternatingTransport.lean"
        ta.write_text("import P196.N76LiteralBridge.AlternatingTransport\n"+"".join("#print axioms "+n+"\n" for n in transport_extra))
        tr=util.run("audit-alternating-transport-foundation",[str(compiler),"-j1","-DwarningAsError=true",str(ta)],out,env,payload/"sources")
        record["actions"].append(tr); assert tr["status"]=="passed"
        record["alternating_transport_axioms"]=util.audit_axioms(Path(tr["log"]).read_text(),transport_extra)
        assert sha(compiler)==CS and sha(checker)==KS
        check_inputs()
        assert all(n in cached or record["targets"].get(n,{}).get("status")=="passed" for n in plan["new_targets"])
        record.update(status="passed",all_input_bytes_unchanged=True,strict_objects_and_replayed_objects_identical=True)
    except BaseException as error:
        record.update(status="failed",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        # Preserve the actual terminal outcome before optional cache work.
        atomic(receipt,record)
        if c is not None and payload is not None:
            prior=dict(previous_objects)
            for name in record["completed_targets"]:
                b=plan["modules"][name]
                r=dict(record["targets"][name],recovery_compiler_sha256=CS,recovery_checker_sha256=KS,
                  recovery_previous_objects=dict(prior),recovery_source_commit=os.environ["GITHUB_SHA"],
                  recovery_cache_identity=cache_identity(name,b,plan))
                prior[name]=r["object_sha256"]
                directory=cache/name.replace(".","_")/b["source_sha256"]
                temporary=None
                try:
                    directory.parent.mkdir(parents=True,exist_ok=True)
                    temporary=Path(tempfile.mkdtemp(prefix=directory.name+".partial-",dir=directory.parent))
                    shutil.copyfile(payload/b["source"],temporary/"source.lean")
                    shutil.copyfile(payload/b["object"],temporary/"object.olean")
                    for key,log in (("build","build.log"),("replay","replay.log"),("endpoint_audit","audit.log")):
                        shutil.copyfile(r[key]["log"],temporary/log)
                    atomic(temporary/"receipt.json",r)
                    files={p.name:sha(p) for p in temporary.iterdir() if p.is_file()}
                    assert set(files)=={"source.lean","object.olean","receipt.json","build.log","replay.log","audit.log"}
                    atomic(temporary/"files.json",files)
                    for filename,h in files.items(): assert sha(temporary/filename)==h
                    if directory.exists():
                        preserved=directory.with_name(directory.name+".superseded-"+str(time.time_ns()))
                        assert not preserved.exists()
                        directory.rename(preserved)
                        record.setdefault("preserved_previous_cache",[]).append(str(preserved))
                    temporary.rename(directory)
                    record.setdefault("cache_completed_modules",[]).append(name)
                except BaseException as cache_error:
                    record.setdefault("cache_persistence_errors",[]).append(
                      {"module":name,"error":repr(cache_error),"partial_directory":str(temporary)})
                atomic(receipt,record)
        try:
            atomic(out/"artifact_files.json",{p.relative_to(out).as_posix():sha(p) for p in out.rglob("*") if p.is_file()})
        except BaseException as artifact_error:
            record["artifact_manifest_error"]=repr(artifact_error)
            atomic(receipt,record)
    print(json.dumps({"status":record["status"],"receipt_sha256":sha(receipt)}),flush=True)
if __name__=="__main__": main()
