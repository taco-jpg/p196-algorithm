#!/usr/bin/env python3
"""Copy six exact previously generated Lean sources; run no archived program."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, resource, signal, stat, time, traceback, zipfile
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(p):
    h=hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()
def safe(s):
    p=PurePosixPath(s)
    assert s and "\\" not in s and "\x00" not in s and not p.is_absolute()
    assert not any(x in ("",".","..") for x in s.split("/"))
    return p
def main():
    ap=argparse.ArgumentParser()
    for k in ("archive","pins","out"):ap.add_argument("--"+k,required=True)
    a=ap.parse_args()
    assert not __import__("sys").flags.optimize
    pins=Path(a.pins);plan=json.loads(pins.read_text())
    assert digest(pins)==os.environ["E8_EXPORT_PINS_SHA256"]
    assert os.environ["GITHUB_REF_NAME"]==plan["branch"] and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
    assert digest(__file__)==plan["controller"]["sha256"]
    archive=Path(a.archive)
    assert archive.stat().st_size==plan["artifact"]["bytes"] and digest(archive)==plan["artifact"]["sha256"]
    out=Path(a.out);assert not os.path.lexists(out);out.mkdir(parents=True)
    record={"schema":1,"status":"STARTED","source_commit":os.environ["GITHUB_SHA"],
      "run":os.environ["GITHUB_RUN_ID"],"artifact":plan["artifact"],"files":{},
      "producer_reexecuted":False,"compiler_or_checker_invoked":False,"graph_query":False,"Lean_status":"NOT_RUN"}
    began=time.monotonic();cpu=sorted(os.sched_getaffinity(0))[0]
    os.sched_setaffinity(0,{cpu});resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(120,125))
    def timeout(*_):raise TimeoutError("Source export wall limit")
    signal.signal(signal.SIGALRM,timeout);signal.alarm(180)
    try:
        with zipfile.ZipFile(archive) as z:
            entries=z.infolist();names=[i.filename for i in entries]
            assert len(names)==len(set(names))<=2000 and sum(i.file_size for i in entries)<=512*1024**2
            for i in entries:
                safe(i.filename)
                assert not i.is_dir() and stat.S_ISREG(i.external_attr>>16) and not i.flag_bits&1
                assert i.file_size<=64*1024**2
            raw=z.read("recovery/files.json");assert sha(raw)==plan["recovery_manifest_sha256"]
            manifest=json.loads(raw)
            assert manifest["status"]=="PASS_EXACT_SAVED_VALUES_AND_PACKING_ONLY" and len(manifest["files"])==74
            (out/"original_recovery_manifest.json").write_bytes(raw)
            raw=z.read("recovery/EXECUTION.json");assert sha(raw)==plan["execution_sha256"]
            actual=json.loads(raw)
            assert actual["status"]=="PASS_EXACT_SAVED_VALUES_AND_PACKING_ONLY"
            assert actual["all_six_levels_recovered"] and actual["original_depth7_decoded_array_anchors_match"]
            assert actual["compiler_or_checker_invoked"] is False
            (out/"original_recovery_execution.json").write_bytes(raw)
            for item in plan["sources"]:
                name=item["archive_path"];safe(name)
                binding={"bytes":item["bytes"],"sha256":item["sha256"]}
                assert manifest["files"][name]==binding
                raw=z.read("recovery/"+name)
                assert len(raw)==item["bytes"] and sha(raw)==item["sha256"]
                target=out.joinpath(*safe(name).parts);target.parent.mkdir(parents=True,exist_ok=True)
                with target.open("xb") as f:f.write(raw)
                assert digest(target)==item["sha256"]
                record["files"][name]=binding
        assert len(record["files"])==6
        assert digest(archive)==plan["artifact"]["sha256"] and digest(__file__)==plan["controller"]["sha256"]
        assert digest(pins)==os.environ["E8_EXPORT_PINS_SHA256"]
        record.update(status="PASS_EXACT_PREVIOUSLY_GENERATED_SOURCES",cpu_affinity=[cpu],all_source_bytes_unchanged=True)
    except BaseException as error:
        record.update(status="FAILED",error=repr(error),traceback=traceback.format_exc());raise
    finally:
        signal.alarm(0);record["elapsed_seconds"]=time.monotonic()-began
        (out/"SOURCE_EXPORT.json").write_text(json.dumps(record,indent=2)+"\n")
        print(json.dumps({"status":record["status"],"sources":len(record["files"])}),flush=True)
if __name__=="__main__":main()
