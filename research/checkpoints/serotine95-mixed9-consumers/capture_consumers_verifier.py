#!/usr/bin/env python3
"""Run the canonical verifier unchanged and retain its full native outputs."""
import json, locale, os, runpy, subprocess, sys, time
from pathlib import Path

root=Path(__file__).resolve().parents[3]
logs=Path(os.environ["RUNNER_TEMP"])/"r95-consumers-native-logs"
logs.mkdir(exist_ok=True)
guard=runpy.run_path(str(Path(__file__).with_name("prepare_consumers_gate.py")))
guard["require_native_ready"]()
expected_args=["--changed",guard["load_scope"]()["base_commit"],
               "--report-json",str(Path(os.environ["RUNNER_TEMP"])/"r95-consumers-verification.json")]
assert sys.argv[1:]==expected_args, "only the locked changed-module invocation is permitted"
original_run=subprocess.run
counter=0
def recorded_run(*args,**kwargs):
    global counter
    command=args[0] if args else kwargs.get("args")
    selected=isinstance(command,(list,tuple)) and command and Path(str(command[0])).name in {"lake","lean","lean4checker"}
    if not selected:
        return original_run(*args,**kwargs)
    counter+=1
    stem=logs/f"native-{counter:03d}"
    record={"command":[str(x) for x in command],"cwd":str(kwargs.get("cwd",os.getcwd())),"started":time.time()}
    stem.with_suffix(".json").write_text(json.dumps(record,indent=2)+"\n")
    def save_streams(value):
        for stream in ("stdout","stderr"):
            data=getattr(value,stream,None)
            if data is not None:
                if isinstance(data,str): data=data.encode()
                stem.with_suffix("."+stream+".log").write_bytes(data)
    captured=kwargs.get("capture_output",False)
    if captured and (kwargs.get("stdout") is not None or kwargs.get("stderr") is not None):
        return original_run(*args,**kwargs)
    text_mode=bool(kwargs.get("text") or kwargs.get("universal_newlines") or kwargs.get("encoding") or kwargs.get("errors"))
    encoding=kwargs.get("encoding") or locale.getpreferredencoding(False)
    errors=kwargs.get("errors") or "strict"
    def read_stream(stream):
        data=stem.with_suffix("."+stream+".log").read_bytes()
        return data.decode(encoding,errors).replace("\r\n","\n").replace("\r","\n") if text_mode else data
    try:
        if captured:
            forwarded=dict(kwargs)
            forwarded["capture_output"]=False
            with stem.with_suffix(".stdout.log").open("wb") as out, stem.with_suffix(".stderr.log").open("wb") as err:
                forwarded.update(stdout=out,stderr=err)
                try:
                    result=original_run(*args,**forwarded)
                except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as error:
                    out.flush();err.flush()
                    if isinstance(error,subprocess.TimeoutExpired):
                        error.stdout=stem.with_suffix(".stdout.log").read_bytes()
                        error.stderr=stem.with_suffix(".stderr.log").read_bytes()
                    else:
                        error.stdout=read_stream("stdout");error.stderr=read_stream("stderr")
                    raise
            result.stdout=read_stream("stdout");result.stderr=read_stream("stderr")
        else:
            result=original_run(*args,**kwargs)
            save_streams(result)
        record.update(returncode=result.returncode,ended=time.time())
        return result
    except BaseException as error:
        if not captured: save_streams(error)
        record.update(error=repr(error),ended=time.time())
        raise
    finally:
        stem.with_suffix(".json").write_text(json.dumps(record,indent=2)+"\n")
subprocess.run=recorded_run
sys.argv=[str(root/"tools/verify.py"),*sys.argv[1:]]
sys.path.insert(0,str(root/"tools"))
runpy.run_path(str(root/"tools/verify.py"),run_name="__main__")
