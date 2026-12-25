#!/usr/bin/env python3
"""Actual process receipts and per-Lean-process contribution limits.
No command is retried. Official verifier stdout is retained exactly; this
wrapper cannot reconstruct the internal Lake output omitted by verify.py.
"""
import hashlib,json,os,signal,subprocess,time,traceback
from pathlib import Path
from cache_import import need,write_json,file_sha

def proc_rows(group):
    rows=[]
    page=os.sysconf("SC_PAGE_SIZE")
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit(): continue
        try:
            text=(entry/"stat").read_text()
            parts=text[text.rfind(")")+2:].split()
            if int(parts[2])!=group: continue
            args=(entry/"cmdline").read_bytes().split(b"\0")
            command=[a.decode(errors="replace") for a in args if a]
            rows.append({"pid":int(entry.name),"start_ticks":int(parts[19]),
                         "rss_bytes":int(parts[21])*page,"command":command})
        except (FileNotFoundError,ProcessLookupError,PermissionError,ValueError,IndexError):
            continue
    return rows

def kill_group(group,sig):
    try: os.killpg(group,sig)
    except ProcessLookupError: pass

def run_once(command,cwd,out,operation,source_commit,timeout_seconds,env=None,
             lean_limits=False,forbidden_old_modules=()):
    out.mkdir(parents=True,exist_ok=False)
    need(timeout_seconds>0,"Invalid process timeout.")
    intent={"status":"PROCESS_INTENT_NO_OUTCOME","operation":operation,"command":command,
            "cwd":str(cwd),"source_commit":source_commit,"timeout_seconds":timeout_seconds,
            "lean_limits":{"rss_bytes":8<<30,"wall_seconds":1200} if lean_limits else None,
            "retry_permitted":False,"full_internal_Lake_output_available":False}
    write_json(out/"intent.json",intent)
    started=time.monotonic();process=None;usage=None;code=None;reason=None
    seen={};lean_max={};group_peak=0;term_at=None;error=None
    old_paths={module.replace(".","/")+".lean" for module in forbidden_old_modules}
    try:
        with (out/"output.log").open("xb") as log:
            process=subprocess.Popen(command,cwd=str(cwd),stdout=log,stderr=subprocess.STDOUT,
                                     env=env,start_new_session=True)
            while True:
                got,status,ru=os.wait4(process.pid,os.WNOHANG)
                if got:
                    code=os.waitstatus_to_exitcode(status);usage=ru;process.returncode=code
                    break
                now=time.monotonic()
                rows=proc_rows(process.pid)
                group_peak=max(group_peak,sum(row["rss_bytes"] for row in rows))
                for row in rows:
                    args=row["command"]
                    if not args or Path(args[0]).name not in {"lean","lean4checker"}: continue
                    key=(row["pid"],row["start_ticks"])
                    seen.setdefault(key,now)
                    entry=lean_max.setdefault(key,dict(row,first_seen_elapsed=now-started,
                                                       peak_rss_bytes=0,observed_wall_seconds=0))
                    entry["peak_rss_bytes"]=max(entry["peak_rss_bytes"],row["rss_bytes"])
                    entry["observed_wall_seconds"]=now-seen[key]
                    if lean_limits and reason is None:
                        if row["rss_bytes"]>(8<<30): reason="LEAN_PROCESS_RSS_EXCEEDED_8_GIB"
                        elif now-seen[key]>1200: reason="LEAN_PROCESS_WALL_EXCEEDED_1200_SECONDS"
                        for arg in args[1:]:
                            normalized=arg.replace("\\","/")
                            if any(normalized==p or normalized.endswith("/"+p) for p in old_paths):
                                reason="UNEXPECTED_OLD_PROJECT_COMPILER_PROCESS"
                if reason is None and now-started>timeout_seconds: reason="OUTER_PROCESS_TIMEOUT"
                if reason is not None and term_at is None:
                    kill_group(process.pid,signal.SIGTERM);term_at=now
                elif term_at is not None and now-term_at>5:
                    kill_group(process.pid,signal.SIGKILL)
                time.sleep(0.25)
            log.flush();os.fsync(log.fileno())
    except BaseException as exc:
        error={"type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc()}
        if process is not None and code is None:
            kill_group(process.pid,signal.SIGKILL)
            try:
                _,status,usage=os.wait4(process.pid,0)
                code=os.waitstatus_to_exitcode(status);process.returncode=code
            except ChildProcessError:
                pass
    finally:
        if process is not None: kill_group(process.pid,signal.SIGKILL)
        record=dict(intent,status="ACTUAL_PROCESS_EXIT" if error is None else "ACTUAL_PROCESS_WRAPPER_FAILURE",
                    exit_code=code,elapsed_seconds=time.monotonic()-started,
                    timed_out=reason=="OUTER_PROCESS_TIMEOUT",termination_reason=reason,
                    observed_group_peak_rss_bytes=group_peak,lean_processes=list(lean_max.values()),
                    log_path="output.log",error=error,source_commit=source_commit)
        if (out/"output.log").exists():
            record.update(log_bytes=(out/"output.log").stat().st_size,
                          log_sha256=file_sha(out/"output.log"))
        if usage is not None:
            record["wait4_rusage"]={"user_seconds":usage.ru_utime,"system_seconds":usage.ru_stime,
                                   "maxrss_kib":usage.ru_maxrss,"minor_faults":usage.ru_minflt,
                                   "major_faults":usage.ru_majflt}
        write_json(out/"exit_receipt.json",record)
    need(error is None and code==0 and reason is None,
         operation+" failed; actual logs and exit receipt are retained.")
    return record
