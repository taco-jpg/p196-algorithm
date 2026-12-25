#!/usr/bin/env python3
"""Bounded read-only hosted resource/progress observer. No native process or signal."""
import argparse,hashlib,json,os,re,signal,stat,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
MAX_SECONDS=3100
INTERVAL=2.0
MAX_SAMPLES=1600
MAX_PROCESSES=16
MAX_CGROUPS=4
MAX_RECORD=131072
MAX_JOURNAL=32*1024*1024
PROGRESS_NAME="p196-prefix83-declaration-progress.jsonl"
MODULES=("P196Research82.BWideCThreeNewTerminalAncestry",
         "P196Research82.BWideCThreeTenEightTerminalExclusion")
STATUS_KEYS={"Name","State","Pid","PPid","Uid","Gid","Threads","VmPeak","VmSize",
             "VmHWM","VmRSS","VmData","VmStk","VmExe","VmLib","VmPTE","VmSwap",
             "Cpus_allowed_list","Mems_allowed_list"}
CGROUP_FILES=("memory.current","memory.peak","memory.max","memory.high","memory.events",
 "memory.events.local","memory.swap.current","memory.swap.max","cpu.max","cpu.stat",
 "pids.current","pids.max","pids.events","cgroup.events")
STOP=False
def need(ok,message):
    if not ok:raise ValueError(message)
def encoded(value):
    return (json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(",",":"))+"\n").encode()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,cap,proc=False):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK|os.O_CLOEXEC)
    with os.fdopen(fd,"rb",buffering=0) as f:
        info=os.fstat(f.fileno())
        need(stat.S_ISREG(info.st_mode) and (proc or info.st_size<=cap),"Input type/size")
        raw=f.read(cap+1)
        need(len(raw)<=cap and (proc or len(raw)==info.st_size),"Incomplete/over-limit input")
        return raw
def original(path,cap=1048576):
    raw=read(path,cap)
    return json.loads(raw),{"path":str(path),"bytes":len(raw),"sha256":sha(raw)}
def write_new(path,raw):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)
    with os.fdopen(fd,"wb",buffering=0) as f:
        view=memoryview(raw)
        while view:
            n=f.write(view[:1048576]);need(n and n>0,"Short evidence write");view=view[n:]
        os.fsync(f.fileno())
def optional(path,cap=8192):
    try:return {"status":"READ","text":read(path,cap,True).decode("ascii")}
    except (FileNotFoundError,ProcessLookupError):return {"status":"ABSENT"}
    except Exception as e:return {"status":"UNAVAILABLE","error_type":type(e).__name__}
def metadata(path):
    try:
        x=path.lstat();need(stat.S_ISREG(x.st_mode),"Progress member is not regular")
        return {"present":True,"bytes":x.st_size,"mtime_ns":x.st_mtime_ns,
                "device":x.st_dev,"inode":x.st_ino}
    except FileNotFoundError:return {"present":False}
def process(pid,start=None):
    base=Path("/proc")/str(pid)
    text=read(base/"stat",8192,True).decode("ascii")
    end=text.rfind(")");need(end>0,"Malformed proc stat")
    fields=text[end+2:].split();need(len(fields)>=22,"Incomplete proc stat")
    ticks=int(fields[19]);need(start is None or start==ticks,"PID reused")
    values={}
    for line in read(base/"status",32768,True).decode("ascii").splitlines():
        key,sep,value=line.partition(":")
        if sep and key in STATUS_KEYS:values[key]=value.strip()
    children=read(base/"task"/str(pid)/"children",8192,True).decode("ascii").split()
    need(len(children)<=MAX_PROCESSES and all(x.isdecimal() for x in children),"Descendant cap")
    return {"pid":pid,"start_ticks":ticks,"ppid":int(fields[1]),"process_group":int(fields[2]),
      "session":int(fields[3]),"state":fields[0],"user_ticks":int(fields[11]),
      "system_ticks":int(fields[12]),"virtual_bytes":int(fields[20]),
      "resident_pages":int(fields[21]),"status_fields":values,
      "limits":optional(base/"limits",16384),"cgroup":optional(base/"cgroup",16384),
      "oom_score":optional(base/"oom_score",64),"oom_score_adj":optional(base/"oom_score_adj",64),
      "children":[int(x) for x in children]}
def unescape(s):return re.sub(r"\\([0-7]{3})",lambda m:chr(int(m.group(1),8)),s)
def mount():
    raw=read(Path("/proc/self/mountinfo"),524288,True);found=[]
    for line in raw.decode("utf-8").splitlines():
        if " - " not in line:continue
        left,right=line.split(" - ",1);a,b=left.split(),right.split()
        if len(a)>=5 and b and b[0]=="cgroup2":found.append((unescape(a[3]),Path(unescape(a[4]))))
    if len(found)!=1:return None,{"status":"UNAVAILABLE","actual_cgroup2_mount_count":len(found)}
    root,point=found[0]
    need(point.is_absolute() and point.resolve()==point,"Actual mount changed")
    return (root,point),{"status":"READ","mount_root":root,"mount_point":str(point),
                         "mountinfo_bytes":len(raw),"mountinfo_sha256":sha(raw)}
def group_path(mount_record,cgroup):
    if mount_record is None or cgroup.get("status")!="READ":return None
    rows=[x[3:] for x in cgroup["text"].splitlines() if x.startswith("0::")]
    if len(rows)!=1:return None
    value=rows[0];root,point=mount_record
    need(value.startswith("/") and ".." not in value.split("/"),"Unsafe cgroup path")
    if root=="/":relative=value.lstrip("/")
    elif value==root:relative=""
    elif value.startswith(root.rstrip("/")+"/"):relative=value[len(root):].lstrip("/")
    else:return None
    path=point/relative
    need(path.resolve()==path and (path==point or point in path.parents),"Cgroup mount escape")
    return path
def stage_progress(attempt):
    paths=[("aggregate",attempt/"evidence"/"receipt.json")]
    for name in MODULES:
        for leaf in ("compile.json","compile.log","official-replay.json","official-replay.log",
                     "imported-audit.json","imported-audit.log","receipt.json"):
            paths.append((name+"/"+leaf,attempt/"evidence"/name/leaf))
    result=[]
    for label,path in paths:
        row={"role":label,**metadata(path)}
        if row.get("present") and path.suffix==".json":
            try:
                value,pin=original(path)
                row["original_record"]=pin
                row["fields"]={k:value[k] for k in ("status","returncode","name","elapsed_seconds",
                    "wall_limit_seconds","process_group_cleanup","accepted_new_module_count",
                    "audited_endpoint_count") if k in value}
            except Exception as e:
                row["read_status"]="LIVE_RECORD_UNAVAILABLE_OR_CHANGING"
                row["error_type"]=type(e).__name__
        result.append(row)
    return result
def declaration_progress(attempt):
    path=attempt/"inputs"/"lean"/PROGRESS_NAME
    row={"path":str(path),**metadata(path)}
    if row.get("present"):
        try:
            raw=read(path,262144);lines=raw.decode("utf-8").splitlines()
            row.update(bytes=len(raw),sha256=sha(raw),newline_terminated=raw.endswith(b"\n"),
                       line_count=len(lines),last_lines=lines[-2:],
                       semantics="LIVE_SNAPSHOT_METADATA_NOT_COMPLETE_FINAL_FILE_OR_ACCEPTANCE")
        except Exception as e:
            row.update(read_status="LIVE_MARKER_UNAVAILABLE_OR_CHANGING",error_type=type(e).__name__)
    return row
def stopped(number,frame):
    global STOP
    STOP=True
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,required=True)
    p.add_argument("--expected-self",required=True)
    p.add_argument("--expected-outer",required=True)
    a=p.parse_args()
    need(re.fullmatch("[0-9a-f]{64}",a.expected_self)
         and re.fullmatch("[0-9a-f]{64}",a.expected_outer),"Exact source SHA required")
    own=read(Path(__file__).resolve(),131072)
    need(sha(own)==a.expected_self,"Observer source changed")
    root=a.root
    need(root.is_absolute() and root.resolve()==root and root.is_dir(),"Owned absolute root")
    need(root.stat().st_uid==os.getuid(),"Different root owner")
    rid=os.environ["GITHUB_RUN_ID"];number=os.environ["GITHUB_RUN_ATTEMPT"]
    need(re.fullmatch("[1-9][0-9]*",rid) and re.fullmatch("[1-9][0-9]*",number),"Actual run identity")
    need(root.name=="manager181-hosted-prefix83-"+rid+"-"+number,"Wrong actual root")
    need(not any(os.environ.get(x) for x in
      ("GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN","ACTIONS_ID_TOKEN_REQUEST_TOKEN")),
      "Credentials present in observation step")
    need(sha(read(root/"prefix83_native_outer.py",131072))==a.expected_outer,"Outer source differs")
    grant,grant_pin=original(root/"state"/"grant-bridge-result.json")
    need(grant["schema"]=="manager181-hosted-prefix83-grant-bridge-result-v1"
         and grant["status"]=="EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED"
         and grant["native_calls"]==0,"Original grant bridge not ready")
    need(grant["actual_hosted_run"]["GITHUB_RUN_ID"]==rid
         and grant["actual_hosted_run"]["GITHUB_RUN_ATTEMPT"]==number
         and grant["actual_hosted_run"]["GITHUB_SHA"]==os.environ["GITHUB_SHA"],
         "Observation belongs to another actual run")
    label=grant["attempt_id"]
    need(isinstance(label,str) and re.fullmatch("[A-Za-z0-9_-]{1,160}",label),"Bad actual attempt")
    attempt=root/"execution"/"attempts"/label
    destination=root/"resource_observation";destination.mkdir(mode=0o700)
    summary={"schema":"manager181-prefix83-hosted-resource-observation-v1",
      "status":"STARTED_OBSERVATION_ONLY","native_invocations":0,"processes_signalled":0,
      "resource_limits_changed":False,"proof_acceptance":None,"kill_cause":None,
      "causal_attribution_performed":False,"actual_hosted_run":grant["actual_hosted_run"],
      "attempt_id":label,"observer_source_sha256":a.expected_self,
      "outer_source_sha256":a.expected_outer,"grant_bridge_result":grant_pin,
      "bounds":{"seconds":MAX_SECONDS,"interval_seconds":INTERVAL,"samples":MAX_SAMPLES,
       "processes":MAX_PROCESSES,"cgroups":MAX_CGROUPS,"record_bytes":MAX_RECORD,
       "journal_bytes":MAX_JOURNAL,"declaration_progress_bytes":262144},
      "pid":os.getpid(),"uid":os.getuid(),"gid":os.getgid(),
      "pid_namespace":os.readlink("/proc/self/ns/pid"),
      "mount_namespace":os.readlink("/proc/self/ns/mnt"),
      "boot_id":read(Path("/proc/sys/kernel/random/boot_id"),80,True).decode().strip(),
      "started_unix_seconds":time.time()}
    cg_mount,mount_record=mount();summary["cgroup_mount"]=mount_record
    self_row=process(os.getpid());self_group=group_path(cg_mount,self_row["cgroup"])
    group_paths={self_group} if self_group else set()
    summary["observer_process_initial"]=self_row
    known={};controller_seen=False;total=0;samples=0;digest=hashlib.sha256();record_boundary=True
    signal.signal(signal.SIGINT,stopped);signal.signal(signal.SIGTERM,stopped)
    write_new(destination/"ready.json",encoded(summary))
    stream=open(destination/"samples.jsonl","xb",buffering=0);begin=time.monotonic()
    terminal_pin=None
    try:
        while samples<MAX_SAMPLES and time.monotonic()-begin<=MAX_SECONDS:
            if not controller_seen:
                try:
                    value,pin=original(root/"workflow"/"native_outer_started.json")
                    need(value["schema"]=="manager181-hosted-prefix83-original-outer-v1"
                         and value["status"]=="ORIGINAL_CONTROLLER_RUNNING"
                         and value["controller_invocations"]==1 and type(value["pid"]) is int
                         and value["pid"]>1 and value["attempt_id"]==label
                         and value["attempt_directory"]==str(attempt)
                         and value["controller_argv"]==grant["controller_argv"],
                         "Actual controller record differs")
                    row=process(value["pid"]);known[row["pid"]]=row["start_ticks"]
                    summary["controller_started_record"]=pin;controller_seen=True
                except (FileNotFoundError,ProcessLookupError,json.JSONDecodeError):
                    pass
            processes=[];queue=list(known);seen=set()
            while queue:
                pid=queue.pop(0)
                if pid in seen:continue
                seen.add(pid);need(len(seen)<=MAX_PROCESSES,"Descendant observation bound")
                try:
                    row=process(pid,known.get(pid));known[pid]=row["start_ticks"];processes.append(row)
                    cg=group_path(cg_mount,row["cgroup"])
                    if cg is not None:group_paths.add(cg)
                    queue.extend(child for child in row["children"] if child not in seen)
                except (FileNotFoundError,ProcessLookupError):
                    processes.append({"pid":pid,"expected_start_ticks":known.get(pid),
                                      "status":"ABSENT_AT_SAMPLE_NOT_A_REAP_CLAIM"})
                except Exception as e:
                    processes.append({"pid":pid,"expected_start_ticks":known.get(pid),
                                      "status":"UNAVAILABLE","error_type":type(e).__name__})
            need(len(group_paths)<=MAX_CGROUPS,"Cgroup observation bound")
            terminal=False
            try:
                value,terminal_pin=original(root/"workflow"/"native_outer_terminal.json")
                need(value["schema"]=="manager181-hosted-prefix83-original-outer-v1"
                     and value.get("attempt_id")==label,"Different original terminal")
                terminal=True
            except (FileNotFoundError,json.JSONDecodeError):
                terminal_pin=None
            stop=STOP or (destination/"stop.request").exists()
            row={"sample":samples,"elapsed_monotonic_seconds":time.monotonic()-begin,
              "observed_unix_seconds":time.time(),"processes":processes,
              "cgroups":[{"path":str(path),"scope":"OBSERVED_PROCESS_CGROUP_MAY_BE_SHARED",
                         "files":{name:optional(path/name) for name in CGROUP_FILES}}
                        for path in sorted(group_paths,key=str)],
              "progress":stage_progress(attempt),"declaration_progress":declaration_progress(attempt),
              "outer_terminal_present":terminal,"stop_requested":stop}
            raw=encoded(row);need(len(raw)<=MAX_RECORD,"Complete observation record exceeds bound")
            if total+len(raw)>MAX_JOURNAL:
                summary["status"]="COMPLETE_PREFIX_ONLY_JOURNAL_BOUND_REACHED";break
            record_boundary=False
            view=memoryview(raw)
            while view:
                written=stream.write(view[:1048576])
                need(type(written) is int and 0<written<=len(view),"Short/failed journal write")
                digest.update(view[:written]);total+=written;view=view[written:]
            record_boundary=True;samples+=1
            if terminal:
                summary.update(status="OBSERVATION_CLOSED_AFTER_ORIGINAL_OUTER_TERMINAL",
                               original_outer_terminal=terminal_pin)
                marker=attempt/"inputs"/"lean"/PROGRESS_NAME
                if marker.exists():
                    marker_raw=read(marker,262144);marker_raw.decode("utf-8")
                    write_new(destination/"declaration-progress.original.jsonl",marker_raw)
                    summary["complete_original_declaration_progress"]={
                      "original_path":str(marker),"retained_path":str(destination/"declaration-progress.original.jsonl"),
                      "bytes":len(marker_raw),"sha256":sha(marker_raw),"native_acceptance":False}
                else:
                    summary["complete_original_declaration_progress"]={"original_path":str(marker),"present":False}
                break
            if stop:
                summary["status"]="OBSERVATION_CLOSED_BY_WORKFLOW_STOP";break
            time.sleep(INTERVAL)
        else:summary["status"]="COMPLETE_PREFIX_ONLY_TIME_OR_SAMPLE_BOUND_REACHED"
    except BaseException as e:
        summary.update(status="OBSERVATION_FAILED_PARTIAL_RECORDS_RETAINED",
                       error_type=type(e).__name__,error=str(e)[:1024])
    finally:
        stream.flush();os.fsync(stream.fileno());stream.close()
        summary.update(finished_unix_seconds=time.time(),sample_count=samples,
          elapsed_monotonic_seconds=time.monotonic()-begin,
          journal={"path":str(destination/"samples.jsonl"),"bytes":total,"sha256":digest.hexdigest()},
          recorded_controller_process_count=len(known),journal_ends_at_record_boundary=record_boundary,
          cgroup_events_are_shared_scope_observations=True,
          absence_is_not_cleanup_or_acceptance=True)
        write_new(destination/"summary.json",encoded(summary))
    print(json.dumps(summary,sort_keys=True))
    return 0 if summary["status"]!="OBSERVATION_FAILED_PARTIAL_RECORDS_RETAINED" else 2
if __name__=="__main__":raise SystemExit(main())
