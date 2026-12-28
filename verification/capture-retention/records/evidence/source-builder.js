return (function(before,H){
 const stages=[]; let s=before;
 function one(oldText,newText,label){
  const at=s.indexOf(oldText);
  if(at<0||s.indexOf(oldText,at+1)!==-1)throw Error("Nonunique edit: "+label);
  const old=s; s=s.slice(0,at)+newText+s.slice(at+oldText.length);
  stages.push({label,offset_utf16:at,offset_utf8:H.utf8(old.slice(0,at)).length,
   before:oldText,after:newText,before_identity:H.pin(old),after_identity:H.pin(s)});
 }
 one('AUTHOR = "/root/prior_migration_review"','AUTHOR = "/root/union_lean_inputs"',"current source author");
 one("MAX_CUSTODY_FILES = 32768\n",String.raw`MAX_CUSTODY_FILES = 32768
# Existing admitted materialization maxima, not a new input or resource allowance.
MAX_MATERIALIZE_COMMANDS = 2 + 6 + 32 + (2 + 512 + 8) + 1 + 2*512 + 2*(127+55) + 1 + 256 + 2
MAX_MATERIALIZE_ENTRIES = 5*MAX_MATERIALIZE_COMMANDS + 11 + 1 + 256
CRITICAL_CAPTURE_LIMIT = 128*1024**2
CRITICAL_MANIFEST_LIMIT = 64*1024
CRITICAL_BODY_LIMIT = CRITICAL_CAPTURE_LIMIT - 4*CRITICAL_MANIFEST_LIMIT
CRITICAL_PATHS = (
    "request.json", "bootstrap-evidence/materialization-complete.json",
    "bootstrap-run/command-000/command.json", "bootstrap-run/command-000/stdout",
    "bootstrap-run/command-000/stderr", "bootstrap-run/command-000/outcome.json",
    "bootstrap-run/run-completion.json", "bootstrap-run/failure.json",
    "bootstrap-run/tooling-row-framing.json", "bootstrap-run/tooling-row-framing-failure.json",
    "outer/command.json", "outer/stdout", "outer/stderr", "outer/outcome.json",
    "output/failure-receipt.json", "output/terminal-receipt.json", "bootstrap-retain/failure.json")
CAPTURE_ROOT = None
EVIDENCE_USED = {"entries":0,"bytes":0}
`,"derived entry and fixed capture declarations");
 one('    clock(timeout+grace+10)\n    folder=fresh_dir(LOG/("command-"+str(len(COMMANDS)).zfill(3)))',
     '    need(MODE!="prepare" or len(COMMANDS)<MAX_MATERIALIZE_COMMANDS,\n         "Derived materialization command bound")\n    clock(timeout+grace+10)\n    folder=fresh_dir(LOG/("command-"+str(len(COMMANDS)).zfill(3)))',"materialization command enforcement");
 one('def run_worker(args):\n    actual,root,raw,request=loaded(args,"run")',
     'def run_worker(args):\n    global CAPTURE_ROOT\n    actual,root,raw,request=loaded(args,"run")\n    CAPTURE_ROOT=root',"authenticated run capture root");
 one('def upload_evidence(roots):\n    rows=[]; count=0; total=0; missing=[]',
     'def upload_evidence(roots):\n    rows=[]; count=EVIDENCE_USED["entries"]; total=EVIDENCE_USED["bytes"]; missing=[]',
     "cumulative existing fallback bounds");
 one('        need(count<=MAX_CUSTODY_FILES and total<=1024**3,"Combined fallback evidence bound")\n        for path,expected in files:',
     '        need(count<=MAX_CUSTODY_FILES and total<=1024**3,"Combined fallback evidence bound")\n        EVIDENCE_USED.update(entries=count,bytes=total)\n        for path,expected in files:',
     "charge capture and bulk against the same custody bounds");
 one("\ndef direct_owners(root):\n",String.raw`
def critical_capture_directory():
    run=os.environ.get("GITHUB_RUN_ID","")
    attempt=os.environ.get("GITHUB_RUN_ATTEMPT","")
    need(re.fullmatch("[1-9][0-9]*",run) is not None and attempt=="1",
         "Exact capture run/attempt required")
    temporary=real(os.environ["RUNNER_TEMP"],True)
    expected=temporary/("p196-accounting-streams-"+run+"-"+attempt)
    selected=Path(os.environ["P196_PHASE_STREAMS"]).absolute()
    need(selected==expected,"Critical capture escaped fixed phase stream root")
    real(selected,True)
    destination=selected/"inner-command-capture"
    if not destination.exists():
        fresh_dir(destination)
    else:
        real(destination,True)
    files=destination/"files"
    if not files.exists():
        fresh_dir(files)
    else:
        real(files,True)
    return destination,files


def critical_source(root,name):
    root=real(root,True); path=root/relative(name); parent=root
    for component in PurePosixPath(name).parts[:-1]:
        parent=parent/component
        try:
            value=parent.lstat()
        except FileNotFoundError:
            return None
        need(stat.S_ISDIR(value.st_mode) and value.st_uid==os.getuid()
             and not stat.S_ISLNK(value.st_mode),"Critical source ancestry differs")
    try:
        before=path.lstat()
    except FileNotFoundError:
        return None
    need(stat.S_ISREG(before.st_mode) and before.st_uid==os.getuid()
         and before.st_nlink==1 and before.st_size<=MAX_INPUT,
         "Critical source must be bounded independent owned regular file")
    raw=read(path,MAX_INPUT)
    need(stamp(path.lstat())==stamp(before),"Critical source changed after complete read")
    return raw,stamp(before)


def capture_critical(root,stage):
    need(stage in ("run-exit","retain-entry","retain-exit"),"Exact critical capture stage")
    destination,files=critical_capture_directory()
    rows=[]; total=0; complete=True
    need(len(CRITICAL_PATHS)==17 and len(set(CRITICAL_PATHS))==17,"Fixed critical path universe")
    for index,name in enumerate(CRITICAL_PATHS):
        clock(); target=files/(str(index).zfill(2)+".body")
        try:
            observed=critical_source(root,name)
            if observed is None:
                need(not target.exists() and not target.is_symlink(),"Captured source disappeared")
                rows.append({"source":name,"status":"ABSENT","identity":None})
                continue
            raw,original_stamp=observed
            total+=len(raw)
            need(total<=CRITICAL_BODY_LIMIT,"Critical capture aggregate byte bound")
            if target.exists() or target.is_symlink():
                current=target.lstat()
                need(current.st_nlink==1 and read(target,MAX_INPUT)==raw,
                     "Earlier exact critical capture differs")
            else:
                write(target,raw)
            need(stamp((root/name).lstat())==original_stamp,
                 "Critical source changed during local custody")
            rows.append({"source":name,"status":"COMPLETE_LOCAL_READBACK",
                "identity":pin(raw),"capture_path":"files/"+target.name,
                "source_stamp":list(original_stamp)})
        except Exception as error:
            complete=False
            rows.append({"source":name,"status":"CAPTURE_ERROR","identity":None,
                         "error_type":type(error).__name__,"error":str(error)})
    manifest={"schema":"p196.union-accounting.fixed-inner-capture.v1",
        "stage":stage,"candidate":CANDIDATE,"worker_manifest":WORKER_MANIFEST,
        "source_root":str(root),"selected_paths":list(CRITICAL_PATHS),"entries":rows,
        "complete_present_files":complete,"captured_body_bytes":sum(
            row["identity"]["bytes"] for row in rows if row["identity"] is not None),
        "body_bytes_limit":CRITICAL_BODY_LIMIT,"file_bytes_limit":MAX_INPUT,
        "whole_capture_bytes_limit":CRITICAL_CAPTURE_LIMIT,
        "absent_is_not_worker_outcome":True,"worker_acceptance":False,
        "native_runs":0,"original_requests":0}
    raw=encoded(manifest)
    need(len(raw)<=CRITICAL_MANIFEST_LIMIT,"Critical capture manifest bound")
    saved=write(destination/(stage+".json"),raw)
    all_files(destination,limit=2048,total_limit=CRITICAL_CAPTURE_LIMIT)
    return {"directory":destination,"manifest":manifest,"saved":saved}


def publish_critical(capture):
    directory=capture["directory"]
    all_files(directory,limit=2048,total_limit=CRITICAL_CAPTURE_LIMIT)
    rows,missing=upload_evidence([("fixed-inner-capture",directory)])
    need(missing==[],"Fixed local capture disappeared")
    envelope={"schema":"p196.union-accounting.fixed-inner-capture-custody.v1",
        "status":"COMPLETE_REMOTE_READBACK_OF_FIXED_CAPTURE",
        "candidate":CANDIDATE,"worker_manifest":WORKER_MANIFEST,
        "local_manifest":triple(capture["saved"]),"entries":rows,
        "complete_present_files":capture["manifest"]["complete_present_files"],
        "worker_acceptance":False,"native_runs":0,"original_requests":0,
        "bulk_retention_not_required_for_this_capture":True}
    raw=encoded(envelope)
    need(len(raw)<=CRITICAL_MANIFEST_LIMIT,"Critical remote manifest bound")
    remote=upload(raw,"fixed-inner-capture-custody.json")
    receipt=encoded({"custody":remote,"local_manifest":triple(capture["saved"]),
                     "worker_acceptance":False})
    need(len(receipt)<=CRITICAL_MANIFEST_LIMIT,"Critical remote receipt bound")
    write(directory/"custody.remote.json",receipt)
    print(json.dumps({"critical_capture":remote,"worker_acceptance":False},sort_keys=True),flush=True)
    return remote


def direct_owners(root):
`,"fixed local and remote inner capture");
 one('def retain(args):\n    global LOG',
     'def retain(args):\n    global LOG,CAPTURE_ROOT',"retain authenticated capture global");
 one('           "UNION_ACCOUNTING_BOOTSTRAP_SOURCE",source_binding())\n    request_path=root/"request.json"; code=None; transport_error=None; direct=None',
     '           "UNION_ACCOUNTING_BOOTSTRAP_SOURCE",source_binding())\n    CAPTURE_ROOT=root\n    capture=capture_critical(root,"retain-entry")\n    critical_remote=publish_critical(capture)\n    need(capture["manifest"]["complete_present_files"],"Incomplete fixed inner capture")\n    request_path=root/"request.json"; code=None; transport_error=None; direct=None',
     "publish fixed inner capture before bulk retention");
 one('            files,_,_=all_files(source,limit=2048,total_limit=128*1024**2)',
     '            entry_limit=MAX_MATERIALIZE_ENTRIES if name=="bootstrap-evidence" else 2048\n            files,_,_=all_files(source,limit=entry_limit,total_limit=128*1024**2)',
     "derived materialization-only inventory limit");
 one('        "owner_export":direct,"entries":rows,"missing_roots":missing,"originals_deleted":0,',
     '        "owner_export":direct,"entries":rows,"missing_roots":missing,"originals_deleted":0,\n        "independent_fixed_inner_capture":critical_remote,',
     "bulk receipt links independent inner capture");
 one('        return {"prepare":materialize,"run":run_worker,"retain":retain}[a.mode](a)',
     '        result={"prepare":materialize,"run":run_worker,"retain":retain}[a.mode](a)',
     "preserve phase result before fixed local exit capture");
 one('        return 128+SIGNAL if SIGNAL is not None else 1\n\n\nif __name__=="__main__":',
     String.raw`        result=128+SIGNAL if SIGNAL is not None else 1
    if CAPTURE_ROOT is not None:
        try:
            captured=capture_critical(CAPTURE_ROOT,a.mode+"-exit")
            need(captured["manifest"]["complete_present_files"],"Incomplete fixed exit capture")
        except BaseException as error:
            print("Fixed inner capture failed: "+type(error).__name__+": "+str(error),file=sys.stderr)
            if result==0:
                result=1
    return result


if __name__=="__main__":`,"always-uploaded exit capture retains original nonzero result");
 return {after:s,stages};
});
