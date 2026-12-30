#!/usr/bin/env python3
"""Offline exact generation bundle and current-main binding; no network."""
import ast, base64, datetime as dt, hashlib, json, os, re, resource, signal, stat, sys, time
from pathlib import Path
SCHEMA="p196.hosted-generation.v1"
WORKFLOW=".github/workflows/generate-migration-catalogs.yml"
REPO="taco-jpg/p196-algorithm"
FILES={"generation_runner.py","test_generation_runner.py","outercatalog_driver.py","generation-recipe.json"}
class Refusal(Exception):pass
def need(value,code):
    if not value:raise Refusal(code)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
      "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}
def parsed(raw):
    def pairs(rows):
        out={}
        for k,v in rows:
            need(k not in out,"DUPLICATE_JSON");out[k]=v
        return out
    return json.loads(raw.decode("utf-8"),object_pairs_hook=pairs,
      parse_constant=lambda _:(_ for _ in ()).throw(Refusal("NONFINITE_JSON")))
def encoded(value):
    return (json.dumps(value,sort_keys=True,ensure_ascii=True,allow_nan=False,separators=(",",":"))+"\n").encode("ascii")
def read(path,cap):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK|os.O_CLOEXEC)
    try:
        st=os.fstat(fd);need(stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid()
          and st.st_nlink==1 and st.st_size<=cap,"INPUT_FILE")
        parts=[];size=0
        while True:
            block=os.read(fd,min(65536,cap+1-size))
            if not block:break
            size+=len(block);need(size<=cap,"INPUT_CAP");parts.append(block)
        end=os.fstat(fd)
        need(size==st.st_size and (st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)==
          (end.st_dev,end.st_ino,end.st_size,end.st_mtime_ns,end.st_ctime_ns),"INPUT_CHANGED")
        return b"".join(parts)
    finally:os.close(fd)
def write(path,raw):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)
    try:
        view=memoryview(raw)
        while view:
            n=os.write(fd,view);need(n>0,"SHORT_WRITE");view=view[n:]
        os.fsync(fd)
    finally:os.close(fd)
    need(pin(read(path,len(raw)))==pin(raw),"WRITE_READBACK")
def valid_pin(value):
    need(isinstance(value,dict) and set(value)=={"bytes","git_blob","sha256"}
      and type(value["bytes"]) is int and 0<=value["bytes"]<=4194304
      and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"])
      and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"]),"PIN")
def utc(text):
    need(isinstance(text,str) and text.endswith("Z"),"UTC")
    return dt.datetime.fromisoformat(text[:-1]+"+00:00").timestamp()
def event_binding(decision,event,env):
    need(decision["schema"]==SCHEMA+".root-execution" and decision["enabled"] is True
      and decision["owner_agent_id"]==879 and decision["repository"]==REPO
      and decision["workflow_path"]==WORKFLOW and decision["activation_limit"]==1
      and decision["native_commands"]==0 and decision["remote_ref_writes"]==0
      and decision["original_artifact_requests"]==0 and decision["native_acceptance"] is None,
      "ROOT_SCOPE")
    before=decision["main_before"]
    need(isinstance(before,dict) and set(before)=={"commit","tree"}
      and all(isinstance(v,str) and re.fullmatch("[0-9a-f]{40}",v) and v!="0"*40 for v in before.values()),"BEFORE")
    ownership=decision["ownership_at_issue"]
    need(ownership["agent_id"]==879 and set(ownership["fences"])=={"assembly","transport","organization"}
      and all(type(v) is int and v>0 for v in ownership["fences"].values()),"CURRENT_OWNERSHIP")
    valid_pin(ownership["receipt"])
    expected={"GITHUB_EVENT_NAME":"push","GITHUB_REF":"refs/heads/main","GITHUB_REPOSITORY":REPO,
      "GITHUB_REPOSITORY_ID":"1417407400","GITHUB_ACTOR_ID":"128518157","GITHUB_RUN_ATTEMPT":"1"}
    need(all(env.get(k)==v for k,v in expected.items()),"EVENT_ENV")
    sha=env.get("GITHUB_SHA","");run=env.get("GITHUB_RUN_ID","")
    need(re.fullmatch("[0-9a-f]{40}",sha) and sha!=before["commit"]
      and re.fullmatch("[1-9][0-9]{0,19}",run) and env.get("GITHUB_WORKFLOW_SHA")==sha
      and env.get("GITHUB_WORKFLOW_REF")==REPO+"/"+WORKFLOW+"@refs/heads/main","WORKFLOW_ENV")
    need(event.get("before")==before["commit"] and event.get("after")==sha
      and event.get("ref")=="refs/heads/main" and event.get("created") is False
      and event.get("deleted") is False and event.get("forced") is False
      and event.get("repository",{}).get("id")==1417407400
      and event.get("sender",{}).get("id")==128518157,"EXACT_PUSH")
    issued=utc(decision["issued_at"]);expires=utc(decision["expires_at"]);now=time.time()
    need(0<expires-issued<=43200 and issued<=now and now+10800<=expires,"EXECUTION_WINDOW")
    return {"commit":sha,"before":before["commit"],"run_id":int(run),"attempt":1,
            "ref":"refs/heads/main","repository":REPO,"actor_id":128518157}
def alarm(_s,_f):raise Refusal("BOOTSTRAP_DEADLINE")
def main():
    temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True);wire=temp/"p196-generation-wire"
    st=wire.lstat();need(stat.S_ISDIR(st.st_mode) and st.st_uid==os.getuid()
      and st.st_mode&0o077==0 and wire.resolve(strict=True)==wire,"WIRE_DIRECTORY")
    for k,v in ((resource.RLIMIT_CPU,60),(resource.RLIMIT_AS,536870912),
                (resource.RLIMIT_FSIZE,2097152),(resource.RLIMIT_CORE,0)):
        resource.setrlimit(k,(v,v))
    signal.signal(signal.SIGALRM,alarm);signal.setitimer(signal.ITIMER_REAL,60)
    result={"schema":SCHEMA+".bootstrap","complete":False,"failure":None,
            "network_requests":0,"native_commands":0}
    evidence=temp/"p196-generation-evidence"
    try:
        part_pins=parsed(os.environ["P196_FRAGMENT_PINS"].encode("ascii"))
        need(isinstance(part_pins,list) and 1<=len(part_pins)<=32,"PART_COUNT")
        parts=[]
        for i,p in enumerate(part_pins):
            valid_pin(p);raw=read(wire/("part-%03d.b64"%i),12288)
            need(pin(raw)==p and re.fullmatch(b"[A-Za-z0-9+/=]*",raw),"PART_PIN");parts.append(raw)
        wire64=b"".join(parts);raw=base64.b64decode(wire64,validate=True)
        need(base64.b64encode(raw)==wire64 and len(raw)<=262144
          and pin(raw)==parsed(os.environ["P196_WIRE_PIN"].encode("ascii")),"WIRE_PIN")
        payload=parsed(raw);need(set(payload)=={"bundle","selection_raw","root_decision_raw"},"PAYLOAD")
        source=payload["bundle"];decision_raw=payload["root_decision_raw"].encode("utf-8")
        need(len(decision_raw)<=65536,"DECISION_CAP");decision=parsed(decision_raw)
        selection_raw=payload["selection_raw"].encode("utf-8");selection=parsed(selection_raw)
        valid_pin(source["controller_source"]);valid_pin(decision["source_review"])
        need(decision["source"]==source["controller_source"]
          and selection["source"]==source["controller_source"]
          and selection["root_decision"]==pin(decision_raw) and selection["enabled"] is True
          and decision["candidate"]==selection["candidate"]
          and decision["recipe"]==selection["recipe"] and decision["supervisor"]==selection["supervisor"]
          and decision["limits"]==selection["limits"]
          and decision["aggregate_seconds"]==selection["aggregate_seconds"],"CONTROL_JOINS")
        event=event_binding(decision,parsed(read(Path(os.environ["GITHUB_EVENT_PATH"]),1048576)),os.environ)
        need(set(source["files"])==FILES and set(selection["files"])==FILES,"FILE_DOMAIN")
        bundle=temp/"p196-generation-bundle";bundle.mkdir(mode=0o700,exist_ok=False)
        for name,item in sorted(source["files"].items()):
            body=item["raw"].encode("utf-8");valid_pin(item["identity"])
            need(item["identity"]==selection["files"][name] and pin(body)==item["identity"],"FILE_PIN")
            if name.endswith(".py"):ast.parse(body.decode("utf-8"),filename=name)
            else:parsed(body)
            write(bundle/name,body)
        write(wire/"selection.json",selection_raw);write(wire/"root-decision.json",decision_raw)
        context={"schema":SCHEMA+".context","candidate":selection["candidate"],
                 "selection":pin(selection_raw),"event":event,"root_decision":pin(decision_raw),
                 "controller_source":source["controller_source"]}
        write(wire/"context.json",encoded(context))
        evidence.mkdir(mode=0o700,exist_ok=False)
        write(evidence/"selection.json",selection_raw)
        write(evidence/"root-decision.json",decision_raw)
        write(evidence/"context.json",encoded(context))
        result.update(complete=True,source=source["controller_source"],selection=pin(selection_raw),
          root_decision=pin(decision_raw),candidate=selection["candidate"],event=event,
          files=selection["files"],fragment_count=len(part_pins),wire=pin(raw))
    except BaseException as exc:
        result["failure"]=str(exc) if isinstance(exc,Refusal) and re.fullmatch("[A-Z0-9_]{1,96}",str(exc)) else "BOOTSTRAP_FAILURE"
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    receipt=encoded(result);need(len(receipt)<=16384,"RECEIPT_CAP");write(wire/"bootstrap.json",receipt)
    if evidence.exists():write(evidence/"bootstrap.json",receipt)
    print("P196_GENERATION_BOOTSTRAP "+receipt.decode("ascii").strip(),flush=True)
    return 0 if result["complete"] else 1
if __name__=="__main__":sys.exit(main())
