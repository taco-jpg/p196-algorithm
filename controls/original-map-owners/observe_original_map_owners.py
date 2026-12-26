#!/usr/bin/env python3
"""Observe exact original-map rows; never infer complete current-union ownership."""
import argparse, hashlib, json, os, stat, subprocess, sys, time, types
from pathlib import Path

MAP = "docs/history/physical_migration.json"
MAP_PIN = {"bytes":55123794,"sha256":"582515b8654816193598f11d3854243f49d81ce924ae9e4c5f3e4c8c684c9186","git_blob":"4d6ef631240fa14c08d230d0050d172d1078f41c"}
HELPER_PIN = {"bytes":8467,"sha256":"eee502c4cb51ce88b97e87c781d936eab0509e9acd3e02f0a195603589678c09","git_blob":"734b84c71a6531985d06bf8f00809f8f05648754"}
SELECTOR_PIN = {"bytes":29214,"sha256":"0b6d73468b6d9f624247cffd776af48e966bdd19d5ccc5979de4d346fc78c833","git_blob":"7cede2ab923c3342c68f7489360793614761f7fe"}
BASE = "517b895d18591aaa1fb7730d1e016de89cc23153"
CANDIDATE = "532cc506c15db84d33ce633994598b79d393df81"
TREE = "4b042bcafb846ef7fc907b76b10669a2db6752e5"
START = time.monotonic()


def need(ok, message):
    if not ok:
        raise ValueError(message)


def clock():
    need(time.monotonic() - START < 600, "Owner observation deadline")


def identity(raw):
    git = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0")
    git.update(raw)
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":git.hexdigest()}


def stamp(s):
    return (s.st_dev,s.st_ino,s.st_mode,s.st_uid,s.st_gid,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)


def real(path, directory=False):
    path = Path(path).absolute()
    for p in (path,*path.parents):
        need(not stat.S_ISLNK(p.lstat().st_mode), "Redirected ancestry")
    need(path.resolve() == path, "Noncanonical absolute path")
    need(path.is_dir() if directory else path.is_file(), "Unexpected input type")
    return path


def relative(name):
    need(isinstance(name,str) and name and not name.startswith("/") and "\\" not in name
         and "\0" not in name and all(x not in ("",".","..") for x in name.split("/")), "Unsafe relative path")
    return name


def read(path, limit):
    clock()
    path = real(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_size <= limit, "Input size/type")
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as f:
        need(stamp(os.fstat(f.fileno())) == stamp(before), "Opened input changed")
        raw = f.read(limit+1)
        need(len(raw)<=limit and stamp(os.fstat(f.fileno()))==stamp(before), "Input changed or exceeded limit")
    need(stamp(path.lstat())==stamp(before), "Input changed after read")
    clock()
    return raw,stat.S_IMODE(before.st_mode)


def parse(raw):
    def unique(items):
        result={}
        for k,v in items:
            need(k not in result,"Duplicate JSON key")
            result[k]=v
        return result
    def nonfinite(value):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw,object_pairs_hook=unique,parse_constant=nonfinite)


def git(root,*args):
    clock()
    env={k:os.environ[k] for k in ("PATH","HOME","LANG","LC_ALL","TMPDIR","TZ") if k in os.environ}
    env.update(GIT_OPTIONAL_LOCKS="0",GIT_TERMINAL_PROMPT="0",GIT_NO_LAZY_FETCH="1",
               GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL="/dev/null",GIT_PROTOCOL_FROM_USER="0",
               GIT_ALLOW_PROTOCOL="file")
    p=subprocess.run(["git","-c","core.fsmonitor=false","-c","gc.auto=0","-C",str(root),*args],
        stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,
        timeout=min(30,max(1,600-(time.monotonic()-START))),check=False,shell=False)
    need(p.returncode==0,"Read-only Git command failed: "+repr(args))
    need(len(p.stdout)<=16*1024**2 and len(p.stderr)<=1024**2,"Git output bound")
    return p.stdout


def tuples(raw):
    result={}
    for part in raw.split(b"\0"):
        if not part:
            continue
        metadata,name=part.split(b"\t",1)
        mode,kind,oid=metadata.decode("ascii").split()
        path=relative(name.decode("utf-8"))
        need(path not in result and kind=="blob" and mode in ("100644","100755"),"Tracked leaf type")
        result[path]={"mode":mode,"git_blob":oid}
    return result


def write(output,name,value):
    raw=json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False).encode()+b"\n"
    need(len(raw)<=64*1024**2,"Owner output bound")
    path=output/relative(name)
    need(path.parent==output,"Evidence output path")
    with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600),"wb") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())
    return {"path":str(path),**identity(raw),"filesystem_mode":0o600}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("root","selector","map-helper","output"):
        p.add_argument("--"+name,required=True)
    a=p.parse_args()
    root=real(a.root,True)
    output=Path(a.output).absolute()
    real(output.parent,True)
    need(not output.exists() and not output.is_symlink()
         and not output.is_relative_to(root) and not root.is_relative_to(output),"Fresh external output")
    selector_raw,_=read(a.selector,256*1024)
    need(identity(selector_raw)==SELECTOR_PIN,"Exact finite selector differs")
    names=parse(selector_raw)["paths"]
    need(len(names)==380 and len(set(names))==380,"Exact380 selection")
    for name in names:
        relative(name)
    helper_raw,_=read(a.map_helper,32768)
    need(identity(helper_raw)==HELPER_PIN,"Exact record-stream helper differs")
    helper=types.ModuleType("exact_original_map_reader")
    helper.__file__=str(real(a.map_helper))
    exec(compile(helper_raw,helper.__file__,"exec"),helper.__dict__)
    need(git(root,"rev-parse","HEAD").decode().strip()==CANDIDATE
         and git(root,"rev-parse","HEAD^{tree}").decode().strip()==TREE,"Observation candidate differs")
    gitdir=real(git(root,"rev-parse","--absolute-git-dir").decode().strip(),True)
    need(not (gitdir/"objects/info/alternates").exists(),"Standalone object custody required")
    controls={}
    for name in ("HEAD","index","config","packed-refs"):
        path=gitdir/name
        controls[name]=identity(read(path,16*1024**2)[0]) if path.exists() else None
    raw_map,_=read(root/MAP,64*1024**2)
    need(identity(raw_map)==MAP_PIN,"Complete original map differs")
    current=tuples(git(root,"ls-tree","-rz","--full-tree",CANDIDATE))
    baseline=tuples(git(root,"ls-tree","-rz","--full-tree",BASE))
    moves,destinations,metadata={},{},{}
    rows={name:[] for name in names}
    for event in helper.events(raw_map):
        clock()
        if event[0]=="value" and event[1] in ("schema_version","base_commit"):
            metadata[event[1]]=event[2]
        elif event[:2]==("row","moves"):
            row=event[3]
            old,new=relative(row["old_path"]),relative(row["new_path"])
            need(old not in moves and new not in destinations,"Ambiguous original move")
            moves[old]=new; destinations[new]=old
    need(metadata=={"schema_version":1,"base_commit":BASE},"Original map schema/base differs")
    inverse={}
    for old in baseline:
        target=moves.get(old,old)
        need(target not in inverse,"Ambiguous baseline-to-current path")
        inverse[target]=old
    for event in helper.events(raw_map):
        clock()
        if event[0]!="row":
            continue
        _,collection,index,row,start,end=event
        target=(row["new_path"] if collection=="moves" else
                moves.get(row["path"],row["path"]) if collection=="edits" else row["path"])
        if target not in rows:
            continue
        fragment=raw_map[start:end]
        rows[target].append({"collection":collection,"index":index,
            "json_pointer":"/"+collection+"/"+str(index),"utf8_offset":start,
            "raw_identity":identity(fragment),"complete_raw_utf8":fragment.decode(),
            "complete_row":row})
    output.mkdir(mode=0o700)
    output=real(output,True)
    entries=[]
    for name in names:
        clock()
        actual=None
        if name in current:
            body,mode=read(root/name,32*1024**2)
            actual={**identity(body),"mode":"100755" if mode&0o111 else "100644"}
            need(actual["git_blob"]==current[name]["git_blob"] and actual["mode"]==current[name]["mode"],
                 "Selected source differs: "+name)
        old=inverse.get(name)
        entries.append({"path":name,"current_identity":actual,"baseline_original_path":old,
            "baseline_original_tuple":baseline.get(old) if old is not None else None,
            "original_map_owners":rows[name],"current_union_owner_complete":False,
            "maintained_or_frozen_classification":None,
            "qualification":"Exact original4d6 rows only. Later component ownership is not inferred."})
    need(identity(read(root/MAP,64*1024**2)[0])==MAP_PIN,"Map changed during observation")
    for name,before in controls.items():
        path=gitdir/name
        after=identity(read(path,16*1024**2)[0]) if path.exists() else None
        need(after==before,"Git control changed during observation")
    need(git(root,"rev-parse","HEAD").decode().strip()==CANDIDATE,"HEAD changed")
    for entry in entries:
        if entry["current_identity"] is not None:
            body,mode=read(root/entry["path"],32*1024**2)
            need({**identity(body),"mode":"100755" if mode&0o111 else "100644"}==entry["current_identity"],
                 "Selected source changed during observation")
    result=write(output,"original-map-owner-observation.json",{
        "schema":"p196.original-map.finite-language-owner-observation.v1",
        "status":"COMPLETE_ORIGINAL_MAP_ROWS_ONLY_NOT_CURRENT_UNION_CLASSIFICATION",
        "executed":True,"candidate":{"commit":CANDIDATE,"tree":TREE},"selector":SELECTOR_PIN,
        "map":MAP_PIN,"preservation_base":BASE,"selected_count":len(entries),"entries":entries,
        "git_controls_unchanged":True,"selected_source_rechecked":True,"source_writes":0,
        "native_runs":0,"old_R_acceptance":False,"elapsed_seconds":time.monotonic()-START})
    write(output,"completion.json",{"status":"READ_ONLY_OBSERVATION_COMPLETE","output":result,
                                  "classification_inferred":False})
    print(json.dumps(result,sort_keys=True))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
