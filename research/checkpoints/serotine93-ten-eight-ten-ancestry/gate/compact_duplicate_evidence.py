#!/usr/bin/env python3
"""Preserve one exact copy of each old import; retain every actual proof outcome."""
import argparse,hashlib,json,os,pathlib,shutil,stat
def sha(raw):return hashlib.sha256(raw).hexdigest()
def need(ok,message):
    if not ok:raise ValueError(message)
def safe(name):
    p=pathlib.PurePosixPath(name)
    need(isinstance(name,str) and name and "\x00" not in name and "\\" not in name and
         not p.is_absolute() and ".." not in p.parts and str(p)==name,"Unsafe path")
    return name
def read(path):
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Symlink evidence")
    st=path.stat();need(stat.S_ISREG(st.st_mode) and st.st_size<=256*1024**2,"Invalid evidence file")
    raw=path.read_bytes();need(len(raw)==st.st_size,"Evidence changed")
    return raw
def matches(path,pin):
    if not path.exists():return False
    raw=read(path)
    return len(raw)==pin["bytes"] and sha(raw)==pin["sha256"]
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--packet",required=True);ap.add_argument("--output",required=True)
    a=ap.parse_args();packet=pathlib.Path(a.packet).resolve();out=pathlib.Path(a.output).resolve()
    raw=read(packet/"inputs.json")
    need(sha(raw)==os.environ["P196_EXPECTED_INPUTS_SHA256"],"Input binding changed")
    inputs=json.loads(raw)
    rows=[]
    for p in inputs["import_manifests"]:
        mr=read(packet/safe(p["path"]))
        need(len(mr)==p["bytes"] and sha(mr)==p["sha256"],"Manifest changed")
        rows.extend(json.loads(mr)["modules"])
    need(len(rows)==243 and len({r["module"] for r in rows})==243,"Finite import scope changed")
    record={"schema":"r93-identical-import-evidence-dedup-v1","inputs_sha256":sha(raw),
            "old_proof_execution":0,"gate_results_modified":False,"retained":[],
            "packet_duplicates_omitted":[],"preflight_duplicates_removed":[],"unavailable_inputs":[]}
    omit=set()
    for row in rows:
        stem=row["module"].replace(".","/")
        for kind,suffix in (("source",".lean"),("object",".olean"),("trace",".trace")):
            if kind not in row:continue
            pin=row[kind]
            gp=out/"gate/work"/(stem+suffix);pp=out/"preflight/work"/(stem+suffix)
            rawpath=packet/safe(pin["path"]) if "path" in pin else None
            retained=None
            if matches(gp,pin):retained=gp
            elif matches(pp,pin):retained=pp
            elif rawpath is not None and matches(rawpath,pin):
                retained=out/"preserved-original-imports"/(stem+suffix)
                retained.parent.mkdir(parents=True,exist_ok=True)
                with retained.open("xb") as f:f.write(read(rawpath))
            if retained is None:
                record["unavailable_inputs"].append({"module":row["module"],"kind":kind,
                    "bytes":pin["bytes"],"sha256":pin["sha256"]})
                continue
            target={"module":row["module"],"kind":kind,"path":str(retained.relative_to(out)),
                    "bytes":pin["bytes"],"sha256":pin["sha256"]}
            record["retained"].append(target)
            if retained==gp and matches(pp,pin):
                need(pp!=gp,"Cannot remove retained evidence")
                pp.unlink()
                record["preflight_duplicates_removed"].append({**target,
                    "omitted_path":str(pp.relative_to(out))})
            if rawpath is not None and matches(rawpath,pin):
                omit.add(pin["path"])
                record["packet_duplicates_omitted"].append({**target,"omitted_path":pin["path"]})
    def ignore(directory,names):
        relative=pathlib.Path(directory).relative_to(packet)
        return [name for name in names if (relative/name).as_posix() in omit]
    shutil.copytree(packet,out/"published-controls",dirs_exist_ok=True,ignore=ignore)
    path=out/"identical-import-evidence-dedup.json"
    with path.open("x") as f:json.dump(record,f,indent=2,sort_keys=True);f.write("\n")
    print(json.dumps({"schema":record["schema"],"retained":len(record["retained"]),
        "packet_duplicates_omitted":len(record["packet_duplicates_omitted"]),
        "preflight_duplicates_removed":len(record["preflight_duplicates_removed"]),
        "unavailable_inputs":len(record["unavailable_inputs"]),"gate_results_modified":False},sort_keys=True))
if __name__=="__main__":main()
