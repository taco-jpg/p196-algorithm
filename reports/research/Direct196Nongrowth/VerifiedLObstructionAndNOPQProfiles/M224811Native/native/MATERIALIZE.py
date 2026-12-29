import json,hashlib,os,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
p=root/"PREPARATION_INPUT.json"
d=json.loads(p.read_text())
assert d["root"]==str(root)
assert not (root/"INPUT.json").exists() and not (root/"PLAN.json").exists()
def pin(path):
    path=Path(path); n=path.stat().st_size
    sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
    with path.open("rb") as f:
        while True:
            b=f.read(1048576)
            if not b:break
            sha.update(b);git.update(b)
    return {"path":str(path),"bytes":n,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def check(path,p):
    v=pin(path)
    for k in ("bytes","sha256","git_blob"):
        if k in p:assert v[k]==p[k],(str(path),k)
    return v
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("x",encoding="utf-8",newline="\n") as f:f.write(raw)
    return pin(path)
source=root/"sources"/Path(*d["module"].split(".")).with_suffix(".lean")
audit=root/"audit"/"ImportedAudit.lean"
sp=write(source,d["source"]);ap=write(audit,d["audit"])
check(source,d["sourcePin"]);check(audit,d["auditPin"])
rows=[]
for row in d["closure"]["rows"]:
    out={"module":row["module"]}
    rel=Path(*row["module"].split("."))
    for kind,folder,suffix in (("source","sources",".lean"),("object","objects",".olean")):
        old=row[kind];check(old["path"],old)
        target=root/folder/rel.with_suffix(suffix);target.parent.mkdir(parents=True,exist_ok=True)
        os.link(old["path"],target)
        out[kind]=check(target,old)
    rows.append(out)
d["closure"]={"nodes":len(rows),"rows":rows}
dep=next(x for x in rows if x["module"]==d["dependency"]["module"])
d["dependency"]["source"]=dep["source"]["path"]
d["dependency"]["object"]=dep["object"]["path"]
ip=write(root/"INPUT.json",json.dumps(d,indent=2,ensure_ascii=False)+"\n")
m={"schema":"p196-387-verified-hardlinks-materialization-v1","root":str(root),"source":sp,"audit":ap,"dependency_source":dep["source"],"dependency_object":dep["object"],"accepted_closure":rows,"hardlinks":2*len(rows),"native_processes_created":0}
mp=write(root/"MATERIALIZATION.json",json.dumps(m,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":"MATERIALIZED","input":ip,"materialization":mp,"source":sp,"audit":ap,"accepted_nodes":len(rows),"native_processes_created":0}))
