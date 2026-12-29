import json,hashlib,os,stat,subprocess
from pathlib import Path
root=Path("/workspace/scratch/p196-manager365-native-recovery")
out=root/"recovered153-cap-firstbit"/"recovery"
plan=json.loads((out/"minimal-closure.json").read_text())
rows=[r for r in plan["rows"] if r.get("object")]
paths=subprocess.run(["rg","--files","-g","*.olean","-g","!**/runtime36/**",str(root)],check=True,text=True,capture_output=True).stdout.splitlines()
by={}
for p in paths:
    if "/P196/" in p:
        m="P196."+p.rsplit("/P196/",1)[1][:-6].replace("/",".")
        by.setdefault(m,[]).append(p)
cache={}; result=[]
def identity(p,st):
    k=(st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns)
    if k in cache:return cache[k]
    a=hashlib.sha1();a.update(("blob "+str(st.st_size)+"\0").encode());b=hashlib.sha256()
    with open(p,"rb") as f:
        while True:
            q=f.read(1048576)
            if not q:break
            a.update(q);b.update(q)
    h={"blob":a.hexdigest(),"sha256":b.hexdigest(),"bytes":st.st_size}
    cache[k]=h;return h
for r in rows:
    matches=[];mismatches=[];excluded=[]
    for p in sorted(by.get(r["module"],[])):
        s=os.lstat(p)
        if not stat.S_ISREG(s.st_mode):excluded.append({"path":p,"reason":"not_regular"});continue
        h=identity(p,s)
        item={"path":p,"identity":h,"nlink":s.st_nlink,"mode":oct(stat.S_IMODE(s.st_mode))}
        (matches if h==r["object"] else mismatches).append(item)
    result.append({"module":r["module"],"expected":r["object"],"matches":matches,"mismatches":mismatches,"excluded":excluded})
receipt={"schema":"FirstBitRecovery153.DurableObjectScan.v1","root":str(root),"exact_expected_map":"0218d09373a1386dfc52656e14550be512303d95","rows":result,"counts":{"all_paths":len(paths),"required_parents":len(rows),"matching_modules":sum(bool(r["matches"]) for r in result),"missing_modules":sum(not r["matches"] for r in result),"unique_files_hashed":len(cache)},"operations":{"copies":0,"decodes":0,"encodes":0,"proof_invocations":0},"qualification":"Read-only exact restoration preflight; mismatching object versions are excluded."}
text=json.dumps(receipt,ensure_ascii=False,indent=2)+"\n"
(out/"durable-object-scan.json").write_text(text)
print(json.dumps({"counts":receipt["counts"],"missing":[r["module"] for r in result if not r["matches"]],"receipt":str(out/"durable-object-scan.json")}))

