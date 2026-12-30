#!/usr/bin/env python3
"""Read-only lookup in the unchanged accepted F5 certificate.
Usage: inspect_existing_f5.py /path/to/Agent124FourDigit INPUT.json
This is diagnostic extraction, not a new Lean proof.
"""
import hashlib, json, re, sys
from pathlib import Path
root=Path(sys.argv[1])
manifest=json.loads(Path(sys.argv[2]).read_text())
defs={}
def parse(src):
    ts=re.findall(r"\(|\)|\.node|\.empty|\d+|leaf\d+",src)
    cursor=0
    def go():
        nonlocal cursor
        tok=ts[cursor]; cursor+=1
        if tok==".empty": return None
        if tok.startswith("leaf"): return defs[tok]
        assert tok=="(" and ts[cursor]==".node"
        cursor+=1
        key,rank=int(ts[cursor]),int(ts[cursor+1]); cursor+=2
        left,right=go(),go()
        assert ts[cursor]==")"; cursor+=1
        return key,rank,left,right
    node=go()
    assert cursor==len(ts)
    return node
files=manifest["dependencies"]["table_source_files"]
for item in sorted(files,key=lambda z:z["path"]):
    name=Path(item["path"]).name
    if not re.fullmatch(r"A124F5Data\d+\.lean",name): continue
    raw=(root/name).read_bytes()
    git=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    assert git==item["git"],(name,git,item["git"])
    for name,expr in re.findall(r"def (leaf\d+) : CodeTree := ([^\n]+)",raw.decode()):
        defs[name]=parse(expr)
item=next(z for z in files if z["path"].endswith("/A124F5Tree.lean"))
raw=(root/"A124F5Tree.lean").read_bytes()
assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==item["git"]
tree=parse(re.search(r"def ranks : CodeTree := ([^\n]+)",raw.decode()).group(1))
def code(word):
    c=1
    for x in word: c=19*c+x
    return c
def lookup(c):
    node,path=tree,[]
    while node is not None:
        k,r,left,right=node; path.append(k)
        if c<k: node=left
        elif k<c: node=right
        else: return {"rank":r,"path":path}
    return None
rows=[]
for x in range(19):
    for y in range(19):
        word=[11,7,18,x,y]; c=code(word); found=lookup(c)
        if found is not None: rows.append({"word":word,"code":c,**found})
assert rows==manifest["exact_table_lookups"]
print(json.dumps({"status":"diagnostic exact lookup match","leaf_count":len(defs),"rows":rows},indent=2))
