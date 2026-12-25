#!/usr/bin/env python3
"""Data-only source identity check; no Lean or numerical certificate execution."""
import hashlib,json,re
from pathlib import Path
root=Path(__file__).resolve().parent
read=lambda p:(root/p).read_text()
pairs=lambda s:[(int(a),int(b)) for a,b in re.findall(r"⟨\s*(\d+)\s*,\s*(\d+)\s*⟩",s)]
old=read("prior/ReadData.lean.txt"); new=read("draft/ReadData.lean.txt")
assert old[old.index("def source_leaf_000"):]==new[new.index("def source_leaf_000"):]
nodes={}
for name,typ,n,body in re.findall(r"def (\w+_leaf_\d+) : ReadTree (SparseEntry|PeriodEntry) (\d+) :=\n  \.leaf #\[([\s\S]*?)\n\]",new):
    values=pairs(body); assert len(values)==int(n)
    nodes[name]=(typ,values)
for name,typ,n,m,k,left,right in re.findall(r"def (\w+_node_\d+) : ReadTree (SparseEntry|PeriodEntry) (\d+) :=\n  ReadTree\.join \(m:=(\d+)\) \(n:=(\d+)\) (\w+) (\w+)",new):
    lt,lv=nodes[left]; rt,rv=nodes[right]
    assert lt==rt==typ and len(lv)==int(m) and len(rv)==int(k)
    assert len(lv)+len(rv)==int(n)
    nodes[name]=(typ,lv+rv)
out=[]
for module,prefix,count in [("Phase129","source",1473),("Phase130","target",12086),("Periods","period",1405)]:
    typ,n,name=re.search(r"def "+prefix+r"Tree : ReadTree (SparseEntry|PeriodEntry) (\d+) := (\w+)",new).groups()
    actual=nodes[name][1]; expected=pairs(read("prior/"+module+".lean.txt"))
    assert int(n)==count and actual==expected and len(actual)==count
    out.append({"module":module,"count":count,"ordered_pairs_identical":True})
assert read("prior/Pilot129.lean.txt")==read("draft/Pilot129.lean.txt")
print(json.dumps({"data_identity":"PASS","counts":out,"Pilot129_byte_identical":True,"Lean_executions":0},indent=2))
