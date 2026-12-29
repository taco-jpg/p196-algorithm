"""Bind the literal Lean rows to unchanged cycleData. Run from repository root."""
from pathlib import Path
import ast, hashlib, re, json, sys
root=Path("lean/P196/Agent117RemainingCycles")
where=Path(__file__).resolve().parent
records=[["One",7,[[138,278],[198,502],[626,164]]],["Six",7,[[248,437],[790,31],[911,46]]],["Three",8,[[275,752]]]]
for tag,k,cycles in records:
    src=where/("Slice"+tag+".lean.txt")
    if not src.exists(): src=where/("Slice"+tag+".lean")
    text=src.read_text()
    rows=[ast.literal_eval(re.search(r"^def row"+tag+str(t)+r" : Word := (\[.*\])$",text,re.M)[1]) for t in range(5)]
    for num,i in cycles:
        path=root/f"Cycle{num}_k{k}.lean"
        u=ast.literal_eval(re.search(r"^def cycleData .*? := (\[.*\])$",path.read_text(),re.M)[1])
        packed=[u[i-j] for j in range(5)]
        unpacked=[[(z//2//(19**h))%19 for h in range(k)] for z in packed]
        assert unpacked==rows
        print(tag,path,hashlib.sha256(path.read_bytes()).hexdigest(),i,packed,unpacked)

