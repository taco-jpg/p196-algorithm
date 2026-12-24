from pathlib import Path
import contextlib, io, json, re, runpy
with contextlib.redirect_stdout(io.StringIO()):
    m=runpy.run_path("/workspace/scratch/ee28969dc423/completewidth/global_terminal_control.py")
source=Path(m["SOURCE_ROOT"])/"P196/NeutralNineCap/EightBulkTwoColumnCycles.lean"
body=source.read_text().split("def originalVertices : Array Vertex := #[",1)[1].split("\n]",1)[0]
rows=[tuple(map(int,x)) for x in re.findall(r"⟨(\d+),⟨(\d+),(\d+),(\d+)⟩⟩",body)]
assert len(rows)==305 and rows[0]==rows[-1]
assert [v[0] for v in rows[:-1]]==list(range(304))
adj=[]
for t,(_,x,y,b) in enumerate(rows[:-1]):
    _,qx,qy,_=rows[(t+1)%304]
    f=m["right_frame"](t)
    per=[]
    for z in range(19):
        per.append([zz for zz in range(19) if (z+f["highIn"])//10==b and m["step"](t,[x,y,z],[qx,qy,zz])])
    adj.append(per)
counts=[sum(map(len,a)) for a in adj]
cycle=None
for start in range(19):
    paths={start:[]}
    for t in range(304):
        nxt={}
        for p,path in paths.items():
            for q in adj[t][p]:
                if q not in nxt: nxt[q]=path+[p]
        paths=nxt
        if not paths: break
    if start in paths and len(paths[start])==304:
        cycle=paths[start]
        break
result={"status":"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",
 "scope":"Only accepted originalVertices prefix is fixed. One extra terminal coefficient, full-width Step with actual physical highIn, bounded complete rows, both original guards, exact retained original supplied-bit equality, phase303-to0 closure. No other prefix graph is searched.",
 "empty_phases":[t for t,n in enumerate(counts) if n==0],
 "phase_edge_counts":counts,"cycle_terminal_coefficients":cycle}
out=Path(m["OUT"])/"fixed_original_cycle_terminal_extension.json"
out.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k!="phase_edge_counts"},indent=2))

