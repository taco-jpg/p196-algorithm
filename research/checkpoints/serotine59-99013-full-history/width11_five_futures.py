from pathlib import Path
import json,hashlib
def rev(n): return int(str(n)[::-1])
def carry(s):
 c=[0]
 for x in s:c.append((x+c[-1])//10)
 return c
records=[]
for a,b in [(1,3),(2,4),(4,6),(5,7),(9,0)]:
 s=[9,9,0,13,b,2*a,b,13,0,9,9]
 cs=carry(s)
 xs=[sum(x*10**i for i,x in enumerate(s))]
 for _ in range(6):xs.append(xs[-1]+rev(xs[-1]))
 ds=[[int(c) for c in str(x)[::-1]] for x in xs]
 ps=[[d[i]+d[-1-i] for i in range(len(d))] for d in ds]
 widths=list(map(len,ds));cc=list(map(carry,ps))
 records.append(dict(a=a,b=b,S=s,carryS=cs,n3_to_n9=xs,widths=widths,
  clock=[cs[-1]]+[c[-1] for c in cc[:-1]],
  pal9=xs[-1]==rev(xs[-1]),first_from_j3=all(x!=rev(x) for x in xs[:-1]),
  R=ps[0],T=ps[1],Q=ps[2],carryR=cc[0],carryT=cc[1]))
out=dict(status="COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",
 scope="Five width11 paired words from the separate source-only modular/carry reduction; no initial seed enumeration or ancestry claim.",
 records=records,pal9_count=sum(r["pal9"] for r in records))
p=Path(__file__).with_suffix(".json");p.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(dict(pal9_count=out["pal9_count"],records=[{k:r[k] for k in ["a","b","n3_to_n9","clock","pal9"]} for r in records],
 source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),result_sha256=hashlib.sha256(p.read_bytes()).hexdigest())))
