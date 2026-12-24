from pathlib import Path
import json,hashlib
def rev(n): return int(str(n)[::-1])
def carry(s):
 c=[0]
 for x in s:c.append((x+c[-1])//10)
 return c
words={8:[[9,9,0,13,13,0,9,9]],9:[[9,9,0,13,2*a,13,0,9,9] for a in range(10)],10:[[9,9,0,13,a,a,13,0,9,9] for a in range(19)]}
records=[]
for L,ws in words.items():
 for s in ws:
  c=carry(s);r={"L2":L,"S":s,"carryS":c,"cuts":c[L-3]==1 and c[L-4]==0 and c[L]==0}
  if r["cuts"]:
   xs=[sum(x*10**i for i,x in enumerate(s))]
   for _ in range(6):xs.append(xs[-1]+rev(xs[-1]))
   widths=[len(str(x)) for x in xs]
   r.update(n3_to_n9=xs,widths=widths,clock=[0]+[int(widths[i+1]>widths[i]) for i in range(6)],pal9=xs[-1]==rev(xs[-1]),first_from_j3=all(x!=rev(x) for x in xs[:-1]))
  records.append(r)
summary={L:{"word_count":len(words[L]),"correct_cuts":sum(r["L2"]==L and r["cuts"] for r in records),"pal9":sum(r["L2"]==L and r.get("pal9",False) for r in records)} for L in words}
result={"status":"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED","scope":"Complete paired words at widths8,9,10; no initial seed enumeration or ancestry claim.","summary":summary,"records":records}
p=Path(__file__).with_suffix(".json");p.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"summary":summary,"result_sha256":hashlib.sha256(p.read_bytes()).hexdigest(),"source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}))
