from pathlib import Path
import json,hashlib
def rev(n):return int(str(n)[::-1])
def carry(s):
 c=[0]
 for x in s:c.append((x+c[-1])//10)
 return c
def pairs(n):
 d=[int(c) for c in str(n)[::-1]]
 return [d[i]+d[-i-1] for i in range(len(d))]
records=[];counts=dict(words=0,cuts=0,residue=0,full_future=0,pal9=0)
for b in range(19):
 for c in range(19):
  counts["words"]+=1
  s=[9,9,0,13,b,c,c,b,13,0,9,9];cs=carry(s)
  if not(cs[9]==1 and cs[8]==0 and cs[12]==0):continue
  counts["cuts"]+=1
  if (31+b+c)%3==0:continue
  counts["residue"]+=1
  xs=[sum(x*10**i for i,x in enumerate(s))]
  for _ in range(6):xs.append(xs[-1]+rev(xs[-1]))
  ps=list(map(pairs,xs));cc=list(map(carry,ps));widths=list(map(lambda x:len(str(x)),xs))
  clock=[cs[-1]]+[x[-1] for x in cc[:-1]]
  R,T,Q=ps[:3]
  full=(R[2]==1 and R[3]==6 and cc[0][len(R)-3]==0 and T[3]==7 and cc[1][len(T)-3]==0 and Q[:4]==[10,8,10,8] and clock==[0,1,1,1,0,0,0] and widths[:3]==[12,13,14])
  counts["full_future"]+=int(full)
  pal=xs[-1]==rev(xs[-1])
  counts["pal9"]+=int(full and pal)
  records.append(dict(b=b,c=c,S=s,carryS=cs,n3_to_n9=xs,widths=widths,clock=clock,R=R,T=T,Q=Q,carryR=cc[0],carryT=cc[1],full_future=full,pal9=pal,first_from_j3=all(x!=rev(x) for x in xs[:-1])))
out=dict(status="COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",scope="One explicit width12 full paired-word family. No initial seed or two-step ancestry is asserted.",counts=counts,records=records)
p=Path(__file__).with_suffix(".json");p.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(dict(counts=counts,candidates=[r for r in records if r["full_future"] and r["pal9"]],source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),result_sha256=hashlib.sha256(p.read_bytes()).hexdigest())))
