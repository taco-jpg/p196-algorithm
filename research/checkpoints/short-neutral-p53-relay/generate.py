#!/usr/bin/env python3
# Generate exact Lean all-parameter P53+neutral terminal GFFF relay,
# original MultiwallCutMacro cut loops. Input immutable NeutralSingletonRelay
# d11943300b602c72f0b6bc3ad9b53dfe9dbae713 (A2,B2,C2).
# One chosen neutral pair alpha=7,beta=9. No recurrence claimed.
import re,sys
s=open(sys.argv[1]).read()
def arr(n):
 return list(map(int,re.findall(r'\d+',re.search(r'def '+n+r':List Nat:=\[([^]]*)\]',s).group(1))))
A=arr("A2");B=arr("B2");C=arr("C2")
base=16;alpha=7;beta=9
left=A+[9]*base+B+[18]*base+C+[0]*base+[alpha,beta+9]+[9]*base
starts=[len(A),len(A)+base+len(B),len(A)+base+len(B)+base+len(C),len(A)+base+len(B)+base+len(C)+base+2]
cuts=[x+8 for x in starts]
full=left+[4]+left[::-1]
def realize(q):
 p=[min(x,9) for x in q[:len(q)//2]];r=[x-y for x,y in zip(q[:len(p)],p)]
 mid=[q[len(p)]//2] if len(q)%2 else []
 return int(''.join(map(str,p+mid+r[::-1])))
def raw(n):
 d=list(map(int,str(n)));return [x+y for x,y in zip(d,d[::-1])]
def fold(q):return q[:len(q)//2],q[len(q)//2] if len(q)%2 else None
def ports(q):
 l=[0];h=[0]
 for x in q:l.append((x+l[-1])//10)
 for x in q[::-1]:h.append((x+h[-1])//10)
 h=h[::-1];g=l[-1];m=len(q)//2
 codes=[]
 for i in range(m+1):
  d=(1 if i==0 else (q[i-1]+h[i])%10) if g else 0
  codes.append(20*l[i]+10*h[i]+d)
 return g,codes
def encode(xs):return ''.join(chr(48+x) for x in xs)
def lit(xs):return '['+','.join(map(str,xs))+']'
def center(c):return "none" if c is None else "some "+str(c)
N=realize(full);assert raw(N)==full
rows=[];codes=[];centers=[];clocks=[]
for t in range(5):
 q=raw(N);p,c=fold(q);g,ps=ports(q)
 rows.append(p);codes.append(ps);centers.append(c);clocks.append(g)
 assert any(x>9 and x!=11 for x in p[:cuts[0]])
 if t<4:
  assert g==[1,0,0,0][t],(t,g)
  for i in cuts:assert ps[i]==ps[i+1],(t,i,p[i],ps[i],ps[i+1])
  N+=int(str(N)[::-1])
# Exact last local target: two independent zero stocks separated by neutral cap.
Q=rows[-1];assert centers[-1] is None
assert Q[-base+1:]==[0]*(base-1)
assert Q[-base-4:-base+1]==[3,2,14,16,1],Q[-60:]
def split(row):
 caps=[];runs=[];at=0
 for i in cuts:
  x=row[i];a=i;b=i
  while a>0 and row[a-1]==x:a-=1
  while b<len(row) and row[b]==x:b+=1
  assert a>=at and a<=i<b
  caps.append(row[at:a]);runs.append((x,i-a,b-i));at=b
 caps.append(row[at:]);return caps,runs
S=[split(row) for row in rows]
out=[]
def add(x=""):out.append(x)
add("import NeutralSingletonRelay")
add("namespace Fusion196.ShortNeutralP53Relay")
add("open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily")
add("open Fusion196.MultiwallRecharge (Phase repSum)")
add("open Fusion196.MultiwallCutMacro")
add("open Fusion196.SingletonRelay (repJoin)")
add("set_option autoImplicit false")
add("set_option warningAsError true")
add("set_option maxRecDepth 100000")
add("set_option maxHeartbeats 0")
add("def phases : List Phase := [")
for p,c,ps,g in zip(rows,centers,codes,clocks):
 add('⟨"'+encode(p)+'",'+center(c)+',"'+encode(ps)+'",'+str(g)+'⟩'+("," if p!=rows[-1] else ""))
add("]")
add('def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩')
add("def cuts : List Nat := "+lit(cuts))
params=["u","v","a","b"]
add("def param (u v a b i:Nat):Nat:="+''.join("if i="+str(j)+" then "+v+" else " for j,v in zip(cuts,params))+"0")
add("def row (t u v a b:Nat):Word:=word (phase t) (param u v a b) cuts")
for t in range(4):
 add("theorem valid"+str(t)+" : Valid (phase "+str(t)+") (phase "+str(t+1)+") cuts:=by decide +kernel")
 add("theorem step"+str(t)+" (u v a b:Nat):CompleteStep (row "+str(t)+" u v a b) (row "+str(t+1)+" u v a b):=step_of_valid _ _ _ _ valid"+str(t))
for t,(caps,runs) in enumerate(S):
 names=["C"+str(t)+"_"+str(j) for j in range(5)]
 for name,cap in zip(names,caps):add("def "+name+":List Nat:="+lit(cap))
 target=[]
 for name,var,(x,l,r) in zip(names,params,runs):
  target += [name,"List.replicate ("+var+"+"+str(l+r)+") "+str(x)]
 target+=[names[-1]]
 add("theorem shape"+str(t)+" (u v a b:Nat):")
 add("    row "+str(t)+" u v a b=⟨"+"++".join(target)+","+center(centers[t])+"⟩:=by")
 # Explicit original stretch segments, keeping identical stock repetitions so
 # the already checked repJoin/repSum proof works for all four parameters.
 first=names[0]+"++List.replicate "+str(runs[0][1])+" "+str(runs[0][0])
 segs=[]
 for j in range(1,4):
  x0,l0,r0=runs[j-1];x,l,r=runs[j]
  segs.append("List.replicate "+str(r0)+" "+str(x0)+"++"+names[j]+"++List.replicate "+str(l)+" "+str(x))
 x,l,r=runs[-1]
 last="List.replicate "+str(r)+" "+str(x)+"++"+names[-1]
 expr="("+last+")"
 for j in range(3,-1,-1):
  x,l,r=runs[j];pre=first if j==0 else segs[j-1]
  expr="(("+pre+")++List.replicate "+params[j]+" "+str(x)+"++"+expr+")"
 add("  change (⟨"+expr+","+center(centers[t])+"⟩:Word)=_")
 add("  simp only [List.append_assoc,repJoin,←repSum]")
 terms=[]
 for var,(x,l,r) in zip(params,runs):
  terms.append("show "+str(l)+"+"+var+"+"+str(r)+"="+var+"+"+str(l+r)+" by omega")
 add("  rw ["+",".join(terms)+"]")
 x=next(x for x in caps[0] if x>9 and x!=11)
 add("theorem high"+str(t)+" (u v a b:Nat):∃x∈(row "+str(t)+" u v a b).pairs,9<x ∧ x≠11:=by")
 add("  rw [shape"+str(t)+"]")
 add("  exact ⟨"+str(x)+",by simp ["+names[0]+"],by decide,by decide⟩")
for t in range(4):add("#print axioms step"+str(t))
for t in range(5):
 add("#print axioms shape"+str(t))
 add("#print axioms high"+str(t))
add("end Fusion196.ShortNeutralP53Relay")
path=sys.argv[2] if len(sys.argv)>2 else "ShortNeutralP53Relay.lean"
open(path,"w").write("\n".join(out)+"\n")
print("generated",path,"cuts",cuts,"clocks",clocks,"centers",centers)
for t,(caps,runs) in enumerate(S):
 print("phase",t,"stock(q,left,right)",runs,"cap lengths",list(map(len,caps)),"last two caps",caps[-2:])
print("All four cut loops verified in base original arithmetic, emitted Lean Valid checks serve all-parameter proof. No recurrence claim.")
