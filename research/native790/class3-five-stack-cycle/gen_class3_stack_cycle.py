exec(open('class3_pair_cycle_diag.py').read().split('for i in [3,11')[0])
from pathlib import Path
from functools import lru_cache
ss=[(a,b,sum(1<<v for v in c)) for a,b,c in [sig(g,paths[3][j],paths[3][j+1]) for j,g in enumerate(w)]]
def exact_next(g,s,a):
 f,z,m=s
 vals=[(a+f)%10+((a+b)%10 if g==0 else (z+(a+b)//10)%10) for b in (0,1)]
 return [v for v in vals if v<=18 and advance(g,s,a,v)[2]]
@lru_cache(None)
def nxt(j,abc):
 g=w[j];s=ss[j]
 def rec(s,abc):
  if not abc:return [()]
  return [(v,)+tail for v in exact_next(g,s,abc[0]) for tail in rec(advance(g,s,abc[0],v),abc[1:])]
 return rec(s,abc)
def unique(A):
 seen=set();r=[]
 for a in reversed(A):
  if a not in seen:r.append(a);seen.add(a)
 return list(reversed(r))
S=[[()] for j in range(14)];j0=13;tables=[S];allcerts=[]
for k in range(1,6):
 D=[[a+(b,) for a in S[j] for b in range(19)] for j in range(14)]
 certs=[];U=[set() for j in range(14)]
 for a in D[j0]:
  X=[[a]]
  for step in range(14):
   j=(j0+step)%14
   X.append(unique([v for u in X[-1] for v in nxt(j,u) if v in D[(j+1)%14]]))
  B=[None]*15;B[14]=[v for v in X[14] if v==a]
  for step in reversed(range(14)):
   j=(j0+step)%14
   B[step]=[u for u in X[step] if any(v in B[step+1] for v in nxt(j,u))]
  for step in range(14):U[(j0+step)%14].update(B[step])
  certs.append((a,X,B))
 S=[sorted(z) for z in U];tables.append(S);allcerts.append(certs)
 print(k,'anchors',len(certs),'closed',sum(bool(B[0]) for a,X,B in certs),'support',list(map(len,S)), 'max weight',max(sum(map(len,X))+sum(map(len,B)) for a,X,B in certs), 'total',sum(sum(map(len,X))+sum(map(len,B)) for a,X,B in certs))
def lit_sig(s):return '⟨%d,%d,%s,%s⟩'%(s[0],s[1],str(bool(s[2]&1)).lower(),str(bool(s[2]&2)).lower())
def lean(x):
 if isinstance(x,(list,tuple)):return '['+','.join(map(lean,x))+']'
 return str(x)
data='''import ColumnBoundaryStackCertificate
namespace Fusion196.Class3StackData
open Fusion196.Class3BackInitialData (s5)
open Fusion196.ColumnBoundarySignature (Sig)
open Fusion196.ColumnBoundaryRing (Boundary)
open Fusion196.ColumnBoundaryStackCycle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
'''
data+='def sigList3 : List Sig := ['+', '.join(map(lit_sig,ss))+']\ndef sig3 : Boundary 14 := fun j=>(sigList3[j.val]?).getD ⟨0,0,false,false⟩\ntheorem sig_exact3 : s5 3=sig3 := by\n  have h : ∀ j : Fin 14,s5 3 j=sig3 j := by decide +kernel\n  exact funext h\n#print axioms sig_exact3\n'
for k,S in enumerate(tables):
 data+=f'def rows{k} : List Domain := {lean(S)}\ndef table{k} : Fin 14→Domain := fun i=>rows{k}[i.val]!\n'
data+='end Fusion196.Class3StackData\n';Path('Class3StackData.lean').write_text(data)
header='''open Fusion196.Class3BackCriterion (g)
open Fusion196.Class3StackData
open Fusion196.ColumnBoundaryStackCycle
open Fusion196.ColumnBoundaryStackCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
'''
mods=['ColumnBoundaryStackCycle','ColumnBoundaryStackCertificate','Class3StackData']
for k,certs in enumerate(allcerts,1):
 groups=[];cur=[];weight=0
 for c in certs:
  wt=sum(map(len,c[1]))+sum(map(len,c[2]))
  if cur and (weight+wt>80 or len(cur)>=8):groups.append(cur);cur=[];weight=0
  cur.append(c);weight+=wt
 if cur:groups.append(cur)
 groupmods=[]
 for gi,group in enumerate(groups):
  mod=f'Class3Stack{k}Group{gi}';mods.append(mod);groupmods.append(mod)
  s=f'import Class3StackData\nnamespace Fusion196.{mod}\n'+header
  s+='def certs : List AnchorCert := ['+',\n'.join(f'⟨{lean(a)},{lean(X)},{lean(B)}⟩' for a,X,B in group)+']\n'
  s+=f'theorem check : certs.all (checkAnchor g sig3 (fun j=>extendDomain (table{k-1} j)) table{k})=true := by decide +kernel\n#print axioms check\n'
  s+=f'end Fusion196.{mod}\n';Path(mod+'.lean').write_text(s)
 mod=f'Class3Stack{k}Cert';mods.append(mod)
 s=''.join(f'import {m}\n' for m in groupmods)+f'namespace Fusion196.{mod}\n'+header
 s+='def certs : List AnchorCert := '+'++'.join(f'{gm}.certs' for gm in groupmods)+'\n'
 s+=f'theorem check : checkLayer g sig3 (fun j=>extendDomain (table{k-1} j)) table{k} certs=true := by\n  apply Bool.and_eq_true_iff.mpr\n  constructor\n  · decide +kernel\n  · simp only [certs,List.all_append,'+','.join(f'{gm}.check' for gm in groupmods)+',Bool.and_self]\n'
 s+=f'theorem bound : ∀ i,∀ t∈cycleSupport g sig3 (fun j=>extendDomain (table{k-1} j)) i,t∈table{k} i := layer_cert_bound _ _ _ _ _ check\n#print axioms check\n#print axioms bound\nend Fusion196.{mod}\n'
 Path(mod+'.lean').write_text(s)
 print('layer',k,'groups',len(groups))
Path('t14g6_stack3_modules.txt').write_text('\n'.join(mods)+'\n')
