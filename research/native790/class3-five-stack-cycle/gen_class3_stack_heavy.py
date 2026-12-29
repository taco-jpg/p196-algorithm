exec(open('gen_class3_stack_cycle.py').read().split('data=')[0])
header='''open Fusion196.Class3BackCriterion (g)
open Fusion196.Class3StackData
open Fusion196.ColumnBoundaryStackCycle
open Fusion196.ColumnBoundaryStackCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
'''
mods=Path('t14g6_stack3_modules.txt').read_text().splitlines()
for k,certs in enumerate(allcerts,1):
 groups=[];cur=[];weight=0
 for c in certs:
  wt=sum(map(len,c[1]))+sum(map(len,c[2]))
  if cur and (weight+wt>80 or len(cur)>=8):groups.append(cur);cur=[];weight=0
  cur.append(c);weight+=wt
 if cur:groups.append(cur)
 for gi,group in enumerate(groups):
  mod=f'Class3Stack{k}Group{gi}'
  if Path(mod+'.olean').exists() or len(group)!=1 or sum(map(len,group[0][1]))+sum(map(len,group[0][2]))<=80:continue
  a,X,B=group[0];dm=mod+'Data';newmods=[dm]
  s=f'import Class3StackData\nnamespace Fusion196.{dm}\n'+header
  s+=f'def anch : Tuple := {lean(a)}\n'
  for l,(f,b) in enumerate(zip(X,B)):s+=f'def f{l} : Domain := {lean(f)}\ndef b{l} : Domain := {lean(b)}\n'
  fl='['+','.join(f'f{l}' for l in range(15))+']';bl='['+','.join(f'b{l}' for l in range(15))+']'
  s+=f'def cert : AnchorCert := ⟨anch,{fl},{bl}⟩\nend Fusion196.{dm}\n';Path(dm+'.lean').write_text(s)
  gm=[]
  for l in range(0,15,3):
   name=mod+f'Edge{l}';newmods.append(name);gm.append(name)
   s=f'import {dm}\nnamespace Fusion196.{name}\n'+header+f'open Fusion196.{dm}\n'
   for r in range(l,min(l+3,14)):
    j=(13+r)%14;jn=(j+1)%14
    s+=f'theorem edge{r} : ((forwardLocal (g ⟨{j},by decide⟩) (sig3 ⟨{j},by decide⟩) (extendDomain (table{k-1} ⟨{jn},by decide⟩)) f{r}==f{r+1}) && (f{r}.filter (fun u=>(stackNext (g ⟨{j},by decide⟩) (sig3 ⟨{j},by decide⟩) u).any b{r+1}.contains)==b{r}))=true := by decide +kernel\n#print axioms edge{r}\n'
   if l<=14<l+3:
    s+=f'theorem root : (f14.filter (fun v=>v==anch)==b14)=true := by decide +kernel\n#print axioms root\n'
    s+=f'theorem bound : (List.finRange 14).all (fun i=>cert.bw[slot i]!.all (table{k} i).contains)=true := by decide +kernel\n#print axioms bound\n'
   s+=f'end Fusion196.{name}\n';Path(name+'.lean').write_text(s)
  s=''.join(f'import {m}\n' for m in gm)+f'namespace Fusion196.{mod}\n'+header+f'open Fusion196.{dm}\n'
  s+=f'theorem trace : checkTrace g sig3 (fun j=>extendDomain (table{k-1} j)) anchor13 anch {fl} {bl}=true := by\n'
  for r in range(14):s+=f'  refine Bool.and_eq_true_iff.mpr ⟨{mod}Edge{r//3*3}.edge{r},?_⟩\n'
  s+=f'  exact {mod}Edge12.root\n'
  s+=f'def certs : List AnchorCert := [cert]\ntheorem one : checkAnchor g sig3 (fun j=>extendDomain (table{k-1} j)) table{k} cert=true := by\n  unfold checkAnchor\n  refine Bool.and_eq_true_iff.mpr ⟨?_,{mod}Edge12.bound⟩\n  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,rfl⟩,trace⟩\n'
  s+=f'theorem check : certs.all (checkAnchor g sig3 (fun j=>extendDomain (table{k-1} j)) table{k})=true := by\n  change (checkAnchor g sig3 (fun j=>extendDomain (table{k-1} j)) table{k} cert && true)=true\n  simp only [one,Bool.and_self]\n#print axioms trace\n#print axioms one\n#print axioms check\nend Fusion196.{mod}\n'
  Path(mod+'.lean').write_text(s)
  idx=mods.index(mod);mods[idx:idx]=newmods
  print('split',mod)
Path('t14g6_stack3_modules.txt').write_text('\n'.join(mods)+'\n')
