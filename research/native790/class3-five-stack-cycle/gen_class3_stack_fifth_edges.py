exec(open('gen_class3_stack_cycle.py').read().split('data=')[0])
header='''open Fusion196.Class3BackCriterion (g)
open Fusion196.Class3StackData
open Fusion196.ColumnBoundaryStackCycle
open Fusion196.ColumnBoundaryStackCertificate
open Fusion196.ColumnBoundaryStackFast
open Fusion196.ColumnBoundaryStackEmptyTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
'''
k=5;certs=allcerts[k-1];groups=[];cur=[];weight=0
for c in certs:
 wt=sum(map(len,c[1]))+sum(map(len,c[2]))
 if cur and (weight+wt>80 or len(cur)>=8):groups.append(cur);cur=[];weight=0
 cur.append(c);weight+=wt
if cur:groups.append(cur)
keys={};order=[]
for gi,group in enumerate(groups):
 if gi<4:continue
 for a,X,B in group:
  for r in range(14):
   key=(r,tuple(X[r]),tuple(X[r+1]))
   if not X[r] and not X[r+1]:continue
   if key not in keys:keys[key]=len(order);order.append(key)
print('fifth nontrivial unique edges',len(order))
newmods=[]
for q in range(0,len(order),3):
 m=f'Class3Stack5Forward{q}';newmods.append(m)
 s=f'import Class3StackData\nimport ColumnBoundaryStackEmptyTrace\nnamespace Fusion196.{m}\n'+header
 for u in range(q,min(q+3,len(order))):
  r,X,Y=order[u];j=(13+r)%14;jn=(j+1)%14
  s+=f'def x{u} : Domain := {lean(X)}\ndef y{u} : Domain := {lean(Y)}\n'
  s+=f'theorem edge{u} : (fastForward (g ⟨{j},by decide⟩) (sig3 ⟨{j},by decide⟩) (table4 ⟨{jn},by decide⟩) x{u}==y{u})=true := by decide +kernel\n#print axioms edge{u}\n'
 s+=f'end Fusion196.{m}\n';Path(m+'.lean').write_text(s)
for gi,group in enumerate(groups):
 if gi<4:continue
 m=f'Class3Stack5Group{gi}'
 deps=sorted({keys[(r,tuple(X[r]),tuple(X[r+1]))]//3*3 for a,X,B in group for r in range(14) if X[r] or X[r+1]})
 s='import Class3StackData\nimport ColumnBoundaryStackEmptyTrace\n'+''.join(f'import Class3Stack5Forward{q}\n' for q in deps)+f'namespace Fusion196.{m}\n'+header
 for l,(a,X,B) in enumerate(group):
  s+=f'def c{l} : AnchorCert := ⟨{lean(a)},{lean(X)},{lean(B)}⟩\n'
  s+=f'theorem trace{l} : emptyTrace g sig3 table4 anchor13 c{l}.a c{l}.fw=true := by\n'
  for r in range(14):
   if X[r] or X[r+1]:
    u=keys[(r,tuple(X[r]),tuple(X[r+1]))];pr=f'Class3Stack5Forward{u//3*3}.edge{u}'
   else:pr='rfl'
   s+=f'  refine Bool.and_eq_true_iff.mpr ⟨{pr},?_⟩\n'
  s+='  decide +kernel\n'
  s+=f'theorem one{l} : emptyAnchor g sig3 table4 c{l}=true := by\n  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,rfl⟩,rfl⟩,trace{l}⟩\n#print axioms trace{l}\n#print axioms one{l}\n'
 s+='def certs : List AnchorCert := ['+','.join(f'c{i}' for i in range(len(group)))+']\n'
 s+='theorem check : certs.all (checkAnchor g sig3 (fun j=>extendDomain (table4 j)) table5)=true := by\n  apply empty_all_sound\n  simp only [certs,List.all_cons,List.all_nil,'+','.join(f'one{i}' for i in range(len(group)))+',Bool.and_self]\n#print axioms check\n'
 s+=f'end Fusion196.{m}\n';Path(m+'.lean').write_text(s)
mods=Path('t14g6_stack3_modules.txt').read_text().splitlines();idx=mods.index('Class3Stack5Group4');mods[idx:idx]=newmods
Path('t14g6_stack3_modules.txt').write_text('\n'.join(mods)+'\n')
repair=newmods+[f'Class3Stack5Group{gi}' for gi in range(4,len(groups))]+['Class3Stack5Cert','Class3StackFiveReduction']
Path('t14g6_stack3_repair5_modules.txt').write_text('\n'.join(repair)+'\n')
