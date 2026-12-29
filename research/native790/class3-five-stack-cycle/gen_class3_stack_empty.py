exec(open('gen_class3_stack_cycle.py').read().split('data=')[0])
header='''open Fusion196.Class3BackCriterion (g)
open Fusion196.Class3StackData
open Fusion196.ColumnBoundaryStackCycle
open Fusion196.ColumnBoundaryStackCertificate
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
mods=Path('t14g6_stack3_modules.txt').read_text().splitlines()
idx=mods.index('Class3Stack5Group4')
mods.insert(idx,'ColumnBoundaryStackEmptyTrace')
for gi,group in enumerate(groups):
 mod=f'Class3Stack5Group{gi}'
 if Path(mod+'.olean').exists():continue
 s=f'import Class3StackData\nimport ColumnBoundaryStackEmptyTrace\nnamespace Fusion196.{mod}\n'+header
 for l,(a,X,B) in enumerate(group):
  s+=f'def c{l} : AnchorCert := ⟨{lean(a)},{lean(X)},{lean(B)}⟩\n'
  s+=f'theorem one{l} : emptyAnchor g sig3 table4 c{l}=true := by decide +kernel\n#print axioms one{l}\n'
 s+='def certs : List AnchorCert := ['+','.join(f'c{i}' for i in range(len(group)))+']\n'
 s+='theorem check : certs.all (checkAnchor g sig3 (fun j=>extendDomain (table4 j)) table5)=true := by\n  apply empty_all_sound\n  simp only [certs,List.all_cons,List.all_nil,'+','.join(f'one{i}' for i in range(len(group)))+',Bool.and_self]\n'
 s+=f'#print axioms check\nend Fusion196.{mod}\n';Path(mod+'.lean').write_text(s)
Path('t14g6_stack3_modules.txt').write_text('\n'.join(mods)+'\n')
