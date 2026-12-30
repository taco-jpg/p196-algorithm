import sys
sys.argv=['x','6']
exec(open('class16_mdd_diag.py').read().split('try:')[0])
from pathlib import Path
def lit_sig(s):return '⟨%d,%d,%s,%s⟩'%(s[0],s[1],str(bool(s[2]&1)).lower(),str(bool(s[2]&2)).lower())
cases={0:(2,3),2:(13,12),3:(13,5),6:(13,6),7:(13,5),8:(2,3)}
mods=[]
for i,(j,k) in cases.items():
 ss=[labels[t] for t in seeds[i]]
 D=[None]*k+[list(range(19))]
 for r in reversed(range(k)):
  t=(j+r)%14
  D[r]=[a for a in range(19) if any(advance(w[t],ss[t],a,v)[2] for v in D[r+1])]
 assert not D[0]
 m=f'Class16Support{i}';mods.append(m)
 s=f'''import Class16SeedValidation
import ColumnBoundarySupportChain
namespace Fusion196.{m}
open Fusion196.Class16BackCriterion (g)
open Fusion196.Class16BackInitialData (s4)
open Fusion196.ColumnBoundarySignature (Sig)
open Fusion196.ColumnBoundaryRing (Boundary Col Live step)
open Fusion196.ColumnBoundarySupportChain
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096

def sigList : List Sig := ['''+','.join(map(lit_sig,ss))+''']
def sig : Boundary 14 := fun j=>(sigList[j.val]?).getD ⟨0,0,false,false⟩
theorem sig_exact : s4 '''+str(i)+''' = sig := by
  have h : ∀ j : Fin 14,s4 '''+str(i)+''' j=sig j := by decide +kernel
  exact funext h
'''
 s+=f'def chain : List (List Nat) := {D}\n'
 s+=f'theorem checked : checkChain g sig ⟨{j},by decide⟩ chain=true := by decide +kernel\n'
 s+=f'theorem no_step : ∀ a : Col 14,¬Live (step g (s4 {i}) a) := by\n  rw [sig_exact]\n  exact empty_chain_no_step g sig ⟨{j},by decide⟩ chain rfl checked\n'
 s+='#print axioms sig_exact\n#print axioms checked\n#print axioms no_step\n'+f'end Fusion196.{m}\n'
 Path(m+'.lean').write_text(s)
Path('t14g6_class16_support_modules.txt').write_text('\n'.join(mods)+'\n')
