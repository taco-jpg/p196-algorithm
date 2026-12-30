from pathlib import Path
root=Path(__file__).resolve().parent
old=(root.parent/'checkpoint257/source/P196/W20ScalarT240/Terminal9FourNineSmallActual.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('theorem caps_phase9_512149_small_fifth_excluded')]
s='''import P196.W20ScalarT240.Terminal9FourFourteenSmallAlgebra
import P196.W20ScalarT240.Terminal9TwelveThirdProfile

namespace W20ScalarT240.Terminal9FourFourteenSmall
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

'''+helpers+'''
/-- Conditional actual-row attachment; the separate phase17 supplier must discharge h17. -/
theorem caps_phase9_5121414_small_excluded_of_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=8 ∨ p=9 ∨ p=10)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,14,p])
    (h17 : Selection ((rows.getD (base+17) []).getD 1 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 2)) : False := by
'''
s+=old[old.index('  have hw3'):old.index('  let P')]
s+='  let P : Fin 19 := ⟨p,by omega⟩\n'
bits='abcdefgh'
for j,t in enumerate(range(9,17)):
 k=5 if t<=12 else 4;r=5 if t<12 else 4 if t<16 else 3
 v=bits[j];args='P '+' '.join(bits[:j+1]);prev='hentry' if j==0 else f'q{t}'
 s+=f'''  obtain ⟨{v},{v}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) {'hw' if k==5 else 'hw4'} {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {v}.val).take {r} at e{t}
    simpa only [{prev},row{t+1}] using e{t}
'''
s+='''  obtain ⟨i,ia,_e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 3 (by decide) hw3 3 (by decide)
'''
for t,k,j,v,q in [(11,5,3,'c','row11 P a b'),(13,4,2,'e','row13 P a b c d'),(15,4,2,'g','row15 P a b c d e f')]:
 for off in (0,1):
  x=j+off
  s+=f'''  have val{t}_{off} : (rows.getD (base+{t}) []).getD {x} 0=({q}).getD {x} 0 := by
    have h := congrArg (fun q : List Nat => q.getD {x} 0) q{t}
    dsimp only at h
    rw [take_getD _ {k} {x} (by decide)] at h
    exact h
'''
 s+=f'''  have len{t} := (caps_head_data width rows hc (base+{t}) (by omega)).source_length
  have {v}cut : highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {k}={v}.val := {v}a.symm
  have gate{t} := two_cuts (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {j} {v}.val {1 if t==15 else 0}
    (by rw [len{t}]; omega) {v}cut cut{t}
  rw [val{t}_0,val{t}_1] at gate{t}
'''
for j in (1,2):
 s+=f'''  have val17_{j} : (rows.getD (base+17) []).getD {j} 0=(row17 P a b c d e f g h).getD {j} 0 := by
    have hq := congrArg (fun q : List Nat => q.getD {j} 0) q17
    dsimp only at hq
    rw [take_getD _ 3 {j} (by decide)] at hq
    exact hq
'''
s+='''  have len17 := (caps_head_data width rows hc (base+17) (by omega)).source_length
  have icut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=i.val := ia.symm
  have carry17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 2
    (by rw [len17]; omega)
  rw [icut,val17_2] at carry17
  have selected : Selection ((row17 P a b c d e f g h).getD 1 0)
      (((row17 P a b c d e f g h).getD 2 0+i.val)/10) := by
    rw [←val17_1,←carry17]
    exact h17
  exact fourteen_certificate P a b c d e f g h i hp gate11 gate13 gate15 selected

#print axioms caps_phase9_5121414_small_excluded_of_selection
end W20ScalarT240.Terminal9FourFourteenSmall
'''
p=root/'source/P196/W20ScalarT240/Terminal9FourFourteenSmallActual.lean';p.write_text(s);print(p)
