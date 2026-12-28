from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'source/P196/W20ScalarT240';OUT.mkdir(parents=True,exist_ok=True)
prior=ROOT.parent/'checkpoint259/source/P196/W20ScalarT240'
old=(prior/'Terminal9FourFourteenSmallAlgebra.lean').read_text()
defs=old[old.index('def row10'):old.index('def FourteenGate')].replace('[5,12,14,14,p.val]','[5,12,14,11,p.val]')
head='''import P196.W20ScalarT240.Terminal9FourFourteenSmallAlgebra

namespace W20ScalarT240.Terminal9FourElevenProfile
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''
gate='''def ElevenResult (p a : Nat) : Prop :=
  (p=4 ∧ a=0) ∨ ((p=7 ∨ p=8) ∧ a=1)

def ElevenGate (p : Fin 19) (a b c d e f g h i : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row11 p a b) 3 c.val=0 →
  Terminal9FourNineSmall.highTwo (row13 p a b c d) 2 e.val=0 →
  Terminal9FourNineSmall.highTwo (row15 p a b c d e f) 2 g.val=1 →
  Terminal9FourFourteenSmall.Selection ((row17 p a b c d e f g h).getD 1 0)
    (((row17 p a b c d e f g h).getD 2 0+i.val)/10) → ElevenResult p.val a.val

noncomputable instance (p : Fin 19) (a b c d e f g h i : Fin 2) :
    Decidable (ElevenGate p a b c d e f g h i) := by
  unfold ElevenGate ElevenResult Terminal9FourFourteenSmall.Selection
  infer_instance

'''
values=(4,5,6,7,8,12,13)
cases='\n'.join(f'theorem at_{p} : ∀ a b c d e f g h i : Fin 2, ElevenGate {p} a b c d e f g h i := by decide +kernel' for p in values)+'\n\n'
hp=' ∨ '.join(f'p.val={p}' for p in values)
dispatch=f'''theorem eleven_certificate (p : Fin 19) (a b c d e f g h i : Fin 2)
    (hp : {hp}) : ElevenGate p a b c d e f g h i := by
  rcases hp with '''+' | '.join('hp' for _ in values)+'\n'
for p in values:
    dispatch+=f'''  · have eq : p=({p} : Fin 19) := Fin.ext hp
    subst p
    exact at_{p} a b c d e f g h i
'''
algebra=head+defs+gate+cases+dispatch+'\n'+''.join(f'#print axioms at_{p}\n' for p in values)+'#print axioms eleven_certificate\nend W20ScalarT240.Terminal9FourElevenProfile\n'
(OUT/'Terminal9FourElevenProfileAlgebra.lean').write_text(algebra)

actual=(prior/'Terminal9FourFourteenSmallActual.lean').read_text()
actual=actual.replace('import P196.W20ScalarT240.Terminal9FourFourteenSmallAlgebra','import P196.W20ScalarT240.Terminal9FourElevenProfileAlgebra\nimport P196.W20ScalarT240.Terminal9FourFourteenClosed')
actual=actual.replace('namespace W20ScalarT240.Terminal9FourFourteenSmall','namespace W20ScalarT240.Terminal9FourElevenProfile').replace('end W20ScalarT240.Terminal9FourFourteenSmall','end W20ScalarT240.Terminal9FourElevenProfile')
actual=actual.replace('/-- Conditional actual-row attachment; the separate phase17 supplier must discharge h17. -/','/-- Actual SAME-row result; phase17 Selection is derived internally. -/')
actual=actual.replace('caps_phase9_5121414_small_excluded_of_selection','caps_phase9_5121411_selected_fifth_profile')
actual=actual.replace('(hp : p=8 ∨ p=9 ∨ p=10)','(hp : p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=12 ∨ p=13)')
actual=actual.replace('[5,12,14,14,p]','[5,12,14,11,p]')
old_target='''    (h17 : Selection ((rows.getD (base+17) []).getD 1 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 2)) : False := by'''
new_target='''    : ElevenResult p (highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5) := by'''
assert old_target in actual
actual=actual.replace(old_target,new_target)
actual=actual.replace('obtain ⟨_n6,_cut11,cut13,cut15,_rest⟩ :=','obtain ⟨_n6,_cut11,cut13,cut15,_q12,_q13,_q14,_q15,_q16,q17head⟩ :=')
needle='  let P : Fin 19 := ⟨p,by omega⟩'
actual=actual.replace(needle,'''  have h17 := Terminal9FourFourteenClosed.caps_phase17_selection_of_head
    width rows hc base hb (by omega) q17head
'''+needle)
actual=actual.replace('have selected : Selection','have selected : Terminal9FourFourteenSmall.Selection')
actual=actual.replace('  exact fourteen_certificate P a b c d e f g h i hp gate11 gate13 gate15 selected','''  have result := eleven_certificate P a b c d e f g h i hp gate11 gate13 gate15 selected
  change ElevenResult p a.val at result
  simpa only [aa] using result''')
(OUT/'Terminal9FourElevenProfileActual.lean').write_text(actual)
for name in ('Terminal9FourElevenProfileAlgebra','Terminal9FourElevenProfileActual'):
    p=OUT/(name+'.lean');b=p.read_bytes()
    print(json.dumps({'module':name,'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
