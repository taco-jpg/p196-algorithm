from pathlib import Path
root=Path(__file__).resolve().parent
out=root/'source/P196/W20ScalarT240'
cases={12:[0,1,5],14:[1,2,3,5,6,7,8]}
s='''import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra

namespace W20ScalarT240.Terminal5TwelveFourteenSmall
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Cases (n m : Nat) : Prop :=
  (n=12 ∧ (m=0 ∨ m=1 ∨ m=5)) ∨
  (n=14 ∧ (m=1 ∨ m=2 ∨ m=3 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8))

def ImageGate (n m : Fin 19) (a b c d e : Fin 2) : Prop :=
  (n.val+(m.val+a.val)/10)/10=1 →
  ((row6 n m a).getD 4 0+((row6 n m a).getD 5 0+b.val)/10)/10=0 →
  ((row7 n m a b).getD 4 0+((row7 n m a b).getD 5 0+c.val)/10)/10=1 →
  ((row9 n m a b c d).getD 3 0+((row9 n m a b c d).getD 4 0+e.val)/10)/10=1 →
  (row9 n m a b c d).take 4=[5,12,14,13]
noncomputable instance (n m : Fin 19) (a b c d e : Fin 2) :
    Decidable (ImageGate n m a b c d e) := by
  unfold ImageGate
  infer_instance

'''
for n,ms in cases.items():
 for m in ms:s+=f'theorem image_{n}_{m} : ∀ a b c d e : Fin 2, ImageGate {n} {m} a b c d e := by decide\n'
s+='''
theorem image_certificate (n m : Fin 19) (a b c d e : Fin 2)
    (hcase : Cases n.val m.val) : ImageGate n m a b c d e := by
  rcases hcase with ⟨hn,hm⟩ | ⟨hn,hm⟩
'''
for n,ms in cases.items():
 s+=f'''  · have eqn : n=({n} : Fin 19) := Fin.ext hn
    subst n
    rcases hm with '''+' | '.join('h' for m in ms)+'\n'
 for m in ms:s+=f'''    · have eqm : m=({m} : Fin 19) := Fin.ext h
      subst m
      exact image_{n}_{m} a b c d e
'''
for n,ms in cases.items():
 for m in ms:s+=f'\n#print axioms image_{n}_{m}'
s+='\n#print axioms image_certificate\nend W20ScalarT240.Terminal5TwelveFourteenSmall\n'
(out/'Terminal5TwelveFourteenSmallAlgebra.lean').write_text(s)
old=(root.parent/'checkpoint257/source/P196/W20ScalarT240/Terminal5ThirteenSmallSixthActual.lean').read_text()
s=old.replace('Terminal5ThirteenSmallSixth','Terminal5TwelveFourteenSmall')
s=s.replace('Terminal9FourNineSmallActual','Terminal9FourThirteenActual')
s=s.replace('caps_phase5_7103913_small_sixth_excluded','caps_phase5_71039_twelve_fourteen_small_excluded')
s=s.replace('(m : Nat) (hm : m=2 ∨ m=3 ∨ m=7)','(n m : Nat) (hcase : Cases n m)')
s=s.replace('[7,10,3,9,13,m]','[7,10,3,9,n,m]').replace('let N : Fin 19 := 13','let N : Fin 19 := ⟨n,by rcases hcase with h | h <;> omega⟩')
s=s.replace('let M : Fin 19 := ⟨m,by omega⟩','let M : Fin 19 := ⟨m,by rcases hcase with h | h <;> omega⟩')
s=s.replace('getD 4 0=13 := by','getD 4 0=n := by')
a=s.index('  have bridge :=');s=s[:a]+'''  have image := image_certificate N M a b c d e hcase gate5 gate6 gate7 gate9
  have q94 : (rows.getD (base+9) []).take 4=[5,12,14,13] := by
    have h := congrArg (fun q : List Nat => q.take 4) q9
    simpa only [List.take_take] using h.trans image
  exact Terminal9FourThirteen.caps_phase9_5121413_excluded width rows hc base hb hw4 q94

theorem caps_phase5_7103912_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,12,m]) :
    m=2 ∨ m=3 ∨ m=4 ∨ (6≤m ∧ m≤9) := by
  have upper := (Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw 12 m hentry).2.2.2.1 rfl
  by_contra h
  have hm : m=0 ∨ m=1 ∨ m=5 := by omega
  exact caps_phase5_71039_twelve_fourteen_small_excluded
    width rows hc base hb hw 12 m (Or.inl ⟨rfl,hm⟩) hentry

theorem caps_phase5_7103914_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,14,m]) :
    m=0 ∨ m=4 ∨ (9≤m ∧ m≤14) := by
  have upper := (Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw 14 m hentry).2.2.2.2.2 rfl
  by_contra h
  have hm : m=1 ∨ m=2 ∨ m=3 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  exact caps_phase5_71039_twelve_fourteen_small_excluded
    width rows hc base hb hw 14 m (Or.inr ⟨rfl,hm⟩) hentry

#print axioms caps_phase5_71039_twelve_fourteen_small_excluded
#print axioms caps_phase5_7103912_sixth_profile
#print axioms caps_phase5_7103914_sixth_profile
end W20ScalarT240.Terminal5TwelveFourteenSmall
'''
(out/'Terminal5TwelveFourteenSmallActual.lean').write_text(s)
print('Saved finite images and actual consumers for fifth12/14.')
