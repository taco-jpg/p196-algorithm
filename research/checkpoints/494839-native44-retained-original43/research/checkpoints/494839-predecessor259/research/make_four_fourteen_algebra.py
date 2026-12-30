from pathlib import Path
root=Path(__file__).resolve().parent
out=root/'source/P196/W20ScalarT240';out.mkdir(parents=True,exist_ok=True)
s='''import P196.W20ScalarT240.Terminal9FourNineSmallAlgebra

namespace W20ScalarT240.Terminal9FourFourteenSmall
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The carry projection required from the separate actual phase17 supplier. -/
def Selection (k c : Nat) : Prop :=
  (k=0 ∧ c=1) ∨ (k=2 ∧ c=1) ∨ (k=5 ∧ c=0) ∨ (k=7 ∧ c=0)

'''
bits='abcdefgh'
for j,t in enumerate(range(9,17)):
 args=' '.join(bits[:j+1]);r=5 if t<12 else 4 if t<16 else 3
 prev='[5,12,14,14,p.val]' if j==0 else f'(row{t} p '+ ' '.join(bits[:j])+')'
 s+=f'def row{t+1} (p : Fin 19) ({args} : Fin 2) : List Nat :=\n  (step {t} {prev} {bits[j]}.val).take {r}\n'
s+='''
def FourteenGate (p : Fin 19) (a b c d e f g h i : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row11 p a b) 3 c.val=0 →
  Terminal9FourNineSmall.highTwo (row13 p a b c d) 2 e.val=0 →
  Terminal9FourNineSmall.highTwo (row15 p a b c d e f) 2 g.val=1 →
  Selection ((row17 p a b c d e f g h).getD 1 0)
    (((row17 p a b c d e f g h).getD 2 0+i.val)/10) → False
noncomputable instance (p : Fin 19) (a b c d e f g h i : Fin 2) :
    Decidable (FourteenGate p a b c d e f g h i) := by
  unfold FourteenGate Selection
  infer_instance

'''
for p in [8,9,10]:s+=f'theorem at_{p} : ∀ a b c d e f g h i : Fin 2, FourteenGate {p} a b c d e f g h i := by decide\n'
s+='''
theorem fourteen_certificate (p : Fin 19) (a b c d e f g h i : Fin 2)
    (hp : p.val=8 ∨ p.val=9 ∨ p.val=10) : FourteenGate p a b c d e f g h i := by
  rcases hp with hp | hp | hp
'''
for p in [8,9,10]:s+=f'''  · have eq : p=({p} : Fin 19) := Fin.ext hp
    subst p
    exact at_{p} a b c d e f g h i
'''
for p in [8,9,10]:s+=f'\n#print axioms at_{p}'
s+='\n#print axioms fourteen_certificate\nend W20ScalarT240.Terminal9FourFourteenSmall\n'
p=out/'Terminal9FourFourteenSmallAlgebra.lean';p.write_text(s);print(p)
