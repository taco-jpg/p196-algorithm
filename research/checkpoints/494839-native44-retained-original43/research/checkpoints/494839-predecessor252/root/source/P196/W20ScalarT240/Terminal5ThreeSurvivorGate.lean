import P196.W20ScalarT240.Terminal5ThreeFourSixFifthGate

namespace W20ScalarT240.Terminal5ThreeSurvivor
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeFourSixFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

def survivor (d z : Nat) : Prop := (d=2 ∧ (z=7 ∨ z=8)) ∨ (d=6 ∧ z=14)
instance survivorDecidable (d z : Nat) : Decidable (survivor d z) := by
  unfold survivor
  infer_instance

theorem survivor_fifth_certificate :
    ∀ d : Fin 7, ∀ z : Fin 19, survivor d.val z.val →
    ∀ a b c e f g h : Fin 2,
      (row11 d.val z.val a b c e f g).getD 1 0 ≤ 18 ∧
      (headDigit (row11 d.val z.val a b c e f g)=1 →
        (row11 d.val z.val a b c e f g).take 2=
          [1,(row11 d.val z.val a b c e f g).getD 1 0]) ∧
      (headDigit (row6 d.val z.val a)=15 →
        headDigit (row7 d.val z.val a b)=10 →
        headDigit (row8 d.val z.val a b c)=1 →
        headDigit (row9 d.val z.val a b c e)=5 →
        headDigit (row10 d.val z.val a b c e f)=11 →
        headDigit (row11 d.val z.val a b c e f g)=1 →
        compatible (row11 d.val z.val a b c e f g) h →
        ((row11 d.val z.val a b c e f g).getD 1 0=2 →
          10≤(row11 d.val z.val a b c e f g).getD 2 0) →
        ((row11 d.val z.val a b c e f g).getD 1 0=2 →
          (row11 d.val z.val a b c e f g).getD 2 0=10 →
          cut3 (row11 d.val z.val a b c e f g) h=1) →
        a.val=(if d.val=2 then 1 else 0) ∧
        c.val=(if z.val=7 then 0 else 1) ∧ f.val=0 ∧ g.val=1 ∧ h.val=1 ∧
        row10 d.val z.val a b c e f=[11,0,9,9] ∧
        row11 d.val z.val a b c e f g=[1,2,10,9]) := by
  decide

#print axioms survivor_fifth_certificate
end W20ScalarT240.Terminal5ThreeSurvivor
