import Lean

/-! Exact finite scalar lemma for the three nongrowing steps in the original
high-tail contradiction. Each boundary bit remains an input. The physical
consumer must derive these bits from its SAME complete carry maps. -/
namespace Actual196OriginalHighTailScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rightTail (a b ry rz rw : Nat) : Nat × Nat × Nat :=
  let yr22 := (b+ry)/10
  let z21 := (a+1)%10+(a+yr22)%10
  let z22 := (b+1)%10+(b+ry)%10
  let zr22 := (z22+rz)/10
  let zr21 := (z21+zr22)/10
  let w20 := 5+zr21
  let w21 := (z21+1)%10+(z21+zr22)%10
  let w22 := (z22+(z21+1)/10)%10+(z22+rz)%10
  let wr22 := (w22+rw)/10
  let wr21 := (w21+wr22)/10
  let u20 := 2*w20+1+wr21
  let u21 := w21%10+(w21+wr22)%10
  let u22 := (w22+w21/10)%10+(w22+rw)%10
  (u20,u21,u22)

private theorem bounded_table :
    ∀ (a : Fin 4) (b : Fin 19) (ry rz rw : Fin 2),
      (a.val+12=14 → 7≤b.val) →
      let p := rightTail (a.val+12) b.val ry.val rz.val rw.val
    p.1=12 ∨ p.1=13 ∨ p.1=11 ∧ p.2.1=18 ∧ p.2.2=18 := by
  decide +kernel

theorem three_nongrowing_right_restriction
    (a b ry rz rw : Nat) (haLo : 12≤a) (haHi : a≤15) (hb : b≤18)
    (hry : ry≤1) (hrz : rz≤1) (hrw : rw≤1)
    (hcorner : a=14 → 7≤b) :
    let p := rightTail a b ry rz rw
    p.1=12 ∨ p.1=13 ∨ p.1=11 ∧ p.2.1=18 ∧ p.2.2=18 := by
  have ha : a-12+12=a := by omega
  have h := bounded_table
    (⟨a-12,by omega⟩ : Fin 4) (⟨b,by omega⟩ : Fin 19)
    (⟨ry,by omega⟩ : Fin 2) (⟨rz,by omega⟩ : Fin 2)
    (⟨rw,by omega⟩ : Fin 2)
  change (a-12+12=14 → 7≤b) →
    (let p := rightTail (a-12+12) b ry rz rw
     p.1=12 ∨ p.1=13 ∨ p.1=11 ∧ p.2.1=18 ∧ p.2.2=18) at h
  rw [ha] at h
  exact h hcorner

#print axioms Actual196OriginalHighTailScalar.three_nongrowing_right_restriction

end Actual196OriginalHighTailScalar
