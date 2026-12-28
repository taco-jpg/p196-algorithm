import P196.W20ScalarT240.Terminal5ThreeFourSixFifthGate

namespace W20ScalarT240.Terminal5ThreeTwoFifthSixNine
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeFourSixFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

theorem six_nine_fifth_certificate :
    ∀ z : Fin 19, (z.val=6 ∨ z.val=9) →
    ∀ a b c e f g h : Fin 2,
      (row11 2 z.val a b c e f g).getD 1 0 ≤ 18 ∧
      (headDigit (row11 2 z.val a b c e f g)=1 →
        (row11 2 z.val a b c e f g).take 2=
          [1,(row11 2 z.val a b c e f g).getD 1 0]) ∧
      (headDigit (row6 2 z.val a)=15 →
        headDigit (row7 2 z.val a b)=10 →
        headDigit (row8 2 z.val a b c)=1 →
        headDigit (row9 2 z.val a b c e)=5 →
        headDigit (row10 2 z.val a b c e f)=11 →
        headDigit (row11 2 z.val a b c e f g)=1 →
        compatible (row11 2 z.val a b c e f g) h →
        ((row11 2 z.val a b c e f g).getD 1 0=2 →
          10≤(row11 2 z.val a b c e f g).getD 2 0) →
        ((row11 2 z.val a b c e f g).getD 1 0=2 →
          (row11 2 z.val a b c e f g).getD 2 0=10 →
          cut3 (row11 2 z.val a b c e f g) h=1) → False) := by
  decide

#print axioms six_nine_fifth_certificate

/-- A relaxed scalar counterexample, not an actual cap witness. -/
theorem seven_relaxed_counterexample :
    row6 2 7 1=[15,0,7,4,15] ∧
    row7 2 7 1 0=[10,6,7,11,10] ∧
    row8 2 7 1 0 0=[1,13,15,3,1] ∧
    row9 2 7 1 0 0 0=[5,10,9,4] ∧
    row10 2 7 1 0 0 0 0=[11,0,9,9] ∧
    row11 2 7 1 0 0 0 0 1=[1,2,10,9] ∧
    compatible (row11 2 7 1 0 0 0 0 1) 1 ∧
    cut3 (row11 2 7 1 0 0 0 0 1) 1=1 := by
  decide

#print axioms seven_relaxed_counterexample
end W20ScalarT240.Terminal5ThreeTwoFifthSixNine
