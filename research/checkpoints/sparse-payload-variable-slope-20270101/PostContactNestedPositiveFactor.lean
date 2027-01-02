import P196.Foundations.LychrelDigitSums

/-! Uncompiled Lean 4.19 draft. Arithmetic and concrete original-step
    example only; not the parametric digit bridge or existence. -/
namespace PostContactNestedPositiveFactor

theorem scalarResidue (K P r S : Nat)
    (hp : P % 9 = 1) (hr : (r + 1) % 9 = K % 9)
    (hS : S + r = P) : (K + S) % 9 = 2 := by
  omega

theorem scalarPalResidue (K P r : Nat)
    (hp : P % 9 = 1) (hr : (r + 1) % 9 = K % 9)
    (hpal : K + r = P) : K % 9 = 1 := by
  omega

theorem concreteNestedStep :
    Lychrel196.step 19981998 = 109900989 := by
  decide

theorem concreteNestedNonpal :
    ¬ Lychrel196.Palindrome 19981998 := by
  decide

end PostContactNestedPositiveFactor
