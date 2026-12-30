import P196.Agent104P620Witness.PrefixInverse

/-!
The fixed v=0 / I-sixth=16 / G-reverse-seven=0 branch of the same
first-growing word frame. This is a local scalar implication only.
It does not assert an actual orbit entrance or remove any other port.
-/
namespace Actual196C2BOneJZeroFirstGrowingNinePortScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem first_growing_sixteen_zero_port_shapes
    (H G F E A P C iR hR fR eR aR pR cR : Nat)
    (hiR : iR<2) (hhR : hR<2) (hfR : fR<2)
    (heR : eR<2) (haR : aR<2) (hpR : pR<2) (hcR : cR<2)
    (hIH : H=lowDigit 16 1+lowDigit 16 iR)
    (hHrev : carry H hR=1)
    (hHG : G=lowDigit H 1+lowDigit H hR)
    (hGrev : carry G 0=0)
    (hGF : F=lowDigit G 1+lowDigit G 0)
    (hFrev : carry F fR=1)
    (hFE : E=lowDigit F 0+lowDigit F fR)
    (hEA : A=lowDigit E 1+lowDigit 16 (carry E eR))
    (hAP : P=lowDigit A 0+lowDigit 6 (carry A aR))
    (hPC : C=lowDigit P 1+lowDigit 11 (carry P pR))
    (hCrev : carry C cR=1) :
    iR=0 ∧ hR=0 ∧ H=13 ∧ G=7 ∧ F=15 ∧ fR=1 ∧
      E=11 ∧ A=9 ∧ aR=1 ∧ P=16 ∧ C=9 ∧ cR=1 := by
  have hiCases : iR=0 ∨ iR=1 := by omega
  have hhCases : hR=0 ∨ hR=1 := by omega
  have hfCases : fR=0 ∨ fR=1 := by omega
  have heCases : eR=0 ∨ eR=1 := by omega
  have haCases : aR=0 ∨ aR=1 := by omega
  have hpCases : pR=0 ∨ pR=1 := by omega
  rcases hiCases with rfl | rfl <;>
    rcases hhCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl <;>
    simp only [carry,lowDigit,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst H <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst G <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst F <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst E <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    rcases heCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst A <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    rcases haCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst P <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    rcases hpCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;>
    subst C <;>
    (try simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at *) <;>
    first
    | omega
    | have hcOne : cR=1 := by omega
      subst cR
      decide

#print axioms first_growing_sixteen_zero_port_shapes

end Actual196C2BOneJZeroFirstGrowingNinePortScalar
