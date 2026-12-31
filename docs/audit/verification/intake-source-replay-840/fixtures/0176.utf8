import P196.Agent104P620Witness.PrefixInverse

/-!
The SAME earlier-five nongrowing chain and its growing successor determine
the missing reverse-sixth port. This scalar result retains every coefficient,
carry bit and emission equation; it asserts no actual witness existence.
-/
namespace Actual196C2BOneEarlierFifthSuccessorScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem earlier_fifth_successor_cases
    (c b d n B D R k S : Nat)
    (hc : c<2) (hb : b<2) (hd : d<2) (hn : n<2)
    (hB : B=lowDigit 7 0+lowDigit 7 c)
    (hD : D=lowDigit B 1+lowDigit B b)
    (hDback : carry D d=1)
    (hR : R=lowDigit D 0+lowDigit D d)
    (hK : carry R n=k)
    (hS : S=lowDigit R 0+lowDigit 4 k)
    (hterminal : S=7 ∨ S=8) :
    c=1 ∧ k=0 ∧
    ((b=0 ∧ d=1 ∧ R=3 ∧ S=7) ∨
     (b=1 ∧ d=0 ∧ R=4 ∧ S=8)) := by
  have hcCases : c=0 ∨ c=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  have hnCases : n=0 ∨ n=1 := by omega
  rcases hcCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hdCases with rfl | rfl <;>
    rcases hnCases with rfl | rfl <;>
    simp_all [SevenColumn.lowDigit,SevenColumn.carry] <;> omega

#print axioms earlier_fifth_successor_cases

end Actual196C2BOneEarlierFifthSuccessorScalar
