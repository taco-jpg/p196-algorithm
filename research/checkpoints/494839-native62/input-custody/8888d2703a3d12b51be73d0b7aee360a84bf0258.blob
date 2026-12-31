import Std

namespace W20ScalarT240.Terminal69SixSeventhSevenEighthOldCounterexample
set_option autoImplicit false

/-- Exact scalar definition from the retired, uninvoked 6f252 PURE. -/
def original_ninth72 (v x c : Nat) : Nat :=
  (x+v/10)%10+(x+c)%10

/-- Exact old helper proposition, with its defining scalar function renamed. -/
def OriginalNineMiddleClaim : Prop :=
  ∀ y c z d : Nat,
    (9≤y ∧ y≤14) → c≤1 → d≤1 →
    z=original_ninth72 9 y c → (z+d)/10=1 →
    z=9 ∧ c=1 ∧ d=1

theorem original_nine_middle_counterexample :
    ((9 : Nat)≤9 ∧ 9≤14) ∧ ((0 : Nat)≤1) ∧ ((0 : Nat)≤1) ∧
      18=original_ninth72 9 9 0 ∧ (18+0)/10=1 ∧
      ¬ ((18 : Nat)=9 ∧ (0 : Nat)=1 ∧ (0 : Nat)=1) := by
  decide

theorem original_nine_middle_claim_false : ¬ OriginalNineMiddleClaim := by
  intro claim
  obtain ⟨hy,hc,hd,image,gate,not_conclusion⟩ := original_nine_middle_counterexample
  exact not_conclusion (claim 9 0 18 0 hy hc hd image gate)

theorem missing_source_gate_at_counterexample : ((9 : Nat)+0)/10≠1 := by
  decide

#print axioms original_nine_middle_counterexample
#print axioms original_nine_middle_claim_false
#print axioms missing_source_gate_at_counterexample
end W20ScalarT240.Terminal69SixSeventhSevenEighthOldCounterexample
