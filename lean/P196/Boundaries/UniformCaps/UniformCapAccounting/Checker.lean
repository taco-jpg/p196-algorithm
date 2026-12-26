import P196.Boundaries.UniformCaps.UniformCapAccounting.Return
import P196.Boundaries.UniformCaps.UniformCapGluing.SixChecker

namespace N76UniformCapAccounting

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem scalar_data : ∀ i : Fin 6,
    let u := sixCycle.getD i.val 0
    ([2,4,8,16,14,10] : List Nat).getD i.val 2 = u ∧
    (if 9 < u then 1 else 0) = u/10 ∧
    u-9*(if 9<u then 1 else 0) = (u+u/10)%10 := by decide

theorem value_eq (t r : Nat) : uniformValue t r=sixValue r t := by
  exact (scalar_data ⟨(t+r)%6,Nat.mod_lt _ (by decide)⟩).1

theorem carry_eq (t r : Nat) : uniformCarry t r=sixCarry r t := by
  unfold uniformCarry
  rw [value_eq]
  exact (scalar_data ⟨(t+r)%6,Nat.mod_lt _ (by decide)⟩).2.1

theorem digit_eq (t r : Nat) : uniformDigit t r=sixDigit r t := by
  unfold uniformDigit
  rw [value_eq]
  unfold uniformCarry
  rw [value_eq]
  exact (scalar_data ⟨(t+r)%6,Nat.mod_lt _ (by decide)⟩).2.2

theorem sixValue_mod228 (r t : Nat) : sixValue r (t%228)=sixValue r t := by
  unfold sixValue
  congr 1
  omega

/-- The exact one-sided Boolean checker supplies the cap predicate used by
the charge theorem; the concrete scalar definitions are identified above. -/
theorem returning_right_of_checked (r : Nat) (rows : List (List Nat))
    (h : rightRowsB r rows=true) : ReturningRightCap r (rowFn rows) := by
  have hs : ∀ t ∈ List.range 228, rightRowB r rows t=true := by
    have hp : rows.length=228 ∧
        ∀ t ∈ List.range 228, rightRowB r rows t=true := by
      simpa only [rightRowsB,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using h
    exact hp.2
  intro t ht
  have hb := hs t (List.mem_range.mpr ht)
  unfold rightRowB at hb
  have ha := (acceptB_iff _ _ _).mp hb
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using ha

theorem checked_right_root_charge (r : Fin 6) (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : rightRowsB r rows=true) :
    alternatingSum (rowFn rows 0)%11=rightRootResidue (rowFn rows 0).length r := by
  exact returning_right_root_charge r (rowFn rows) hW (returning_right_of_checked r rows h)

#print axioms value_eq
#print axioms carry_eq
#print axioms digit_eq
#print axioms returning_right_of_checked
#print axioms checked_right_root_charge
end N76UniformCapAccounting
