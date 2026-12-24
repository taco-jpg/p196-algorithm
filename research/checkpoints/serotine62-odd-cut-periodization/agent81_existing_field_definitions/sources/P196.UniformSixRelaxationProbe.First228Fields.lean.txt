import P196.UniformTwoCap.Physical
import P196.UniformCapAccounting.AutomaticWidth
import P196.UniformCapGluing.First228
import P196.SpatialFourRigidity.PeriodFree.Fields

/-! The original First228 predicate supplies the finite physical field contract.
Existing full-frame width accounting and the all-time physical transition
are reused. No particular interior bulk or aligned cap decomposition occurs. -/
namespace UniformSixRelaxationProbe.First228Fields
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N76LiteralBridge N76UniformCapGluing N76UniformCapAccounting
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Width is derived from each original accepted window. -/
theorem first228_constant_width (Q : Nat → List Nat) (h : First228 Q) :
    ∀ t, t<228 → (Q t).length=(Q 0).length := by
  have ha := (literal_first228_iff_original Q).mpr h
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hp : t<228 := by omega
    have he := accepted_shape_width (tableFrame (t%76))
      (Q (t%228)) (Q ((t+1)%228))
      (table_shape _ (Nat.mod_lt _ (by decide))) (ha t hp)
    rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt ht] at he
    exact he.symm.trans (ih hp)

/-- The original seam automatically satisfies the existing width interface. -/
theorem first228_width_at_least (Q : Nat → List Nat) (h : First228 Q) :
    WidthAtLeast Q (Q 0).length := by
  intro t
  rw [first228_constant_width Q h (t%228) (Nat.mod_lt _ (by decide))]
  exact Nat.le_refl _

/-- Every finite portion of the genuine original stream supplies the same
moving-origin coefficient and carry laws used by the local obstruction
theorems. T is arbitrary; no extra accepted edge is needed from a consumer's
last row. Full original acceptance is the sole mathematical premise. -/
theorem first228_column_laws (Q : Nat → List Nat) (h : First228 Q) (T : Nat) :
    Fields.Laws (edge228 Q) (Q 0).length T := by
  have hw := first228_width_at_least Q h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    have hn := hw t
    change (Q 0).length ≤
      ((pieces t).left++Q (t%228)++(pieces t).right).length
    simp only [List.length_append]
    omega
  · intro t ht i
    exact coeff_le (all_time_original Q h t) i
  · intro t ht i
    exact lowCarry_le (all_time_original Q h t) i
  · intro t ht i
    exact highCarry_le (all_time_original Q h t) i
  · intro t ht c hc ho hn
    have hi := physical_index Q (Q 0).length t c hw hc
    have hg : growth t≤1 := by unfold growth; omega
    have hik : c-origin t-growth t < (edge228 Q t).J.length := by omega
    have hlow := lowCarry_step (edge228 Q t) (c-origin t) hi
    have hhigh := highCarry_step (edge228 Q t) (c-origin t-growth t) hik
    have hlmod := Nat.mod_add_div
      (coeff (edge228 Q t) (c-origin t)+lowCarry (edge228 Q t) (c-origin t)) 10
    have hhmod := Nat.mod_add_div
      (coeff (edge228 Q t) (c-origin t-growth t)+
        highCarry (edge228 Q t) (c-origin t-growth t+1)) 10
    have hp := physical_transition Q h (Q 0).length t c hw hc ho hn
    have hi1 : c+1-origin t=c-origin t+1 := by omega
    have hi2 : c-growth t-origin t=c-origin t-growth t := by omega
    have hi3 : c-growth t+1-origin t=c-origin t-growth t+1 := by omega
    simp only [physicalP,physicalA,physicalB,hi1,hi2,hi3] at hp
    simp only [hi2,hi3]
    omega

#print axioms first228_constant_width
#print axioms first228_width_at_least
#print axioms first228_column_laws
end UniformSixRelaxationProbe.First228Fields

