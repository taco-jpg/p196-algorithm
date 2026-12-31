import P196.Actual196FourteenSourceEighteenNongrowingReturn

/-!
The Eighteen arm of the retained outer [2,14,11,17] classification has
seven earlier steps and three fewer columns.  Its already verified common
return therefore reaches the same outer prefix sixteen steps earlier and
five columns narrower.  The genuine c=1 growing alternative is retained.

The endpoint hypothesis below is an extracted field of the complete outer
history, not a replacement for that history or a claim that every outer row
has this arm.  No unresolved outer alternative is excluded here.
-/
namespace Actual196TwoFourteenEighteenDescent

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenNongrowingReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A genuine occurrence, without an additional age assumption. -/
def TwoFourteenOccurrence (t L : Nat) : Prop :=
  ∃ d, Canonical (orbit 196 t) d L ∧ 4 ≤ L ∧
    wordPrefix (columnSum d L) 4 = [2,14,11,17]

/-- The SAME seventh predecessor supplied by the Eighteen outer arm. -/
def OuterEighteenEndpoint
    (t L r c J : Nat) (s : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t-7)) s J ∧ J+3 = L ∧ 5 ≤ J ∧
    r < 2 ∧ c < 2 ∧
    wordPrefix (columnSum s J) 4 = [12,18,18,2+2*r+9*c]

/-- Exact time and width decrease of the supported outer return. -/
def SixteenStepReturn (t L : Nat) : Prop :=
  ∃ d K, Canonical (orbit 196 (t-16)) d K ∧ K+5 = L ∧ 8 ≤ K ∧
    t-16 < t ∧ K < L ∧ wordPrefix (columnSum d K) 4 = [2,14,11,17]

/-- Compose the two existing SAME-row histories without choosing new ports. -/
theorem outer_eighteen_return_or_one_growing
    (t L r c J : Nat) (s : Nat → Nat)
    (history : OuterEighteenEndpoint t L r c J s) :
    SixteenStepReturn t L ∨
      (c = 1 ∧ OneGrowingResidual (t-7) J r) := by
  obtain ⟨hs,hJL,hJ,hr,hc,hprefix⟩ := history
  rcases actual_twelve_eighteen_earlier_or_one_growing
      (t-7) J r c s hJ hr hc hs hprefix with hreturn | hresidual
  · obtain ⟨e,K,he,hKJ,hK,ht,hKL,hp⟩ := hreturn
    have htime : (t-7)-9 = t-16 := by omega
    have he' : Canonical (orbit 196 (t-16)) e K := by
      simpa only [htime] using he
    exact Or.inl ⟨e,K,he',by omega,hK,by omega,by omega,hp⟩
  · exact Or.inr hresidual

/-- This projection retains any additional outer witnesses verbatim. -/
theorem outer_eighteen_return_preserves_history
    (t L r c J : Nat) (s : Nat → Nat) (P : Prop)
    (hP : P) (history : OuterEighteenEndpoint t L r c J s) :
    P ∧ OuterEighteenEndpoint t L r c J s ∧
      (SixteenStepReturn t L ∨
        (c = 1 ∧ OneGrowingResidual (t-7) J r)) := by
  exact ⟨hP,history,outer_eighteen_return_or_one_growing t L r c J s history⟩

/-- The returned row is a genuine occurrence with a strictly smaller width. -/
theorem sixteen_step_return_occurrence
    (t L : Nat) (history : SixteenStepReturn t L) :
    ∃ K, K < L ∧ TwoFourteenOccurrence (t-16) K := by
  obtain ⟨d,K,hd,_hwidth,hK,_ht,hKL,hprefix⟩ := history
  exact ⟨K,hKL,d,hd,by omega,hprefix⟩

/-- The Eighteen arm at a least-width occurrence must be the growing residual. -/
theorem least_width_eighteen_forces_one_growing
    (t L r c J : Nat) (s : Nat → Nat)
    (hminimal : ∀ u K, TwoFourteenOccurrence u K → L ≤ K)
    (history : OuterEighteenEndpoint t L r c J s) :
    c = 1 ∧ OneGrowingResidual (t-7) J r := by
  rcases outer_eighteen_return_or_one_growing t L r c J s history with hreturn | hresidual
  · obtain ⟨K,hKL,hoccurrence⟩ := sixteen_step_return_occurrence t L hreturn
    have hbound := hminimal (t-16) K hoccurrence
    omega
  · exact hresidual

/-- In particular c=0 cannot occur in the Eighteen arm of a least-width row. -/
theorem least_width_eighteen_zero_impossible
    (t L r J : Nat) (s : Nat → Nat)
    (hminimal : ∀ u K, TwoFourteenOccurrence u K → L ≤ K)
    (history : OuterEighteenEndpoint t L r 0 J s) : False := by
  have h := least_width_eighteen_forces_one_growing t L r 0 J s hminimal history
  omega

#print axioms outer_eighteen_return_or_one_growing
#print axioms outer_eighteen_return_preserves_history
#print axioms sixteen_step_return_occurrence
#print axioms least_width_eighteen_forces_one_growing
#print axioms least_width_eighteen_zero_impossible

end Actual196TwoFourteenEighteenDescent
