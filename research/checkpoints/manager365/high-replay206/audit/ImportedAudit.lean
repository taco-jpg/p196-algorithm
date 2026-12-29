import P196.Direct196Nongrowth.KFourGrowingNineHighObstruction

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap

open Direct196Nongrowth.KFourGrowingNineHighObstruction

set_option autoImplicit false
set_option Elab.async false

example
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a < K)
    (hCut : GrowingNineHighCut q z K a) :
    q a = 9 ∧ z a = 9 ∧ GrowingNineHighCut q z K (a + 1) := by
  exact @Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_step q z K a hQ hZ hGrow hMap ha0 ha hCut

#check @Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_step
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_step

example
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a ≤ K)
    (hCut : GrowingNineHighCut q z K a) : False := by
  exact @Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible q z K a hQ hZ hGrow hMap ha0 ha hCut

#check @Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible

example (q z : Nat → Nat) (K a : Nat) :
    GrowingNineHighCut q z K a ↔
    (q (a - 1) = 9) ∧
    (carry q a = 0) ∧
    (carry q (K - a) = 1) ∧
    (carry z a = 1) ∧
    (carry z (K + 1 - a) = 1) := by
  constructor
  · intro h
    exact ⟨h.previous, h.q_low, h.q_back, h.z_low, h.z_back⟩
  · rintro ⟨h_previous, h_q_low, h_q_back, h_z_low, h_z_back⟩
    exact ⟨h_previous, h_q_low, h_q_back, h_z_low, h_z_back⟩

#check @Direct196Nongrowth.KFourGrowingNineHighObstruction.GrowingNineHighCut
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.GrowingNineHighCut

example
    (q z : Nat → Nat) (K : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (hK : 0 < K) (hCut : GrowingNineHighCut q z K K) : False := by
  exact @Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
    q z K K hQ hZ hGrow hMap hK (Nat.le_refl K) hCut
