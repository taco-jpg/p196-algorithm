import P196.X07AdaptiveZeros.CoupledRankData

/-! Two small projections of the existing packed rank data. Both retained
triple slices have index0, so their local rank is0 for arbitrary remaining
coordinates. Only nineteen third coefficients per slice are checked;
no rank graph, transition relation, or two-step physical state is rebuilt. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem second_rank_slices_checked :
    ∀ t∈List.range 19,
      rankIndex 8 6 14 t=0 ∧ rankBase 8 6 14 t≤64 ∧
      rankIndex 8 2 9 t=0 ∧ rankBase 8 2 9 t≤77 := by
  decide +kernel

theorem coupled_second_rank_slices (t : Nat) (ht : t≤18) :
    rankIndex 8 6 14 t=0 ∧ rankBase 8 6 14 t≤64 ∧
      rankIndex 8 2 9 t=0 ∧ rankBase 8 2 9 t≤77 := by
  exact second_rank_slices_checked t (List.mem_range.mpr (by omega))

/-- No bounds or free-inlet assumptions on b and v are needed: both
rank indices are exactly0, where the existing local-rank definition is0. -/
theorem coupled_second_rank_bounds (b t v : Nat) (ht : t≤18) :
    globalRank 8 6 14 t b v≤64 ∧ globalRank 8 2 9 t b v≤77 := by
  obtain ⟨hleftIndex,hleftBase,hrightIndex,hrightBase⟩ :=
    coupled_second_rank_slices t ht
  constructor
  · simpa only [globalRank,hleftIndex,local_rank_zero,Nat.add_zero] using hleftBase
  · simpa only [globalRank,hrightIndex,local_rank_zero,Nat.add_zero] using hrightBase

#print axioms coupled_second_rank_slices
#print axioms coupled_second_rank_bounds
end X07AdaptiveZeros.CoupledRank
