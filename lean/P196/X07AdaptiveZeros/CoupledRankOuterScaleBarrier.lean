import P196.X07AdaptiveZeros.CoupledRankScaleBarrier

/-! The old candidate's rank jump is independent of the outer second
coefficient. Excluding its originally displayed outer pair (12,0) alone
does not remove this algebraic edge family. No joint ordinary trajectory
reaching a displayed outer/frontier state is asserted. -/
namespace X07AdaptiveZeros.CoupledRank
open FrontFourCycle
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scale_barrier_indices :
    rankIndex 12 1 6 1=0 ∧ rankIndex 3 1 7 7=0 := by
  decide +kernel

theorem scale_barrier_ranks_uniform (b v : Nat) :
    globalRank 12 1 6 1 b v=0 ∧ globalRank 3 1 7 7 b v=121 := by
  obtain ⟨hleft,hright⟩ := scale_barrier_indices
  obtain ⟨_,_,h0,h121⟩ := scale_barrier_table_values
  simp only [globalRank,hleft,hright,local_rank_zero,Nat.add_zero] at h0 h121 ⊢
  exact ⟨h0,h121⟩

theorem scale_barrier_outer_uniform (b d : Nat) (hb : b≤18) (hd : d≤1) :
    outerTwoCarry 12 b d=1 ∧ (outerTwoNext 12 b d).1=3 := by
  have hinner : (b+d)/10≤1 := by omega
  have hg : outerTwoCarry 12 b d=1 := by
    unfold outerTwoCarry
    omega
  refine ⟨hg,?_⟩
  simp only [outerTwoNext,hg,Nat.one_ne_zero,if_false]

theorem fixed_candidate_strict_scale_lower_bound_any_outer
    (K b d : Nat) (hb : b≤18) (hd : d≤1)
    (h : let g := outerTwoCarry 12 b d
      let z := outerTwoNext 12 b d
      let w := frontFourStep g 1 6 1 0 0
      (3*K)*frontPairErosion g 1 6 ((1+(0+0)/10)/10)+
        (K*frontTripleWidthPotential z.1 w.1 w.2.1 w.2.2.1+
          globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2)+1≤
        K*frontTripleWidthPotential 12 1 6 1+globalRank 12 1 6 1 b 0+(7*K)*g) :
    61≤K := by
  obtain ⟨hg,houter⟩ := scale_barrier_outer_uniform b d hb hd
  obtain ⟨_,_,hw,hE⟩ := scale_barrier_edge
  obtain ⟨hOld,hNext,_,_⟩ := scale_barrier_table_values
  have h0 := (scale_barrier_ranks_uniform b 0).1
  have h121 := (scale_barrier_ranks_uniform (outerTwoNext 12 b d).2 1).2
  dsimp only at h
  rw [hg,hw] at h
  simp only [Prod.fst,Prod.snd,houter,hE,hOld,hNext,h0,h121,
    Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at h
  omega

#print axioms scale_barrier_ranks_uniform
#print axioms scale_barrier_outer_uniform
#print axioms fixed_candidate_strict_scale_lower_bound_any_outer
end X07AdaptiveZeros.CoupledRank
