import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk0
import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk1
import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk2
import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk3
import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk4
import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk5

/-! Complete exact natural-valued (3,7) frontier potential.
The 493848 finite edge inequalities are kernel-reduced by six
bounded proof modules. No optimizer output is trusted as a proof. -/
namespace X07AdaptiveZeros

private theorem front_triple_budget_finite :
    ∀ a ∈ List.range 19, 0<a → FrontTripleBudgetAt a := by
  intro a ha hpos
  simp only [List.range_succ,List.range_zero,List.mem_append,
    List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact front_triple_budget_at_1
  · exact front_triple_budget_at_2
  · exact front_triple_budget_at_3
  · exact front_triple_budget_at_4
  · exact front_triple_budget_at_5
  · exact front_triple_budget_at_6
  · exact front_triple_budget_at_7
  · exact front_triple_budget_at_8
  · exact front_triple_budget_at_9
  · exact front_triple_budget_at_10
  · exact front_triple_budget_at_11
  · exact front_triple_budget_at_12
  · exact front_triple_budget_at_13
  · exact front_triple_budget_at_14
  · exact front_triple_budget_at_15
  · exact front_triple_budget_at_16
  · exact front_triple_budget_at_17
  · exact front_triple_budget_at_18

theorem front_triple_width_potential_step (a p f t d u : Nat)
    (ha : 0<a) (ha18 : a≤18) (hp : p≤18) (hf : f≤18) (ht : t≤18)
    (hd : d≤1) (hu : u≤1) :
    let g := frontPairOuterCarry a d
    let v := frontTripleStep g p f t u
    3*frontPairErosion g p f ((t+u)/10)+
        frontTripleWidthPotential (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤
      frontTripleWidthPotential a p f t+7*g := by
  exact front_triple_budget_finite a (by simp; omega) ha
    p (by simp; omega) f (by simp; omega) t (by simp; omega)
    d (by simp; omega) u (by simp; omega)

theorem front_triple_width_consuming_potential (a p f t u : Nat)
    (ha : 0<a) (ha9 : a≤9) (hp : p≤18) (hf : f≤18) (ht : t≤18)
    (hu : u≤1) (hc : (p+(f+(t+u)/10)/10)/10=1) :
    6≤frontTripleWidthPotential a p f t := by
  have hh := front_triple_width_potential_step a p f t 0 u
    ha (by omega) hp hf ht (by decide) hu
  have hg : frontPairOuterCarry a 0=0 := by
    unfold frontPairOuterCarry
    omega
  dsimp only at hh
  rw [hg] at hh
  simp only [frontPairErosion,hc,Nat.sub_zero,Nat.mul_zero,Nat.zero_add,
    Nat.mul_one,Nat.add_zero,Nat.reduceMul] at hh
  omega

#print axioms front_triple_width_potential_step
#print axioms front_triple_width_consuming_potential
end X07AdaptiveZeros
