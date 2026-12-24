import P196.X07AdaptiveZeros.CoupledRankChecks

/-! A concrete scale obstruction for the fixed candidate H and R tables.
The bounded coupled state (a,p,f,t,b,v)=(12,1,6,1,0,0), with both
discarded inlets zero, maps to (3,1,7,7,3,1). Its old slack is two,
while the supplied rank rises from zero to121. Therefore the strict
scaled budget for these exact tables requires a scale of at least61.

This is a finite relaxation certificate. No ordinary trajectory reaches
the edge by assertion here, and no optimality statement about different
potential or rank tables is made. -/
namespace X07AdaptiveZeros.CoupledRank
open FrontFourCycle
set_option Elab.async false
set_option maxRecDepth 1000000

theorem scale_barrier_edge :
    outerTwoCarry 12 0 0=1 ∧
      outerTwoNext 12 0 0=(3,3) ∧
      frontFourStep 1 1 6 1 0 0=(1,7,7,1) ∧
      frontPairErosion 1 1 6 ((1+(0+0)/10)/10)=1 := by
  decide +kernel

theorem scale_barrier_table_values :
    frontTripleWidthPotential 12 1 6 1=0 ∧
      frontTripleWidthPotential 3 1 7 7=2 ∧
      globalRank 12 1 6 1 0 0=0 ∧
      globalRank 3 1 7 7 3 1=121 := by
  decide +kernel

/-- Any scale satisfying the candidate's strict budget even on this
single bounded edge must be at least61. The hypothesis uses the existing
transition functions and exactly the existing H and R lookup tables. -/
theorem fixed_candidate_strict_scale_lower_bound (K : Nat)
    (h : let g := outerTwoCarry 12 0 0
      let z := outerTwoNext 12 0 0
      let w := frontFourStep g 1 6 1 0 0
      (3*K)*frontPairErosion g 1 6 ((1+(0+0)/10)/10)+
        (K*frontTripleWidthPotential z.1 w.1 w.2.1 w.2.2.1+
          globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2)+1≤
        K*frontTripleWidthPotential 12 1 6 1+globalRank 12 1 6 1 0 0+(7*K)*g) :
    61≤K := by
  obtain ⟨hg,hz,hw,hE⟩ := scale_barrier_edge
  obtain ⟨hOld,hNext,rOld,rNext⟩ := scale_barrier_table_values
  dsimp only at h
  rw [hg,hz,hw] at h
  simp only [Prod.fst,Prod.snd,hE,hOld,hNext,rOld,rNext,
    Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at h
  omega

#print axioms scale_barrier_edge
#print axioms scale_barrier_table_values
#print axioms fixed_candidate_strict_scale_lower_bound
end X07AdaptiveZeros.CoupledRank
