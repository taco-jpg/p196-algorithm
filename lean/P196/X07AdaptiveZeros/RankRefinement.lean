import Lean

/-! Conditional rank refinement of the frontier budget.

Local DAGs inside the old cyclic components do not alone certify a global
rank. Weighted component offsets must also separate every old tight edge
crossing between components. The first lemmas expose that exact interface.

The old three-versus-seven potential is even, and each boundary erosion
is twice its nongrowth loss plus the shared overflow. A positive old slack
is therefore at least two. A bounded strict rank on every old tight edge
improves the rational budget without a full extended-state table.

All data and rank hypotheses remain explicit. No computational rank table
or physical transition is assumed verified here. The strict extra unit is
absorbed using erosion+growth<=2 before total live-gap accounting; it must
not be charged at every time after the gap becomes empty. -/
namespace X07AdaptiveZeros.RankRefinement

universe u v

def componentRank {State : Type u} {Component : Type v}
    (component : State → Component) (offset : Component → Nat)
    (inside : State → Nat) (s : State) : Nat :=
  offset (component s)+inside s

theorem component_rank_bounded {State : Type u} {Component : Type v}
    (component : State → Component) (offset cap : Component → Nat)
    (inside : State → Nat) (s : State) (K : Nat)
    (hinside : inside s≤cap (component s))
    (hbound : offset (component s)+cap (component s)≤K) :
    componentRank component offset inside s≤K := by
  unfold componentRank
  omega

/-- A crossing edge pays the destination component's entire local cap;
an internal edge uses the checked local rank for that component. -/
theorem component_rank_strict {State : Type u} {Component : Type v}
    (component : State → Component) (offset cap : Component → Nat)
    (inside : State → Nat) (s t : State)
    (hnext : inside t≤cap (component t))
    (hstep : (component s=component t ∧ inside t<inside s) ∨
      offset (component t)+cap (component t)<offset (component s)) :
    componentRank component offset inside t<componentRank component offset inside s := by
  unfold componentRank
  rcases hstep with ⟨heq,hless⟩ | hcross
  · have hoffset := congrArg offset heq
    omega
  · omega

def refinedPotential (scale oldPotential rank : Nat) : Nat :=
  scale*oldPotential+rank

theorem refined_potential_bounds (scale oldPotential rank K : Nat)
    (hpotential : oldPotential≤12) (hrank : rank≤K) :
    refinedPotential scale oldPotential rank≤scale*12+K ∧
      (oldPotential=0 → refinedPotential scale oldPotential rank≤K) := by
  have hscaled := Nat.mul_le_mul_left scale hpotential
  constructor
  · unfold refinedPotential
    omega
  · intro hz
    simpa [refinedPotential,hz] using hrank

/-- Tight old edges decrease rank. Every other edge supplies at least
`separation` old slack, paying the largest possible rank increase. -/
theorem rank_refinement_strict_step
    (scale weight allowance erosion growth oldH newH oldR newR K separation : Nat)
    (hgap : weight*erosion+newH=oldH+allowance*growth ∨
      weight*erosion+newH+separation≤oldH+allowance*growth)
    (hdecrease : weight*erosion+newH=oldH+allowance*growth → newR<oldR)
    (hnext : newR≤K) (hscale : K+1≤scale*separation) :
    (scale*weight)*erosion+refinedPotential scale newH newR+1≤
      refinedPotential scale oldH oldR+(scale*allowance)*growth := by
  rcases hgap with htight | hpositive
  · have hscaled := congrArg (fun n : Nat => scale*n) htight
    have hrank := hdecrease htight
    simp only [Nat.mul_add,←Nat.mul_assoc] at hscaled
    unfold refinedPotential
    omega
  · have hscaled := Nat.mul_le_mul_left scale hpositive
    simp only [Nat.mul_add,←Nat.mul_assoc] at hscaled
    unfold refinedPotential
    omega

/-- Double the strict inequality and spend its two-unit margin on
erosion+growth. This increases the erosion weight and decreases the
overflow allowance simultaneously. -/
theorem mixed_erosion_growth_refinement
    (weight allowance erosion growth oldPotential newPotential : Nat)
    (hstrict : weight*erosion+newPotential+1≤oldPotential+allowance*growth)
    (hcharge : erosion+growth≤2) (hgrowth : growth≤1) :
    (2*weight+1)*erosion+2*newPotential≤
      2*oldPotential+(2*allowance-1)*growth := by
  have hscaled := Nat.mul_le_mul_left 2 hstrict
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at hscaled
  rw [Nat.add_mul,Nat.one_mul]
  have hg : growth=0 ∨ growth=1 := by omega
  rcases hg with rfl | rfl
  · simp only [Nat.mul_zero,Nat.add_zero] at hscaled ⊢
    omega
  · simp only [Nat.mul_one] at hscaled ⊢
    omega

/-- The exact boundary cost, not merely erosion<=2, supplies the mixed
charge bound. Its two inputs are the actual overflow and entry bits. -/
theorem binary_front_charge_bound (growth entry : Nat)
    (hgrowth : growth≤1) (hentry : entry≤1) :
    (2*(1-growth)*entry+growth)+growth≤2 := by
  have hg : growth=0 ∨ growth=1 := by omega
  rcases hg with rfl | rfl <;> simp only [Nat.sub_zero,Nat.sub_self,
    Nat.mul_one,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] <;> omega

/-- Parity supplies separation two without another finite certificate. -/
theorem three_seven_even_separation (nongrowthLoss growth oldHalf newHalf : Nat)
    (hbudget : 3*(2*nongrowthLoss+growth)+2*newHalf≤2*oldHalf+7*growth) :
    3*(2*nongrowthLoss+growth)+2*newHalf=2*oldHalf+7*growth ∨
      3*(2*nongrowthLoss+growth)+2*newHalf+2≤2*oldHalf+7*growth := by
  omega

/-- Complete conditional mixed refinement. Both new potentials are
natural, so the source charge can also handle consumed singletons. -/
theorem three_seven_mixed_rank_refinement
    (scale nongrowthLoss growth oldHalf newHalf oldR newR K : Nat)
    (hbudget : 3*(2*nongrowthLoss+growth)+2*newHalf≤2*oldHalf+7*growth)
    (hdecrease : 3*(2*nongrowthLoss+growth)+2*newHalf=2*oldHalf+7*growth → newR<oldR)
    (hnext : newR≤K) (hscale : K+1≤2*scale) (hgrowth : growth≤1)
    (hcharge : (2*nongrowthLoss+growth)+growth≤2) :
    (2*(scale*3)+1)*(2*nongrowthLoss+growth)+
        2*refinedPotential scale (2*newHalf) newR≤
      2*refinedPotential scale (2*oldHalf) oldR+(2*(scale*7)-1)*growth := by
  have hstrict := rank_refinement_strict_step scale 3 7
    (2*nongrowthLoss+growth) growth (2*oldHalf) (2*newHalf) oldR newR K 2
    (three_seven_even_separation nongrowthLoss growth oldHalf newHalf hbudget)
    hdecrease hnext (by omega)
  exact mixed_erosion_growth_refinement (scale*3) (scale*7)
    (2*nongrowthLoss+growth) growth
    (refinedPotential scale (2*oldHalf) oldR)
    (refinedPotential scale (2*newHalf) newR) hstrict hcharge hgrowth

theorem rank_scale_sufficient (K : Nat) :
    0<K/2+1 ∧ K+1≤2*(K/2+1) := by
  omega

theorem mixed_three_seven_rate_strict (scale : Nat) (hscale : 0<scale) :
    3*(2*(scale*7)-1)<7*(2*(scale*3)+1) := by
  omega

/-- The strict nongrowth inequality supplies the extra two units needed
by the increased weight. Merely scaling the old charge six is insufficient. -/
theorem mixed_consuming_source_charge (weight oldPotential newPotential : Nat)
    (hstrict : weight*2+newPotential+1≤oldPotential) :
    2*(2*weight+1)≤2*oldPotential := by
  omega

/-- An overflowing singleton is covered by the new allowance. Empty
intervals use zero live potential and do not retain a strict time charge. -/
theorem mixed_overflow_singleton_charge (scale : Nat) (hscale : 0<scale) :
    2*(2*(scale*3)+1)≤2*(2*(scale*7)-1) := by
  omega

/-- Specialization to a global rank bound121. The rank certificate and
its decrease hypotheses remain explicit; no computed graph is trusted. -/
theorem rank_121_mixed_budget
    (nongrowthLoss growth oldHalf newHalf oldR newR : Nat)
    (hbudget : 3*(2*nongrowthLoss+growth)+2*newHalf≤2*oldHalf+7*growth)
    (hdecrease : 3*(2*nongrowthLoss+growth)+2*newHalf=2*oldHalf+7*growth → newR<oldR)
    (hnext : newR≤121) (hgrowth : growth≤1)
    (hcharge : (2*nongrowthLoss+growth)+growth≤2) :
    367*(2*nongrowthLoss+growth)+2*refinedPotential 61 (2*newHalf) newR≤
      2*refinedPotential 61 (2*oldHalf) oldR+853*growth := by
  exact three_seven_mixed_rank_refinement 61 nongrowthLoss growth
    oldHalf newHalf oldR newR 121 hbudget hdecrease hnext (by decide) hgrowth hcharge

#print axioms component_rank_bounded
#print axioms component_rank_strict
#print axioms refined_potential_bounds
#print axioms rank_refinement_strict_step
#print axioms mixed_erosion_growth_refinement
#print axioms binary_front_charge_bound
#print axioms three_seven_even_separation
#print axioms three_seven_mixed_rank_refinement
#print axioms rank_scale_sufficient
#print axioms mixed_three_seven_rate_strict
#print axioms mixed_consuming_source_charge
#print axioms mixed_overflow_singleton_charge
#print axioms rank_121_mixed_budget
end X07AdaptiveZeros.RankRefinement
