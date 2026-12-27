import P196.UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate

/-! Restrict arbitrary same-array Pointwise34/12 data to the exact Fin1482
predicate. The imported finite predicate is unchanged; unstored coordinates
receive zero extension. No physical realization or periodicity is assumed. -/
namespace UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction
open Query22DepthTwelveFinitePredicate
open Query22DepthElevenFiniteBridge (Pointwise)
open Query22ThirdObservedLapTenthRules (Values Inlets)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def restrict (a l h : Nat → Nat → Nat) : Assignment :=
  fun j =>
    if j.val < 1470 then
      if j.val % 3 = 0 then a (j.val / 42) ((j.val / 3) % 14)
      else if j.val % 3 = 1 then l (j.val / 42) ((j.val / 3) % 14)
      else h (j.val / 42) ((j.val / 3) % 14)
    else a 35 (j.val - 1469)

private theorem source_index_properties (i d f : Nat)
    (hi : i < 35) (hd : d < 14) (hf : f < 3) :
    3*(14*i+d)+f < 1470 ∧
    (3*(14*i+d)+f)/42 = i ∧
    ((3*(14*i+d)+f)/3)%14 = d ∧
    (3*(14*i+d)+f)%3 = f := by
  have quotient : (3*(14*i+d)+f)/3 = 14*i+d := by omega
  refine ⟨by omega,by omega,?_,by omega⟩
  rw [quotient]
  omega

theorem restriction_source_coordinates (a l h : Nat → Nat → Nat)
    (i d : Nat) (hi : i < 35) (hd : d < 14) :
    A (restrict a l h) i d = a i d ∧
    L (restrict a l h) i d = l i d ∧
    H (restrict a l h) i d = h i d := by
  obtain ⟨z0,r0,d0,f0⟩ := source_index_properties i d 0 hi hd (by decide)
  obtain ⟨z1,r1,d1,f1⟩ := source_index_properties i d 1 hi hd (by decide)
  obtain ⟨z2,r2,d2,f2⟩ := source_index_properties i d 2 hi hd (by decide)
  simp only [Nat.add_zero] at z0 r0 d0 f0
  have n10 : (3*(14*i+d)+1)%3 ≠ 0 := by omega
  have n20 : (3*(14*i+d)+2)%3 ≠ 0 := by omega
  have n21 : (3*(14*i+d)+2)%3 ≠ 1 := by omega
  have source : i < 35 ∧ d < 14 := ⟨hi,hd⟩
  refine ⟨?_,?_,?_⟩
  · rw [A,if_pos source]
    change (if hn : 3*(14*i+d) < 1482 then
      restrict a l h ⟨3*(14*i+d),hn⟩ else 0) = a i d
    rw [dif_pos (by omega)]
    simp only [restrict,if_pos z0,if_pos f0,r0,d0]
  · rw [L,if_pos source]
    change (if hn : 3*(14*i+d)+1 < 1482 then
      restrict a l h ⟨3*(14*i+d)+1,hn⟩ else 0) = l i d
    rw [dif_pos (by omega)]
    simp only [restrict,if_pos z1,if_neg n10,if_pos f1,r1,d1]
  · rw [H,if_pos source]
    change (if hn : 3*(14*i+d)+2 < 1482 then
      restrict a l h ⟨3*(14*i+d)+2,hn⟩ else 0) = h i d
    rw [dif_pos (by omega)]
    simp only [restrict,if_pos z2,if_neg n20,if_neg n21,r2,d2]

theorem restriction_terminal_coordinate (a l h : Nat → Nat → Nat)
    (d : Nat) (positive : 1 ≤ d) (upper : d ≤ 12) :
    A (restrict a l h) 35 d = a 35 d := by
  have non_source : ¬(35 < 35 ∧ d < 14) := by omega
  have terminal : 35 = 35 ∧ 1 ≤ d ∧ d ≤ 12 := ⟨rfl,positive,upper⟩
  have in_range : 1469+d < 1482 := by omega
  have not_source_index : ¬(1469+d < 1470) := by omega
  have depth : 1469+d-1469=d := by omega
  rw [A,if_neg non_source,if_pos terminal]
  change (if hn : 1469+d < 1482 then restrict a l h ⟨1469+d,hn⟩ else 0) = a 35 d
  rw [dif_pos in_range]
  simp only [restrict,if_neg not_source_index,depth]

theorem restriction_output_coordinate (a l h : Nat → Nat → Nat)
    (i d : Nat) (row : i ≤ 35) (positive : 1 ≤ d) (upper : d ≤ 12) :
    A (restrict a l h) i d = a i d := by
  by_cases source : i < 35
  · exact (restriction_source_coordinates a l h i d source (by omega)).1
  · have terminal : i=35 := by omega
    subst i
    exact restriction_terminal_coordinate a l h d positive upper

private theorem source_a (a l h : Nat → Nat → Nat)
    (i d : Nat) (row : i ≤ 34) (depth : d ≤ 13) :
    A (restrict a l h) i d = a i d :=
  (restriction_source_coordinates a l h i d (by omega) (by omega)).1

private theorem source_l (a l h : Nat → Nat → Nat)
    (i d : Nat) (row : i ≤ 34) (depth : d ≤ 13) :
    L (restrict a l h) i d = l i d :=
  (restriction_source_coordinates a l h i d (by omega) (by omega)).2.1

private theorem source_h (a l h : Nat → Nat → Nat)
    (i d : Nat) (row : i ≤ 34) (depth : d ≤ 13) :
    H (restrict a l h) i d = h i d :=
  (restriction_source_coordinates a l h i d (by omega) (by omega)).2.2

/-- All required inputs and outputs are preserved. Bounds outside the
stored source range use the decoder's explicit zero extension. -/
theorem restricted_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 12) :
    Pointwise (A (restrict a l h)) (L (restrict a l h)) (H (restrict a l h)) 34 12 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi d
    by_cases depth : d < 14
    · obtain ⟨ha,hl,hh⟩ := restriction_source_coordinates a l h i d (by omega) depth
      rw [ha,hl,hh]
      exact r.bounds i hi d
    · have outside : ¬(i < 35 ∧ d < 14) := by omega
      have nonterminal : ¬(i = 35 ∧ 1 ≤ d ∧ d ≤ 12) := by omega
      simpa only [A,L,H,if_neg outside,if_neg nonterminal] using
        (show (0 : Nat) ≤ 18 ∧ 0 ≤ 1 ∧ 0 ≤ 1 from
          ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  · intro i hi d positive upper
    simpa only [source_l a l h i d hi (by omega),
      source_a a l h i (d+1) hi (by omega),
      source_l a l h i (d+1) hi (by omega)] using r.low i hi d positive upper
  · intro i hi d positive upper
    simpa only [source_h a l h i d hi (by omega),
      source_a a l h i d hi (by omega),
      source_h a l h i (d-1) hi (by omega)] using r.high i hi d positive upper
  · intro i hi parity d positive upper
    simpa only [restriction_output_coordinate a l h (i+1) d (by omega) positive upper,
      source_a a l h i d hi (by omega),source_l a l h i d hi (by omega),
      source_a a l h i (d+1) hi (by omega),source_h a l h i d hi (by omega)]
      using r.even i hi parity d positive upper
  · intro i hi parity d positive upper
    have row : i ≤ 34 := by omega
    simpa only [restriction_output_coordinate a l h (i+1) d (by omega) positive upper,
      source_a a l h i d row (by omega),source_l a l h i d row (by omega),
      source_h a l h i (d-1) row (by omega)] using r.odd i hi parity d positive upper

/-- Existing observations inspect only the stored first three depths.
Their original overlapping conjunctions are retained. -/
theorem restricted_observations {a l h : Nat → Nat → Nat}
    (values : Values a) (inlets : Inlets l) :
    Values (A (restrict a l h)) ∧ Inlets (L (restrict a l h)) := by
  constructor
  · simpa [Query22ThirdObservedLapTenthRules.Values,
      Query22ThirdObservedLapNinthRules.Values,Query22TwoLapFiniteModel.Values,
      restriction_output_coordinate] using values
  · simpa [Query22ThirdObservedLapTenthRules.Inlets,
      Query22ThirdObservedLapNinthRules.Inlets,Query22TwoLapFiniteModel.Inlets,
      source_l] using inlets

theorem pointwise_to_finite_checks {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 12) (values : Values a) (inlets : Inlets l) :
    Checks (restrict a l h) := by
  obtain ⟨v,i⟩ := restricted_observations values inlets
  exact Query22DepthTwelveFinitePredicate.pointwise_to_checks (restricted_pointwise r) v i

/-- The complementary arbitrary-array direction. This remains a finite-depth
necessary-condition equivalence, not a physical realization theorem. -/
theorem observed_pointwise_iff_finite :
    (∃ a l h : Nat → Nat → Nat,
      Pointwise a l h 34 12 ∧ Values a ∧ Inlets l) ↔
    ∃ x : Assignment, Checks x := by
  constructor
  · rintro ⟨a,l,h,r,values,inlets⟩
    exact ⟨restrict a l h,pointwise_to_finite_checks r values inlets⟩
  · rintro ⟨x,checked⟩
    exact ⟨A x,L x,H x,checks_to_pointwise checked,
      checked.2.2.2.2.2.1,checked.2.2.2.2.2.2⟩

theorem finite_exclusion_implies_pointwise_exclusion
    (excluded : ∀ x : Assignment, ¬ Checks x) :
    ∀ a l h : Nat → Nat → Nat,
      Pointwise a l h 34 12 → Values a → Inlets l → False := by
  intro a l h r values inlets
  exact excluded (restrict a l h) (pointwise_to_finite_checks r values inlets)

#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.restriction_source_coordinates
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.restriction_terminal_coordinate
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.restriction_output_coordinate
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.restricted_pointwise
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.restricted_observations
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.pointwise_to_finite_checks
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.observed_pointwise_iff_finite
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction.finite_exclusion_implies_pointwise_exclusion
end UniformSixRelaxationProbe.Query22DepthTwelveFiniteRestriction
