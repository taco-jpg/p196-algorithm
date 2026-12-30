import P196.CarryPreimageTransducers.Repeated101100Exterior.Necessity
import P196.CarryPreimageTransducers.Repeated101100Exterior.Witness

/-! Exact rooted spatial-cycle classification for all repeats and rotations
of 101100 in every base, with source and existing TStep interpretations. -/
namespace P196.PaperRepeated101100Exterior

open PaperRepeated101100
open PaperAdjacentOnes (ReachableCycle)

theorem source_prefix_lift {b p width : Nat} {g : Nat → Bool} (P : SourcePrefix b p width g) :
    ∃ Q : ActualPrefix b p width g, Q.coefficient=P.coefficient ∧
      ∀ i, i < width → ∀ t, t < p → (Q.state (i+1) t).h=bit (P.carry i t) :=
  ⟨P.toActual,rfl,fun i hi t ht => P.actual_carry i t hi ht⟩

theorem actual_prefix_project {b p width : Nat} {g : Nat → Bool} (P : ActualPrefix b p width g) :
    ∃ Q : SourcePrefix b p width g, Q.coefficient=P.coefficient ∧
      ∀ i, i < width → ∀ t, t < p → (P.state (i+1) t).h=bit (Q.carry i t) :=
  ⟨P.toSource,rfl,fun i hi t ht => P.source_carry i t hi ht⟩

/-- The complete unbounded-base, unbounded-repetition theorem. A reachable
positive closed walk is the standard criterion for a reachable cyclic SCC. -/
theorem repeated_position_cycle_iff (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k) :
    ReachableCycle (PositionEdge b (6*k) (clock phase))
      (canonicalState (6*k) (clock phase)) ↔ b=4 := by
  constructor
  · exact reachable_cycle_base_four b k phase hb hk
  · rintro rfl
    exact base_four_reachable_cycle k phase hk

theorem primitive_position_cycle_iff (b phase : Nat) (hb : 2 ≤ b) :
    ReachableCycle (PositionEdge b 6 (clock phase)) (canonicalState 6 (clock phase)) ↔ b=4 := by
  simpa using repeated_position_cycle_iff b 1 phase hb (by decide)

theorem base_four_source_prefix (k phase width : Nat) (hk : 0 < k) :
    Nonempty (SourcePrefix 4 (6*k) width (clock phase)) := by
  obtain ⟨q,hq⟩ := PaperAdjacentOnes.reachable_cycle_arbitrary_prefix
    (base_four_reachable_cycle k phase hk) width
  exact ⟨prefixOfWalk hq⟩

theorem base_four_actual_prefix (k phase width : Nat) (hk : 0 < k) :
    Nonempty (ActualPrefix 4 (6*k) width (clock phase)) := by
  obtain ⟨P⟩ := base_four_source_prefix k phase width hk
  exact ⟨P.toActual⟩

theorem source_prefix_exists_iff (b k phase width : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (hw : 2 ≤ width) : Nonempty (SourcePrefix b (6*k) width (clock phase)) ↔ b=4 := by
  constructor
  · rintro ⟨P⟩
    exact two_columns_base_four P hb hk hw
  · rintro rfl
    exact base_four_source_prefix k phase width hk

theorem actual_prefix_exists_iff (b k phase width : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (hw : 2 ≤ width) : Nonempty (ActualPrefix b (6*k) width (clock phase)) ↔ b=4 := by
  constructor
  · rintro ⟨P⟩
    exact actual_two_columns_base_four P hb hk hw
  · rintro rfl
    exact base_four_actual_prefix k phase width hk

#print axioms clock_schedule
#print axioms source_step_of_tstep
#print axioms source_step_lift_exact
#print axioms source_prefix_lift
#print axioms actual_prefix_project
#print axioms SourcePrefix.root_parameters
#print axioms SourcePrefix.pair_step
#print axioms mem_paths
#print axioms rank5_certificate
#print axioms rank6_certificate
#print axioms six_step_rank
#print axioms SourcePrefix.block_rank
#print axioms no_two_columns_five_six
#print axioms two_columns_base_four
#print axioms actual_two_columns_base_four
#print axioms witness_step_certificate
#print axioms base_four_reaching_loop
#print axioms base_four_reachable_cycle
#print axioms repeated_position_cycle_iff
#print axioms primitive_position_cycle_iff
#print axioms base_four_source_prefix
#print axioms base_four_actual_prefix
#print axioms source_prefix_exists_iff
#print axioms actual_prefix_exists_iff

end P196.PaperRepeated101100Exterior
