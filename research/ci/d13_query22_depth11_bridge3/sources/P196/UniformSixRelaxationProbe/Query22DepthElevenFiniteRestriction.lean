import P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge

/-!
Restriction in the complementary direction for the frozen depth-eleven
predicate. The same original arrays supply every stored source cell and
every terminal A output. Only coordinates absent from the finite predicate
are replaced by the decoder's zero extension. The original finite bridge
is imported unchanged; no nested rule supplier is reproved here.
-/
namespace UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

open Query22DepthElevenFiniteBridge

def restrict (a l h : Nat → Nat → Nat) : Assignment :=
  fun j =>
    if j.val < 1365 then
      if j.val % 3 = 0 then a (j.val / 39) ((j.val / 3) % 13)
      else if j.val % 3 = 1 then l (j.val / 39) ((j.val / 3) % 13)
      else h (j.val / 39) ((j.val / 3) % 13)
    else a 35 (j.val - 1364)

private theorem source_index_properties (i d f : Nat)
    (hi : i < 35) (hd : d < 13) (hf : f < 3) :
    3*(13*i+d)+f < 1365 ∧
    (3*(13*i+d)+f)/39 = i ∧
    ((3*(13*i+d)+f)/3)%13 = d ∧
    (3*(13*i+d)+f)%3 = f := by
  have hq : (3*(13*i+d)+f)/3 = 13*i+d := by omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [hq]
  omega

theorem restriction_source_coordinates (a l h : Nat → Nat → Nat)
    (i d : Nat) (hi : i < 35) (hd : d < 13) :
    A (restrict a l h) i d = a i d ∧
    L (restrict a l h) i d = l i d ∧
    H (restrict a l h) i d = h i d := by
  rcases source_assignment_coordinates (restrict a l h) i d hi hd with
    ⟨ha, hl, hh⟩
  rcases source_index_properties i d 0 hi hd (by decide) with
    ⟨hz0, hr0, hd0, hf0⟩
  rcases source_index_properties i d 1 hi hd (by decide) with
    ⟨hz1, hr1, hd1, hf1⟩
  rcases source_index_properties i d 2 hi hd (by decide) with
    ⟨hz2, hr2, hd2, hf2⟩
  have hn10 : (3*(13*i+d)+1)%3 ≠ 0 := by omega
  have hn20 : (3*(13*i+d)+2)%3 ≠ 0 := by omega
  have hn21 : (3*(13*i+d)+2)%3 ≠ 1 := by omega
  refine ⟨ha.trans ?_, hl.trans ?_, hh.trans ?_⟩
  · simp only [Nat.add_zero] at hz0 hr0 hd0 hf0
    simp only [restrict, if_pos hz0, if_pos hf0, hr0, hd0]
  · simp only [restrict, if_pos hz1, if_neg hn10, if_pos hf1, hr1, hd1]
  · simp only [restrict, if_pos hz2, if_neg hn20, if_neg hn21, hr2, hd2]

theorem restriction_terminal_coordinate (a l h : Nat → Nat → Nat)
    (d : Nat) (hd : 1 ≤ d) (hu : d ≤ 11) :
    A (restrict a l h) 35 d = a 35 d := by
  have he := (terminal_assignment_coordinates (restrict a l h) d hd hu).1
  have hn : ¬(1364+d < 1365) := by omega
  have hs : 1364+d-1364=d := by omega
  exact he.trans (by simp only [restrict, if_neg hn, hs])

theorem restriction_output_coordinate (a l h : Nat → Nat → Nat)
    (i d : Nat) (hi : i ≤ 35) (hd : 1 ≤ d) (hu : d ≤ 11) :
    A (restrict a l h) i d = a i d := by
  by_cases hs : i < 35
  · exact (restriction_source_coordinates a l h i d hs (by omega)).1
  · have he : i=35 := by omega
    subst i
    exact restriction_terminal_coordinate a l h d hd hu

private theorem source_a (a l h : Nat → Nat → Nat)
    (i d : Nat) (hi : i ≤ 34) (hd : d ≤ 12) :
    A (restrict a l h) i d = a i d :=
  (restriction_source_coordinates a l h i d (by omega) (by omega)).1

private theorem source_l (a l h : Nat → Nat → Nat)
    (i d : Nat) (hi : i ≤ 34) (hd : d ≤ 12) :
    L (restrict a l h) i d = l i d :=
  (restriction_source_coordinates a l h i d (by omega) (by omega)).2.1

private theorem source_h (a l h : Nat → Nat → Nat)
    (i d : Nat) (hi : i ≤ 34) (hd : d ≤ 12) :
    H (restrict a l h) i d = h i d :=
  (restriction_source_coordinates a l h i d (by omega) (by omega)).2.2

theorem pointwise_of_rules_and_boundary {a l h : Nat → Nat → Nat}
    (r : Query22ThirdObservedLapTenthRules.Rules a l h)
    (extra : Query22ShiftedTenthBoundary.Boundary a l h) :
    Pointwise a l h 34 11 := by
  refine ⟨r.bounds, ?_, ?_, ?_, ?_⟩
  · intro i hi d hp hu
    by_cases hs : d ≤ 9
    · exact r.low i hi d hp hs
    · have he : d=10 := by omega
      subst d
      exact extra.low10 i hi
  · intro i hi d hp hu
    by_cases hs : d ≤ 10
    · exact r.high i hi d hp hs
    · have he : d=11 := by omega
      subst d
      exact extra.high11 i hi
  · intro i hi heven d hp hu
    by_cases hs : d ≤ 10
    · exact r.even i hi heven d hp hs
    · have he : d=11 := by omega
      subst d
      exact extra.even11 i hi heven
  · intro i hi hodd d hp hu
    by_cases hs : d ≤ 10
    · exact r.odd i (by omega) hodd d hp hs
    · have he : d=11 := by omega
      subst d
      exact extra.odd11 i (by omega) hodd

private theorem row36_cases (i : Nat) (hi : i < 36) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 := by
  omega

private theorem row35_cases (i : Nat) (hi : i < 35) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 := by
  omega

private theorem depth3_cases (d : Nat) (hd : d < 3) : d=0 ∨ d=1 ∨ d=2 := by
  omega

private theorem restricted_value_records {a l h : Nat → Nat → Nat}
    (values : Query22ThirdObservedLapTenthRules.Values a)
    (i : Fin 36) (d : Fin 3) :
    Record.Holds (restrict a l h) (.value i d) := by
  rcases i with ⟨i, hi⟩
  rcases d with ⟨d, hd⟩
  rcases row36_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases depth3_cases d hd with rfl | rfl | rfl
  · exact (restriction_output_coordinate a l h 0 1 (by decide) (by decide) (by decide)).trans values.1.1
  · exact (restriction_output_coordinate a l h 0 2 (by decide) (by decide) (by decide)).trans values.1.2.1
  · exact (restriction_output_coordinate a l h 0 3 (by decide) (by decide) (by decide)).trans values.1.2.2.1
  · exact (restriction_output_coordinate a l h 1 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.1
  · exact (restriction_output_coordinate a l h 1 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 1 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 2 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 2 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 2 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 3 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 3 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 3 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 4 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 4 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 4 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 5 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 5 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 5 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 6 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 6 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 6 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 7 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 7 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 7 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 8 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 8 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 8 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 9 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 9 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 9 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 10 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 10 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 10 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 11 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 11 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 11 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 12 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 12 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 12 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 13 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 13 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 13 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 14 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 14 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 14 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 15 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 15 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 15 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 16 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 16 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 16 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 17 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 17 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 17 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 18 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 18 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 18 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 19 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 19 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 19 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 20 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 20 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 20 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 21 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 21 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 21 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 22 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 22 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 22 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 23 1 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 23 2 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 23 3 (by decide) (by decide) (by decide)).trans values.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact (restriction_output_coordinate a l h 24 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 24 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 24 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 25 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 25 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 25 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 26 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 26 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 26 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 27 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 27 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 27 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 28 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 28 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 28 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 29 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 29 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 29 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 30 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 30 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 30 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 31 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 31 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 31 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 32 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 32 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 32 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 33 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 33 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 33 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 34 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 34 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 34 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 35 1 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 35 2 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (restriction_output_coordinate a l h 35 3 (by decide) (by decide) (by decide)).trans values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem restricted_inlet_records {a l h : Nat → Nat → Nat}
    (inlets : Query22ThirdObservedLapTenthRules.Inlets l)
    (i : Fin 35) (d : Fin 3) :
    Record.Holds (restrict a l h) (.inlet i d) := by
  rcases i with ⟨i, hi⟩
  rcases d with ⟨d, hd⟩
  rcases row35_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases depth3_cases d hd with rfl | rfl | rfl
  · exact (source_l a l h 0 1 (by decide) (by decide)).trans inlets.1.1
  · exact (source_l a l h 0 2 (by decide) (by decide)).trans inlets.1.2.1
  · exact (source_l a l h 0 3 (by decide) (by decide)).trans inlets.1.2.2.1
  · exact (source_l a l h 1 1 (by decide) (by decide)).trans inlets.1.2.2.2.1
  · exact (source_l a l h 1 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.1
  · exact (source_l a l h 1 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.1
  · exact (source_l a l h 2 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.1
  · exact (source_l a l h 2 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.1
  · exact (source_l a l h 2 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 3 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 3 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 3 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 4 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 4 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 4 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 5 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 5 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 5 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 6 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 6 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 6 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 7 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 7 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 7 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 8 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 8 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 8 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 9 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 9 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 9 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 10 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 10 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 10 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 11 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 11 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 11 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 12 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 12 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 12 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 13 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 13 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 13 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 14 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 14 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 14 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 15 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 15 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 15 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 16 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 16 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 16 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 17 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 17 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 17 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 18 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 18 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 18 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 19 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 19 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 19 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 20 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 20 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 20 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 21 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 21 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 21 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 22 1 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 22 2 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 22 3 (by decide) (by decide)).trans inlets.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact (source_l a l h 23 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 23 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 23 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 24 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 24 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 24 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 25 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 25 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 25 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 26 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 26 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 26 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 27 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 27 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 27 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 28 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 28 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 28 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 29 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 29 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 29 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 30 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 30 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 30 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 31 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 31 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 31 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 32 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 32 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 32 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 33 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 33 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 33 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 34 1 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 34 2 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (source_l a l h 34 3 (by decide) (by decide)).trans inlets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem rules_to_satisfies {a l h : Nat → Nat → Nat}
    (r : Query22ThirdObservedLapTenthRules.Rules a l h)
    (extra : Query22ShiftedTenthBoundary.Boundary a l h)
    (values : Query22ThirdObservedLapTenthRules.Values a)
    (inlets : Query22ThirdObservedLapTenthRules.Inlets l) :
    Satisfies (restrict a l h) := by
  have p := pointwise_of_rules_and_boundary r extra
  intro c
  cases c with
  | bound f i d =>
    have hi : i.val ≤ 34 := by have hi' := i.isLt; omega
    have eqs := restriction_source_coordinates a l h i.val d.val i.isLt d.isLt
    have hb := p.bounds i.val hi d.val
    cases f with
    | coefficient =>
      change A (restrict a l h) i.val d.val ≤ 18
      rw [eqs.1]
      exact hb.1
    | low =>
      change L (restrict a l h) i.val d.val ≤ 1
      rw [eqs.2.1]
      exact hb.2.1
    | high =>
      change H (restrict a l h) i.val d.val ≤ 1
      rw [eqs.2.2]
      exact hb.2.2
  | natural d =>
    exact Nat.zero_le _
  | low i d =>
    have hi : i.val ≤ 34 := by have hi' := i.isLt; omega
    have hd : d.val+1 < 11 := by have hd' := d.isLt; omega
    change L (restrict a l h) i.val (d.val+1) =
      (A (restrict a l h) i.val (d.val+1+1) +
        L (restrict a l h) i.val (d.val+1+1))/10
    rw [source_l a l h i.val (d.val+1) hi (by omega),
      source_a a l h i.val (d.val+1+1) hi (by omega),
      source_l a l h i.val (d.val+1+1) hi (by omega)]
    exact p.low i.val hi (d.val+1) (by omega) hd
  | high i d =>
    have hi : i.val ≤ 34 := by have hi' := i.isLt; omega
    have hd : d.val+1 ≤ 11 := by have hd' := d.isLt; omega
    change H (restrict a l h) i.val (d.val+1) =
      (A (restrict a l h) i.val (d.val+1) +
        H (restrict a l h) i.val (d.val+1-1))/10
    rw [source_h a l h i.val (d.val+1) hi (by omega),
      source_a a l h i.val (d.val+1) hi (by omega),
      source_h a l h i.val (d.val+1-1) hi (by omega)]
    exact p.high i.val hi (d.val+1) (by omega) hd
  | update i d =>
    have hi : i.val ≤ 34 := by have hi' := i.isLt; omega
    have hd : d.val+1 ≤ 11 := by have hd' := d.isLt; omega
    by_cases he : i.val%2=0
    · simp only [Record.Holds, if_pos he]
      simp only [restriction_output_coordinate a l h (i.val+1) (d.val+1)
          (by omega) (by omega) hd,
        source_a a l h i.val (d.val+1) hi (by omega),
        source_l a l h i.val (d.val+1) hi (by omega),
        source_a a l h i.val (d.val+1+1) hi (by omega),
        source_h a l h i.val (d.val+1) hi (by omega)]
      exact p.even i.val hi he (d.val+1) (by omega) hd
    · have hodd : i.val%2=1 := by omega
      have ho : i.val<34 := by omega
      simp only [Record.Holds, if_neg he]
      simp only [restriction_output_coordinate a l h (i.val+1) (d.val+1)
          (by omega) (by omega) hd,
        source_a a l h i.val (d.val+1) hi (by omega),
        source_l a l h i.val (d.val+1) hi (by omega),
        source_h a l h i.val (d.val+1-1) hi (by omega)]
      exact p.odd i.val ho hodd (d.val+1) (by omega) hd
  | value i d =>
    exact restricted_value_records values i d
  | inlet i d =>
    exact restricted_inlet_records inlets i d

theorem rules_to_checks {a l h : Nat → Nat → Nat}
    (r : Query22ThirdObservedLapTenthRules.Rules a l h)
    (extra : Query22ShiftedTenthBoundary.Boundary a l h)
    (values : Query22ThirdObservedLapTenthRules.Values a)
    (inlets : Query22ThirdObservedLapTenthRules.Inlets l) :
    Checks (restrict a l h) :=
  (checks_iff_satisfies _).mpr (rules_to_satisfies r extra values inlets)

theorem observed_rules_iff_finite :
    (∃ a l h : Nat → Nat → Nat,
      Query22ThirdObservedLapTenthRules.Rules a l h ∧
      Query22ShiftedTenthBoundary.Boundary a l h ∧
      Query22ThirdObservedLapTenthRules.Values a ∧
      Query22ThirdObservedLapTenthRules.Inlets l) ↔
    ∃ x : Assignment, Checks x := by
  constructor
  · rintro ⟨a, l, h, hr, hb, hv, hl⟩
    exact ⟨restrict a l h, rules_to_checks hr hb hv hl⟩
  · rintro ⟨x, hc⟩
    exact ⟨A x, L x, H x, checked_records_to_observed_rules hc⟩

theorem finite_exclusion_implies_observed_rules_exclusion
    (excluded : ∀ x : Assignment, ¬ Checks x) :
    ∀ a l h : Nat → Nat → Nat,
      Query22ThirdObservedLapTenthRules.Rules a l h →
      Query22ShiftedTenthBoundary.Boundary a l h →
      Query22ThirdObservedLapTenthRules.Values a →
      Query22ThirdObservedLapTenthRules.Inlets l → False := by
  intro a l h hr hb hv hl
  exact excluded (restrict a l h) (rules_to_checks hr hb hv hl)

end UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction

#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.restriction_source_coordinates
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.restriction_terminal_coordinate
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.restriction_output_coordinate
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.pointwise_of_rules_and_boundary
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.rules_to_satisfies
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.rules_to_checks
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.observed_rules_iff_finite
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction.finite_exclusion_implies_observed_rules_exclusion
