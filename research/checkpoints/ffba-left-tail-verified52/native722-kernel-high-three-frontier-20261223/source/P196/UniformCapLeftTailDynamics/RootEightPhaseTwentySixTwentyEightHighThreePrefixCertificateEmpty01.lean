import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03

/-! Source-only partition of the existing d2dd6619 certificate.
Only declaration placement and required helper visibility change.
All original proof bodies, finite facts, and resource limits are literal. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighThreePrefixRows

theorem hi3_empty_0 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 0 0
    [] (fun _ => False) hi3_step_0 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_0

theorem hi3_empty_1 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 1 1
    [] (fun _ => False) hi3_step_1 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_1

theorem hi3_empty_2 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 0 1 0 1
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_2 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_2

theorem hi3_empty_3 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_3 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_3

theorem hi3_empty_4 (tail : List Nat) :
    PrefixPortCover ([1,1,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_2 ([]++tail)
  · exact hi3_empty_3 ([11]++tail)

#print axioms hi3_empty_4

theorem hi3_empty_5 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_5 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_5

theorem hi3_empty_6 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_6 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_6

theorem hi3_empty_7 (tail : List Nat) :
    PrefixPortCover ([11,0]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([0]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_5 ([]++tail)
  · exact hi3_empty_6 ([]++tail)

#print axioms hi3_empty_7

theorem hi3_empty_8 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_8 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_8

theorem hi3_empty_9 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_9 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_9

theorem hi3_empty_10 (tail : List Nat) :
    PrefixPortCover ([11,0]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([0]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_8 ([]++tail)
  · exact hi3_empty_9 ([]++tail)

#print axioms hi3_empty_10

theorem hi3_empty_11 (tail : List Nat) :
    PrefixPortCover ([1,11,0]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,0]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_7 ([]++tail)
  · exact hi3_empty_10 ([]++tail)

#print axioms hi3_empty_11

theorem hi3_empty_12 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 2
    [] (fun _ => False) hi3_step_12 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_12

theorem hi3_empty_13 (tail : List Nat) :
    PrefixPortCover ([1,1,11,0]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,0]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_11 ([]++tail)
  · exact hi3_empty_12 ([11,0]++tail)

#print axioms hi3_empty_13

theorem hi3_empty_14 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 4
    [] (fun _ => False) hi3_step_14 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_14

theorem hi3_empty_15 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 5
    [] (fun _ => False) hi3_step_15 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_15

theorem hi3_empty_16 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_16

theorem hi3_empty_17 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 3
    [] (fun _ => False) hi3_step_17 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_17

theorem hi3_empty_18 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 4
    [] (fun _ => False) hi3_step_18 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_18

theorem hi3_empty_19 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_19

theorem hi3_empty_20 (tail : List Nat) :
    PrefixPortCover ([11,5,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,1]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_16 ([]++tail)
  · exact hi3_empty_19 ([]++tail)

#print axioms hi3_empty_20

theorem hi3_empty_21 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 4
    [] (fun _ => False) hi3_step_20 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_21

theorem hi3_empty_22 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 5
    [] (fun _ => False) hi3_step_21 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_22

theorem hi3_empty_23 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_23

theorem hi3_empty_24 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 3
    [] (fun _ => False) hi3_step_23 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_24

theorem hi3_empty_25 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 4
    [] (fun _ => False) hi3_step_24 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_25

theorem hi3_empty_26 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_24 ([]++tail)
  · exact hi3_empty_25 ([]++tail)

#print axioms hi3_empty_26

theorem hi3_empty_27 (tail : List Nat) :
    PrefixPortCover ([11,5,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,1]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_23 ([]++tail)
  · exact hi3_empty_26 ([]++tail)

#print axioms hi3_empty_27

theorem hi3_empty_28 (tail : List Nat) :
    PrefixPortCover ([1,11,5,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_20 ([]++tail)
  · exact hi3_empty_27 ([]++tail)

#print axioms hi3_empty_28

theorem hi3_empty_29 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_28 ([]++tail)
  · exact hi3_empty_12 ([11,5,1]++tail)

#print axioms hi3_empty_29

theorem hi3_empty_30 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 2
    [] (fun _ => False) hi3_step_26 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_30

theorem hi3_empty_31 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 3
    [] (fun _ => False) hi3_step_27 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_31

theorem hi3_empty_32 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 0 4
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_28 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_32

theorem hi3_empty_33 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_29 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_33

theorem hi3_empty_34 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_30 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_34

theorem hi3_empty_35 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_31 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_33 ([]++tail)
  · exact hi3_empty_34 ([]++tail)

#print axioms hi3_empty_35

theorem hi3_empty_36 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_32 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_36

theorem hi3_empty_37 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_33 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_37

theorem hi3_empty_38 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_34 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_36 ([]++tail)
  · exact hi3_empty_37 ([]++tail)

#print axioms hi3_empty_38

theorem hi3_empty_39 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_35 ([]++tail)
  · exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_39

theorem hi3_empty_40 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 2
    [] (fun _ => False) hi3_step_36 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_40

theorem hi3_empty_41 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_39 ([]++tail)
  · exact hi3_empty_40 ([11,14]++tail)

#print axioms hi3_empty_41

theorem hi3_empty_42 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_32 ([11,14]++tail)
  · exact hi3_empty_41 ([]++tail)

#print axioms hi3_empty_42

theorem hi3_empty_43 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 2
    [] (fun _ => False) hi3_step_38 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_43

theorem hi3_empty_44 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 3
    [] (fun _ => False) hi3_step_39 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_44

theorem hi3_empty_45 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 0 3
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_40 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_43 ([]++tail)
  · exact hi3_empty_44 ([]++tail)

#print axioms hi3_empty_45

theorem hi3_empty_46 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_41 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_46

theorem hi3_empty_47 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_42 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_47

theorem hi3_empty_48 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_46 ([]++tail)
  · exact hi3_empty_47 ([]++tail)

#print axioms hi3_empty_48

theorem hi3_empty_49 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_48 ([]++tail)

#print axioms hi3_empty_49

theorem hi3_empty_50 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 2
    [] (fun _ => False) hi3_step_44 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_50

theorem hi3_empty_51 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_49 ([]++tail)
  · exact hi3_empty_50 ([11,14]++tail)

#print axioms hi3_empty_51

theorem hi3_empty_52 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_45 ([11,14]++tail)
  · exact hi3_empty_51 ([]++tail)

#print axioms hi3_empty_52

theorem hi3_empty_53 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,14]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_42 ([]++tail)
  · exact hi3_empty_52 ([]++tail)

#print axioms hi3_empty_53

theorem hi3_empty_54 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 2
    [] (fun _ => False) hi3_step_46 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_54

theorem hi3_empty_55 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 3
    [] (fun _ => False) hi3_step_47 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_55

theorem hi3_empty_56 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 4
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_48 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_56

theorem hi3_empty_57 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_57

theorem hi3_empty_58 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 2
    [] (fun _ => False) hi3_step_50 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_58

theorem hi3_empty_59 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_57 ([]++tail)
  · exact hi3_empty_58 ([11,14]++tail)

#print axioms hi3_empty_59

theorem hi3_empty_60 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_56 ([11,14]++tail)
  · exact hi3_empty_59 ([]++tail)

#print axioms hi3_empty_60

theorem hi3_empty_61 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 2
    [] (fun _ => False) hi3_step_52 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_61

theorem hi3_empty_62 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 3
    [] (fun _ => False) hi3_step_53 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_62

theorem hi3_empty_63 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 0 3
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_54 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_63

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
