import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate

/-! Local five-prefix cycles, not actual word/orbit realization. -/
namespace P196.Direct196Nongrowth.NeighborFivePortCycles
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 32000000

def Edge (p q : Word) : Prop := q ∈ prefixPredecessors p
def cycleRoot : Word := [1,7,15,10,9]
def remainingRoots : List Word := [[1,7,15,10,6],[1,7,15,10,7],[1,7,15,10,8],[1,7,15,10,9],[1,7,15,11,4],[1,7,15,11,5],[1,7,15,11,6],[1,7,15,11,7],[1,7,15,11,8]]

private theorem tail_0 : BackPath Edge 0 [1,7,15,10,9] cycleRoot := by
  exact BackPath.refl _

private theorem tail_1 : BackPath Edge 1 [2,15,11,2,0] cycleRoot := by
  exact BackPath.step (q := [1,7,15,10,9]) (by unfold Edge; decide) tail_0

private theorem tail_2 : BackPath Edge 2 [5,11,3,5,1] cycleRoot := by
  exact BackPath.step (q := [2,15,11,2,0]) (by unfold Edge; decide) tail_1

private theorem tail_3 : BackPath Edge 3 [11,2,7,10,3] cycleRoot := by
  exact BackPath.step (q := [5,11,3,5,1]) (by unfold Edge; decide) tail_2

private theorem tail_4 : BackPath Edge 4 [2,4,9,8,4] cycleRoot := by
  exact BackPath.step (q := [11,2,7,10,3]) (by unfold Edge; decide) tail_3

private theorem tail_5 : BackPath Edge 5 [4,8,18,16,9] cycleRoot := by
  exact BackPath.step (q := [2,4,9,8,4]) (by unfold Edge; decide) tail_4

private theorem tail_6 : BackPath Edge 6 [8,17,17,14,0] cycleRoot := by
  exact BackPath.step (q := [4,8,18,16,9]) (by unfold Edge; decide) tail_5

private theorem tail_7 : BackPath Edge 7 [17,15,16,9,2] cycleRoot := by
  exact BackPath.step (q := [8,17,17,14,0]) (by unfold Edge; decide) tail_6

private theorem tail_8 : BackPath Edge 8 [8,14,13,6,12] cycleRoot := by
  exact BackPath.step (q := [17,15,16,9,2]) (by unfold Edge; decide) tail_7

private theorem tail_9 : BackPath Edge 9 [17,9,7,14,5] cycleRoot := by
  exact BackPath.step (q := [8,14,13,6,12]) (by unfold Edge; decide) tail_8

private theorem tail_10 : BackPath Edge 9 [17,9,7,14,4] cycleRoot := by
  exact BackPath.step (q := [8,14,13,6,12]) (by unfold Edge; decide) tail_8

private theorem tail_11 : BackPath Edge 10 [8,7,17,12,10] cycleRoot := by
  exact BackPath.step (q := [17,9,7,14,5]) (by unfold Edge; decide) tail_9

private theorem tail_12 : BackPath Edge 10 [8,7,17,12,9] cycleRoot := by
  exact BackPath.step (q := [17,9,7,14,4]) (by unfold Edge; decide) tail_10

private theorem tail_13 : BackPath Edge 11 [16,15,15,6,2] cycleRoot := by
  exact BackPath.step (q := [8,7,17,12,10]) (by unfold Edge; decide) tail_11

private theorem tail_14 : BackPath Edge 11 [16,15,15,5,9] cycleRoot := by
  exact BackPath.step (q := [8,7,17,12,9]) (by unfold Edge; decide) tail_12

private theorem tail_15 : BackPath Edge 12 [7,13,12,12,8] cycleRoot := by
  exact BackPath.step (q := [16,15,15,6,2]) (by unfold Edge; decide) tail_13

private theorem tail_16 : BackPath Edge 12 [7,13,12,11,14] cycleRoot := by
  exact BackPath.step (q := [16,15,15,5,9]) (by unfold Edge; decide) tail_14

private theorem tail_17 : BackPath Edge 13 [15,7,6,5,18] cycleRoot := by
  exact BackPath.step (q := [7,13,12,12,8]) (by unfold Edge; decide) tail_15

private theorem tail_18 : BackPath Edge 13 [15,7,6,4,9] cycleRoot := by
  exact BackPath.step (q := [7,13,12,11,14]) (by unfold Edge; decide) tail_16

private theorem tail_19 : BackPath Edge 14 [6,13,13,11,14] cycleRoot := by
  exact BackPath.step (q := [15,7,6,5,18]) (by unfold Edge; decide) tail_17

private theorem tail_20 : BackPath Edge 14 [6,13,13,10,13] cycleRoot := by
  exact BackPath.step (q := [15,7,6,4,9]) (by unfold Edge; decide) tail_18

private theorem tail_21 : BackPath Edge 14 [6,13,13,10,14] cycleRoot := by
  exact BackPath.step (q := [15,7,6,4,9]) (by unfold Edge; decide) tail_18

private theorem tail_22 : BackPath Edge 15 [13,7,8,4,9] cycleRoot := by
  exact BackPath.step (q := [6,13,13,11,14]) (by unfold Edge; decide) tail_19

private theorem tail_23 : BackPath Edge 15 [13,7,8,2,7] cycleRoot := by
  exact BackPath.step (q := [6,13,13,10,13]) (by unfold Edge; decide) tail_20

private theorem tail_24 : BackPath Edge 15 [13,7,8,2,8] cycleRoot := by
  exact BackPath.step (q := [6,13,13,10,13]) (by unfold Edge; decide) tail_20

private theorem tail_25 : BackPath Edge 15 [13,7,8,2,9] cycleRoot := by
  exact BackPath.step (q := [6,13,13,10,14]) (by unfold Edge; decide) tail_21

private theorem tail_26 : BackPath Edge 16 [4,11,15,12,14] cycleRoot := by
  exact BackPath.step (q := [13,7,8,4,9]) (by unfold Edge; decide) tail_22

private theorem tail_27 : BackPath Edge 16 [4,11,15,10,9] cycleRoot := by
  exact BackPath.step (q := [13,7,8,2,7]) (by unfold Edge; decide) tail_23

private theorem tail_28 : BackPath Edge 16 [4,11,15,10,10] cycleRoot := by
  exact BackPath.step (q := [13,7,8,2,8]) (by unfold Edge; decide) tail_24

private theorem tail_29 : BackPath Edge 16 [4,11,15,10,11] cycleRoot := by
  exact BackPath.step (q := [13,7,8,2,9]) (by unfold Edge; decide) tail_25

private theorem tail_30 : BackPath Edge 17 [9,3,12,6,9] cycleRoot := by
  exact BackPath.step (q := [4,11,15,12,14]) (by unfold Edge; decide) tail_26

private theorem tail_31 : BackPath Edge 17 [9,3,12,2,0] cycleRoot := by
  exact BackPath.step (q := [4,11,15,10,9]) (by unfold Edge; decide) tail_27

private theorem tail_32 : BackPath Edge 17 [9,3,12,2,1] cycleRoot := by
  exact BackPath.step (q := [4,11,15,10,10]) (by unfold Edge; decide) tail_28

private theorem tail_33 : BackPath Edge 17 [9,3,12,2,3] cycleRoot := by
  exact BackPath.step (q := [4,11,15,10,11]) (by unfold Edge; decide) tail_29

private theorem tail_34 : BackPath Edge 17 [9,3,12,2,4] cycleRoot := by
  exact BackPath.step (q := [4,11,15,10,11]) (by unfold Edge; decide) tail_29

private theorem tail_35 : BackPath Edge 18 [18,7,4,14,9] cycleRoot := by
  exact BackPath.step (q := [9,3,12,6,9]) (by unfold Edge; decide) tail_30

private theorem tail_36 : BackPath Edge 18 [18,7,4,5,0] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,0]) (by unfold Edge; decide) tail_31

private theorem tail_37 : BackPath Edge 18 [18,7,4,5,1] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,0]) (by unfold Edge; decide) tail_31

private theorem tail_38 : BackPath Edge 18 [18,7,4,5,2] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,1]) (by unfold Edge; decide) tail_32

private theorem tail_39 : BackPath Edge 18 [18,7,4,5,6] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,3]) (by unfold Edge; decide) tail_33

private theorem tail_40 : BackPath Edge 18 [18,7,4,5,7] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,3]) (by unfold Edge; decide) tail_33

private theorem tail_41 : BackPath Edge 18 [18,7,4,5,8] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,4]) (by unfold Edge; decide) tail_34

private theorem tail_42 : BackPath Edge 18 [18,7,4,5,9] cycleRoot := by
  exact BackPath.step (q := [9,3,12,2,4]) (by unfold Edge; decide) tail_34

private theorem tail_43 : BackPath Edge 19 [9,16,11,9,4] cycleRoot := by
  exact BackPath.step (q := [18,7,4,14,9]) (by unfold Edge; decide) tail_35

private theorem tail_44 : BackPath Edge 19 [9,16,11,9,5] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,0]) (by unfold Edge; decide) tail_36

private theorem tail_45 : BackPath Edge 19 [9,16,11,9,6] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,1]) (by unfold Edge; decide) tail_37

private theorem tail_46 : BackPath Edge 19 [9,16,11,9,7] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,2]) (by unfold Edge; decide) tail_38

private theorem tail_47 : BackPath Edge 19 [9,16,11,9,11] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,6]) (by unfold Edge; decide) tail_39

private theorem tail_48 : BackPath Edge 19 [9,16,11,9,12] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,7]) (by unfold Edge; decide) tail_40

private theorem tail_49 : BackPath Edge 19 [9,16,11,9,13] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,8]) (by unfold Edge; decide) tail_41

private theorem tail_50 : BackPath Edge 19 [9,16,11,9,14] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,9]) (by unfold Edge; decide) tail_42

private theorem tail_51 : BackPath Edge 19 [9,16,11,9,15] cycleRoot := by
  exact BackPath.step (q := [18,7,4,5,9]) (by unfold Edge; decide) tail_42

private theorem tail_52 : BackPath Edge 20 [10,6,9,1,14] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,4]) (by unfold Edge; decide) tail_43

private theorem tail_53 : BackPath Edge 20 [10,6,9,1,15] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,5]) (by unfold Edge; decide) tail_44

private theorem tail_54 : BackPath Edge 20 [10,6,9,1,16] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,6]) (by unfold Edge; decide) tail_45

private theorem tail_55 : BackPath Edge 20 [10,6,9,1,17] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,7]) (by unfold Edge; decide) tail_46

private theorem tail_56 : BackPath Edge 20 [10,6,9,2,2] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,11]) (by unfold Edge; decide) tail_47

private theorem tail_57 : BackPath Edge 20 [10,6,9,2,3] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,12]) (by unfold Edge; decide) tail_48

private theorem tail_58 : BackPath Edge 20 [10,6,9,2,4] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,13]) (by unfold Edge; decide) tail_49

private theorem tail_59 : BackPath Edge 20 [10,6,9,2,5] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,14]) (by unfold Edge; decide) tail_50

private theorem tail_60 : BackPath Edge 20 [10,6,9,2,6] cycleRoot := by
  exact BackPath.step (q := [9,16,11,9,15]) (by unfold Edge; decide) tail_51

private theorem tail_61 : BackPath Edge 21 [1,7,15,10,6] cycleRoot := by
  exact BackPath.step (q := [10,6,9,1,14]) (by unfold Edge; decide) tail_52

private theorem tail_62 : BackPath Edge 21 [1,7,15,10,7] cycleRoot := by
  exact BackPath.step (q := [10,6,9,1,15]) (by unfold Edge; decide) tail_53

private theorem tail_63 : BackPath Edge 21 [1,7,15,10,8] cycleRoot := by
  exact BackPath.step (q := [10,6,9,1,16]) (by unfold Edge; decide) tail_54

private theorem tail_64 : BackPath Edge 21 [1,7,15,11,4] cycleRoot := by
  exact BackPath.step (q := [10,6,9,2,2]) (by unfold Edge; decide) tail_56

private theorem tail_65 : BackPath Edge 21 [1,7,15,11,5] cycleRoot := by
  exact BackPath.step (q := [10,6,9,2,3]) (by unfold Edge; decide) tail_57

private theorem tail_66 : BackPath Edge 21 [1,7,15,11,6] cycleRoot := by
  exact BackPath.step (q := [10,6,9,2,4]) (by unfold Edge; decide) tail_58

private theorem tail_67 : BackPath Edge 21 [1,7,15,11,7] cycleRoot := by
  exact BackPath.step (q := [10,6,9,2,5]) (by unfold Edge; decide) tail_59

private theorem tail_68 : BackPath Edge 21 [1,7,15,11,8] cycleRoot := by
  exact BackPath.step (q := [10,6,9,2,6]) (by unfold Edge; decide) tail_60

theorem cycle_path : BackPath Edge 21 cycleRoot cycleRoot := by
  exact BackPath.step (q := [10,6,9,1,17]) (by unfold Edge; decide) tail_55

theorem checked_remaining_paths : ∀ p ∈ remainingRoots,
    ∃ n, n ≤ 21 ∧ BackPath Edge n p cycleRoot := by
  intro p hp
  simp only [remainingRoots, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨21, by decide, tail_61⟩
  · exact ⟨21, by decide, tail_62⟩
  · exact ⟨21, by decide, tail_63⟩
  · exact ⟨0, by decide, tail_0⟩
  · exact ⟨21, by decide, tail_64⟩
  · exact ⟨21, by decide, tail_65⟩
  · exact ⟨21, by decide, tail_66⟩
  · exact ⟨21, by decide, tail_67⟩
  · exact ⟨21, by decide, tail_68⟩

theorem no_checked_rank_on_remaining (tree : RankTree)
    (hrows : CheckedRows tree prefixPredecessors) :
    ∀ p ∈ remainingRoots, lookup tree p = none := by
  have hroot : lookup tree cycleRoot = none := by
    cases hlookup : lookup tree cycleRoot with
    | none => rfl
    | some r =>
      obtain ⟨s, hs, hbound⟩ := backPath_rank hrows (fun _ _ h => h) cycle_path hlookup
      have heq : s = r := Option.some.inj (hs.symm.trans hlookup)
      omega
  intro p hp
  cases hlookup : lookup tree p with
  | none => rfl
  | some r =>
    obtain ⟨n, _hn, hpath⟩ := checked_remaining_paths p hp
    obtain ⟨s, hs, _hbound⟩ := backPath_rank hrows (fun _ _ h => h) hpath hlookup
    rw [hroot] at hs
    contradiction

#print axioms cycle_path
#print axioms checked_remaining_paths
#print axioms no_checked_rank_on_remaining
end P196.Direct196Nongrowth.NeighborFivePortCycles
