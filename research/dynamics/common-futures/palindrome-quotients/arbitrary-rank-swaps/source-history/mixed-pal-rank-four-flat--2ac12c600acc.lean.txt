import SingletonRelay
namespace Fusion196.MixedPalRankFourFlat
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def opp : State := ⟨0,0,1,-1,true⟩
def matched : State := ⟨0,1,1,-1,true⟩
def v (a b : Nat) : Word := ⟨[1,0] ++ List.replicate a 9 ++ [18] ++ List.replicate b 17, none⟩
def y (a b : Nat) : Word := ⟨[2,1] ++ List.replicate a 9 ++ [17] ++ List.replicate b 16, none⟩
def m (a b : Nat) : Word := ⟨[4,3] ++ List.replicate a 9 ++ [15] ++ List.replicate b 14, none⟩
def z (a b : Nat) : Word := ⟨[8,7] ++ List.replicate a 9 ++ [11] ++ List.replicate b 10, none⟩

theorem headV : Walk (initial 0) opp [1,0] [2,1] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem headY : Walk (initial 0) opp [2,1] [4,3] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem headM : Walk (initial 0) opp [4,3] [8,7] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem stock9 : Walk opp opp [9] [9] :=
  check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem markerV : Walk opp matched [18] [17] :=
  check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)
theorem markerY : Walk opp matched [17] [15] :=
  check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)
theorem markerM : Walk opp matched [15] [11] :=
  check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopV : Walk matched matched [17] [16] :=
  check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopY : Walk matched matched [16] [14] :=
  check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopM : Walk matched matched [14] [10] :=
  check_sound _ _ _ _ (([30] : List Nat).map (decode 0)) (by decide +kernel)

theorem copiesOne (d n : Nat) : copies [d] n = List.replicate n d := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,ih,List.replicate_succ]

theorem stepV (a b : Nat) : CompleteStep (v a b) (y a b) := by
  have h := appendWalk (appendWalk (appendWalk headV (repeatWalk stock9 a)) markerV) (repeatWalk loopV b)
  refine ⟨0,matched,(y a b).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [v,y,copiesOne,List.append_assoc] using h
  · change Terminal matched none
    decide +kernel
  · have he : terminalExtra matched none = none := by decide +kernel
    simp only [v,y,he,Option.toList_none,List.append_nil]
  · change terminalCenter matched none = none
    decide +kernel

theorem stepY (a b : Nat) : CompleteStep (y a b) (m a b) := by
  have h := appendWalk (appendWalk (appendWalk headY (repeatWalk stock9 a)) markerY) (repeatWalk loopY b)
  refine ⟨0,matched,(m a b).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [y,m,copiesOne,List.append_assoc] using h
  · change Terminal matched none
    decide +kernel
  · have he : terminalExtra matched none = none := by decide +kernel
    simp only [y,m,he,Option.toList_none,List.append_nil]
  · change terminalCenter matched none = none
    decide +kernel

theorem stepM (a b : Nat) : CompleteStep (m a b) (z a b) := by
  have h := appendWalk (appendWalk (appendWalk headM (repeatWalk stock9 a)) markerM) (repeatWalk loopM b)
  refine ⟨0,matched,(z a b).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [m,z,copiesOne,List.append_assoc] using h
  · change Terminal matched none
    decide +kernel
  · have he : terminalExtra matched none = none := by decide +kernel
    simp only [m,z,he,Option.toList_none,List.append_nil]
  · change terminalCenter matched none = none
    decide +kernel

theorem safe_v (a b : Nat) : ∃ q, q∈(v a b).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨18,?_,by decide,by decide⟩
  simp [v]
theorem safe_y (a b : Nat) : ∃ q, q∈(y a b).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨17,?_,by decide,by decide⟩
  simp [y]
theorem safe_m (a b : Nat) : ∃ q, q∈(m a b).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨15,?_,by decide,by decide⟩
  simp [m]

#print axioms stepV
#print axioms stepY
#print axioms stepM
#print axioms safe_v
#print axioms safe_y
#print axioms safe_m
end Fusion196.MixedPalRankFourFlat
