import P196.W20ScalarT240.Terminal57FiveHighSixthForwardAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra

namespace W20ScalarT240.Terminal55SevenForwardJoin
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def x57 (v u s beta : Nat) : Nat := Terminal55SevenSixth.fifth57 v u ((s+beta)/10)
def k57 (u s beta : Nat) : Nat := Terminal55SevenSeventh.sixth57 u s beta

def table3 : List (List Nat) :=
  [[0,1,3,4,5,6,8,10,12,13,14,15,17],[0,1,2,3,10,11,12],[0,1,2,3,4,5,6,10,11,12,13,14,15],[0,1,4,5,6,7,8,9,10,13,14,15,16,17,18],[0,3,4,5,6,7,9,12,13,14,15,16,18],[4,5,6,7,8,9,13,14,15,16,17,18],[3,12],[],[],[],[0,1,2,3,9,10,11,12],[0,1,2,3,4,5,6,9,10,11,12,13,14,15],[0,1,4,5,6,7,8,9,10,13,14,15,16,17,18],[0,3,4,5,6,7,9,12,13,14,15,16,18],[4,5,6,7,8,13,14,15,16,17,18],[3,12],[],[],[]]
def table7 : List (List Nat) :=
  [[],[],[7,8,9,16,17,18],[1,6,7,8,9,10,15,16,17,18],[8,9,17,18],[0,1,7,8,9,10,16,17,18],[1,2,10,11],[0,2,11],[1,10],[0,1,2,5,6,7,9,12,13,16,17,18],[],[7,8,16,17,18],[1,6,7,8,10,15,16,17,18],[8,17,18],[0,1,7,8,9,10,16,17,18],[1,2,9,10,11],[0,2,9,11],[1,9,10],[0,1,2,5,6,7,9,10,11,14,15,16]]

def Joint (v u s : Nat) : Prop :=
  (v=3 ∧ s∈table3.getD u []) ∨ (v=7 ∧ s∈table7.getD u [])

private def Gate (v : Nat) (u s : Fin 19) (beta gamma : Fin 2) : Prop :=
  Terminal55SevenSixth.IncomingBounds v u.val ((k57 u.val s.val beta.val+gamma.val)/10) →
  Terminal57FiveHighSixthForward.Allowed (10+v) (x57 v u.val s.val beta.val)
    (k57 u.val s.val beta.val) → Joint v u.val s.val

set_option synthInstance.maxSize 8192 in
private noncomputable instance (v : Nat) (u s : Fin 19) (beta gamma : Fin 2) :
    Decidable (Gate v u s beta gamma) := by
  unfold Gate Terminal55SevenSixth.IncomingBounds Terminal55SevenSixth.ThirteenBounds
    Terminal55SevenSixth.SeventeenBounds Terminal57FiveHighSixthForward.Allowed Joint
  infer_instance

private theorem cell3_0 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 0 s beta gamma := by
  decide +kernel

private theorem cell3_1 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 1 s beta gamma := by
  decide +kernel

private theorem cell3_2 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 2 s beta gamma := by
  decide +kernel

private theorem cell3_3 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 3 s beta gamma := by
  decide +kernel

private theorem cell3_4 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 4 s beta gamma := by
  decide +kernel

private theorem cell3_5 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 5 s beta gamma := by
  decide +kernel

private theorem cell3_6 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 6 s beta gamma := by
  decide +kernel

private theorem cell3_7 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 7 s beta gamma := by
  decide +kernel

private theorem cell3_8 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 8 s beta gamma := by
  decide +kernel

private theorem cell3_9 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 9 s beta gamma := by
  decide +kernel

private theorem cell3_10 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 10 s beta gamma := by
  decide +kernel

private theorem cell3_11 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 11 s beta gamma := by
  decide +kernel

private theorem cell3_12 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 12 s beta gamma := by
  decide +kernel

private theorem cell3_13 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 13 s beta gamma := by
  decide +kernel

private theorem cell3_14 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 14 s beta gamma := by
  decide +kernel

private theorem cell3_15 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 15 s beta gamma := by
  decide +kernel

private theorem cell3_16 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 16 s beta gamma := by
  decide +kernel

private theorem cell3_17 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 17 s beta gamma := by
  decide +kernel

private theorem cell3_18 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 18 s beta gamma := by
  decide +kernel

private theorem cells3 : ∀ u s : Fin 19, ∀ beta gamma : Fin 2, Gate 3 u s beta gamma := by
  intro u s beta gamma
  have hxs : u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ u.val=3 ∨ u.val=4 ∨ u.val=5 ∨ u.val=6 ∨ u.val=7 ∨ u.val=8 ∨ u.val=9 ∨ u.val=10 ∨ u.val=11 ∨ u.val=12 ∨ u.val=13 ∨ u.val=14 ∨ u.val=15 ∨ u.val=16 ∨ u.val=17 ∨ u.val=18 := by omega
  rcases hxs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hu : u=(0:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_0 s beta gamma
  · have hu : u=(1:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_1 s beta gamma
  · have hu : u=(2:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_2 s beta gamma
  · have hu : u=(3:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_3 s beta gamma
  · have hu : u=(4:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_4 s beta gamma
  · have hu : u=(5:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_5 s beta gamma
  · have hu : u=(6:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_6 s beta gamma
  · have hu : u=(7:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_7 s beta gamma
  · have hu : u=(8:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_8 s beta gamma
  · have hu : u=(9:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_9 s beta gamma
  · have hu : u=(10:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_10 s beta gamma
  · have hu : u=(11:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_11 s beta gamma
  · have hu : u=(12:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_12 s beta gamma
  · have hu : u=(13:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_13 s beta gamma
  · have hu : u=(14:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_14 s beta gamma
  · have hu : u=(15:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_15 s beta gamma
  · have hu : u=(16:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_16 s beta gamma
  · have hu : u=(17:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_17 s beta gamma
  · have hu : u=(18:Fin 19) := Fin.ext h
    rw [hu]
    exact cell3_18 s beta gamma

private theorem cell7_0 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 0 s beta gamma := by
  decide +kernel

private theorem cell7_1 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 1 s beta gamma := by
  decide +kernel

private theorem cell7_2 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 2 s beta gamma := by
  decide +kernel

private theorem cell7_3 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 3 s beta gamma := by
  decide +kernel

private theorem cell7_4 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 4 s beta gamma := by
  decide +kernel

private theorem cell7_5 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 5 s beta gamma := by
  decide +kernel

private theorem cell7_6 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 6 s beta gamma := by
  decide +kernel

private theorem cell7_7 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 7 s beta gamma := by
  decide +kernel

private theorem cell7_8 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 8 s beta gamma := by
  decide +kernel

private theorem cell7_9 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 9 s beta gamma := by
  decide +kernel

private theorem cell7_10 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 10 s beta gamma := by
  decide +kernel

private theorem cell7_11 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 11 s beta gamma := by
  decide +kernel

private theorem cell7_12 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 12 s beta gamma := by
  decide +kernel

private theorem cell7_13 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 13 s beta gamma := by
  decide +kernel

private theorem cell7_14 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 14 s beta gamma := by
  decide +kernel

private theorem cell7_15 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 15 s beta gamma := by
  decide +kernel

private theorem cell7_16 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 16 s beta gamma := by
  decide +kernel

private theorem cell7_17 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 17 s beta gamma := by
  decide +kernel

private theorem cell7_18 : ∀ s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 18 s beta gamma := by
  decide +kernel

private theorem cells7 : ∀ u s : Fin 19, ∀ beta gamma : Fin 2, Gate 7 u s beta gamma := by
  intro u s beta gamma
  have hxs : u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ u.val=3 ∨ u.val=4 ∨ u.val=5 ∨ u.val=6 ∨ u.val=7 ∨ u.val=8 ∨ u.val=9 ∨ u.val=10 ∨ u.val=11 ∨ u.val=12 ∨ u.val=13 ∨ u.val=14 ∨ u.val=15 ∨ u.val=16 ∨ u.val=17 ∨ u.val=18 := by omega
  rcases hxs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hu : u=(0:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_0 s beta gamma
  · have hu : u=(1:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_1 s beta gamma
  · have hu : u=(2:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_2 s beta gamma
  · have hu : u=(3:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_3 s beta gamma
  · have hu : u=(4:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_4 s beta gamma
  · have hu : u=(5:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_5 s beta gamma
  · have hu : u=(6:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_6 s beta gamma
  · have hu : u=(7:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_7 s beta gamma
  · have hu : u=(8:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_8 s beta gamma
  · have hu : u=(9:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_9 s beta gamma
  · have hu : u=(10:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_10 s beta gamma
  · have hu : u=(11:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_11 s beta gamma
  · have hu : u=(12:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_12 s beta gamma
  · have hu : u=(13:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_13 s beta gamma
  · have hu : u=(14:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_14 s beta gamma
  · have hu : u=(15:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_15 s beta gamma
  · have hu : u=(16:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_16 s beta gamma
  · have hu : u=(17:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_17 s beta gamma
  · have hu : u=(18:Fin 19) := Fin.ext h
    rw [hu]
    exact cell7_18 s beta gamma

theorem certificate (v : Nat) (u s : Fin 19) (beta gamma : Fin 2)
    (hv : v=3 ∨ v=7)
    (incoming : Terminal55SevenSixth.IncomingBounds v u.val
      ((k57 u.val s.val beta.val+gamma.val)/10))
    (forward : Terminal57FiveHighSixthForward.Allowed (10+v) (x57 v u.val s.val beta.val)
      (k57 u.val s.val beta.val)) : Joint v u.val s.val := by
  rcases hv with rfl | rfl
  · exact cells3 u s beta gamma incoming forward
  · exact cells7 u s beta gamma incoming forward

#print axioms certificate

theorem thirteen_boundary (u s : Nat) (h : Joint 3 u s) (hu : u=6 ∨ u=15) :
    s=3 ∨ s=12 := by
  rcases hu with rfl | rfl
  all_goals simpa [Joint,table3] using h

#print axioms thirteen_boundary

theorem seventeen_seven (s : Nat) (h : Joint 7 7 s) : s=0 ∨ s=2 ∨ s=11 := by
  simpa [Joint,table7] using h

theorem seventeen_eight (s : Nat) (h : Joint 7 8 s) : s=1 ∨ s=10 := by
  simpa [Joint,table7] using h

#print axioms seventeen_seven
#print axioms seventeen_eight

def Nine (v u : Nat) : Prop :=
  (v=3 ∧ u∈[3,4,5,10,11,12,13]) ∨ (v=7 ∧ u∈[2,3,4,5,9,14,15,16,17,18])

private noncomputable instance (v u s : Nat) : Decidable (Joint v u s) := by
  unfold Joint
  infer_instance
private noncomputable instance (v u : Nat) : Decidable (Nine v u) := by
  unfold Nine
  infer_instance

private theorem nine3 : ∀ u : Fin 19, Joint 3 u.val 9 → Nine 3 u.val := by
  decide +kernel
private theorem nine7 : ∀ u : Fin 19, Joint 7 u.val 9 → Nine 7 u.val := by
  decide +kernel

theorem nine_values (v : Nat) (u : Fin 19) (hv : v=3 ∨ v=7)
    (h : Joint v u.val 9) : Nine v u.val := by
  rcases hv with rfl | rfl
  · exact nine3 u h
  · exact nine7 u h

#print axioms nine_values
end W20ScalarT240.Terminal55SevenForwardJoin
