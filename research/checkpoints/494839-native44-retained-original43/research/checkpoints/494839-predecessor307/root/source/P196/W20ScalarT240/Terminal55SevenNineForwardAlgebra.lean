import P196.W20ScalarT240.Terminal55SevenNineAlgebra
import P196.W20ScalarT240.Terminal55SevenForwardJoinAlgebra

namespace W20ScalarT240.Terminal55SevenNineForward
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def alpha (z : Nat) : Nat := 1-(z+1)/10
def seventh55 (j : Fin 3) : Nat := 4+5*j.val
def u56 (z : Nat) (j : Fin 3) : Nat :=
  Terminal55SevenSixth.sixth56 z ((seventh55 j+alpha z)/10)

theorem source_index (z r a : Nat) (hz : z≤18) (hr : r≤18) (ha : a≤1)
    (hs : Terminal55SevenSeventh.seventh56 z r a=9) :
    ∃ j : Fin 3, r=seventh55 j ∧ a=alpha z := by
  have prior := Terminal55SevenNine.source_nine z r a hz hr ha hs
  have ae : a=alpha z := by unfold alpha; omega
  rcases prior.1 with h4 | h9 | h14
  · exact ⟨0,h4,ae⟩
  · exact ⟨1,h9,ae⟩
  · exact ⟨2,h14,ae⟩

#print axioms source_index

def Compatible (z u r a beta gamma : Nat) : Prop :=
  (u≤9 → beta=1 → gamma=0) ∧ (10≤u → beta=0 → gamma=1) ∧
  (Terminal55SevenNine.low55 z r=0 → a=1 → beta=1 → gamma=0) ∧
  (Terminal55SevenNine.low55 z r=1 → a=0 → beta=0 → gamma=1)

theorem compatible_of_ports (z u r a beta gamma : Nat)
    (h : Terminal55SevenNine.NinePorts z u r a beta gamma) :
    Compatible z u r a beta gamma :=
  ⟨h.ordinary,h.dual,h.high_dead,h.low_dead⟩

#print axioms compatible_of_ports

def x57 (v z : Nat) (j : Fin 3) (beta : Nat) : Nat :=
  Terminal55SevenSixth.fifth57 v (u56 z j) beta
def k57 (z : Nat) (j : Fin 3) (beta : Nat) : Nat :=
  Terminal55SevenSeventh.sixth57 (u56 z j) 9 beta

def row58 (v : Nat) (z : Fin 19) (j : Fin 3) (beta gamma : Fin 2) : List Nat :=
  (step 57 [8,9,5,10+v,x57 v z.val j beta.val,k57 z.val j beta.val] gamma.val).take 6
def row59 (v : Nat) (z : Fin 19) (j : Fin 3) (beta gamma b : Fin 2) : List Nat :=
  (step 58 (row58 v z j beta gamma) b.val).take 6

def Selected (v u beta gamma : Nat) : Prop :=
  (v,u,beta,gamma)∈[(3,3,0,0),(3,4,0,1),(3,4,1,0),(3,5,0,0),(3,5,0,1),(3,5,1,0),(3,10,0,1),(3,10,1,0),(3,10,1,1),(3,11,0,1),(3,11,1,0),(3,11,1,1),(3,12,0,1),(3,12,1,0),(3,12,1,1),(3,13,0,1),(3,13,1,0),(7,2,0,0),(7,2,0,1),(7,2,1,0),(7,3,0,0),(7,3,0,1),(7,3,1,0),(7,4,0,0),(7,4,0,1),(7,4,1,0),(7,5,0,0),(7,14,0,1),(7,14,1,0),(7,14,1,1),(7,15,0,1),(7,16,0,1),(7,16,1,0),(7,16,1,1),(7,17,0,1),(7,18,0,1),(7,18,1,1)]

private def Gate (v : Nat) (z : Fin 19) (j : Fin 3) (beta gamma b c : Fin 2) : Prop :=
  Terminal55SevenSixth.IncomingBounds v (u56 z.val j)
    ((k57 z.val j beta.val+gamma.val)/10) →
  Compatible z.val (u56 z.val j) (seventh55 j) (alpha z.val) beta.val gamma.val →
  Terminal57FiveHighSixthForward.Pairs ((row59 v z j beta gamma b).getD 4 0)
    (((row59 v z j beta gamma b).getD 5 0+c.val)/10) →
  Terminal59EightSixth.Restrictions ((row59 v z j beta gamma b).getD 4 0)
    (((row59 v z j beta gamma b).getD 5 0+c.val)/10)
    ((row59 v z j beta gamma b).getD 5 0) c.val →
  Selected v (u56 z.val j) beta.val gamma.val

set_option synthInstance.maxSize 8192 in
private noncomputable instance (v : Nat) (z : Fin 19) (j : Fin 3) (beta gamma b c : Fin 2) :
    Decidable (Gate v z j beta gamma b c) := by
  unfold Gate Terminal55SevenSixth.IncomingBounds Terminal55SevenSixth.ThirteenBounds
    Terminal55SevenSixth.SeventeenBounds Compatible Terminal57FiveHighSixthForward.Pairs
    Terminal59EightSixth.Restrictions Selected
  infer_instance

private theorem cell3_0 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 0 j beta gamma b c := by
  decide +kernel

private theorem cell3_1 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 1 j beta gamma b c := by
  decide +kernel

private theorem cell3_2 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 2 j beta gamma b c := by
  decide +kernel

private theorem cell3_3 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 3 j beta gamma b c := by
  decide +kernel

private theorem cell3_4 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 4 j beta gamma b c := by
  decide +kernel

private theorem cell3_5 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 5 j beta gamma b c := by
  decide +kernel

private theorem cell3_6 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 6 j beta gamma b c := by
  decide +kernel

private theorem cell3_7 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 7 j beta gamma b c := by
  decide +kernel

private theorem cell3_8 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 8 j beta gamma b c := by
  decide +kernel

private theorem cell3_9 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 9 j beta gamma b c := by
  decide +kernel

private theorem cell3_10 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 10 j beta gamma b c := by
  decide +kernel

private theorem cell3_11 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 11 j beta gamma b c := by
  decide +kernel

private theorem cell3_12 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 12 j beta gamma b c := by
  decide +kernel

private theorem cell3_13 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 13 j beta gamma b c := by
  decide +kernel

private theorem cell3_14 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 14 j beta gamma b c := by
  decide +kernel

private theorem cell3_15 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 15 j beta gamma b c := by
  decide +kernel

private theorem cell3_16 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 16 j beta gamma b c := by
  decide +kernel

private theorem cell3_17 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 17 j beta gamma b c := by
  decide +kernel

private theorem cell3_18 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 18 j beta gamma b c := by
  decide +kernel

private theorem cells3 : ∀ z : Fin 19, ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 3 z j beta gamma b c := by
  intro z j beta gamma b c
  have hzs : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases hzs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hz : z=(0:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_0 j beta gamma b c
  · have hz : z=(1:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_1 j beta gamma b c
  · have hz : z=(2:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_2 j beta gamma b c
  · have hz : z=(3:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_3 j beta gamma b c
  · have hz : z=(4:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_4 j beta gamma b c
  · have hz : z=(5:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_5 j beta gamma b c
  · have hz : z=(6:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_6 j beta gamma b c
  · have hz : z=(7:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_7 j beta gamma b c
  · have hz : z=(8:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_8 j beta gamma b c
  · have hz : z=(9:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_9 j beta gamma b c
  · have hz : z=(10:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_10 j beta gamma b c
  · have hz : z=(11:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_11 j beta gamma b c
  · have hz : z=(12:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_12 j beta gamma b c
  · have hz : z=(13:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_13 j beta gamma b c
  · have hz : z=(14:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_14 j beta gamma b c
  · have hz : z=(15:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_15 j beta gamma b c
  · have hz : z=(16:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_16 j beta gamma b c
  · have hz : z=(17:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_17 j beta gamma b c
  · have hz : z=(18:Fin 19) := Fin.ext h
    rw [hz]
    exact cell3_18 j beta gamma b c

private theorem cell7_0 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 0 j beta gamma b c := by
  decide +kernel

private theorem cell7_1 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 1 j beta gamma b c := by
  decide +kernel

private theorem cell7_2 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 2 j beta gamma b c := by
  decide +kernel

private theorem cell7_3 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 3 j beta gamma b c := by
  decide +kernel

private theorem cell7_4 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 4 j beta gamma b c := by
  decide +kernel

private theorem cell7_5 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 5 j beta gamma b c := by
  decide +kernel

private theorem cell7_6 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 6 j beta gamma b c := by
  decide +kernel

private theorem cell7_7 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 7 j beta gamma b c := by
  decide +kernel

private theorem cell7_8 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 8 j beta gamma b c := by
  decide +kernel

private theorem cell7_9 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 9 j beta gamma b c := by
  decide +kernel

private theorem cell7_10 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 10 j beta gamma b c := by
  decide +kernel

private theorem cell7_11 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 11 j beta gamma b c := by
  decide +kernel

private theorem cell7_12 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 12 j beta gamma b c := by
  decide +kernel

private theorem cell7_13 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 13 j beta gamma b c := by
  decide +kernel

private theorem cell7_14 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 14 j beta gamma b c := by
  decide +kernel

private theorem cell7_15 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 15 j beta gamma b c := by
  decide +kernel

private theorem cell7_16 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 16 j beta gamma b c := by
  decide +kernel

private theorem cell7_17 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 17 j beta gamma b c := by
  decide +kernel

private theorem cell7_18 : ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 18 j beta gamma b c := by
  decide +kernel

private theorem cells7 : ∀ z : Fin 19, ∀ j : Fin 3, ∀ beta gamma b c : Fin 2, Gate 7 z j beta gamma b c := by
  intro z j beta gamma b c
  have hzs : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases hzs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hz : z=(0:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_0 j beta gamma b c
  · have hz : z=(1:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_1 j beta gamma b c
  · have hz : z=(2:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_2 j beta gamma b c
  · have hz : z=(3:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_3 j beta gamma b c
  · have hz : z=(4:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_4 j beta gamma b c
  · have hz : z=(5:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_5 j beta gamma b c
  · have hz : z=(6:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_6 j beta gamma b c
  · have hz : z=(7:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_7 j beta gamma b c
  · have hz : z=(8:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_8 j beta gamma b c
  · have hz : z=(9:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_9 j beta gamma b c
  · have hz : z=(10:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_10 j beta gamma b c
  · have hz : z=(11:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_11 j beta gamma b c
  · have hz : z=(12:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_12 j beta gamma b c
  · have hz : z=(13:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_13 j beta gamma b c
  · have hz : z=(14:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_14 j beta gamma b c
  · have hz : z=(15:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_15 j beta gamma b c
  · have hz : z=(16:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_16 j beta gamma b c
  · have hz : z=(17:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_17 j beta gamma b c
  · have hz : z=(18:Fin 19) := Fin.ext h
    rw [hz]
    exact cell7_18 j beta gamma b c

theorem certificate (v : Nat) (z : Fin 19) (j : Fin 3) (beta gamma b c : Fin 2)
    (hv : v=3 ∨ v=7)
    (incoming : Terminal55SevenSixth.IncomingBounds v (u56 z.val j)
      ((k57 z.val j beta.val+gamma.val)/10))
    (ports : Compatible z.val (u56 z.val j) (seventh55 j) (alpha z.val) beta.val gamma.val)
    (pair : Terminal57FiveHighSixthForward.Pairs ((row59 v z j beta gamma b).getD 4 0)
      (((row59 v z j beta gamma b).getD 5 0+c.val)/10))
    (future : Terminal59EightSixth.Restrictions ((row59 v z j beta gamma b).getD 4 0)
      (((row59 v z j beta gamma b).getD 5 0+c.val)/10)
      ((row59 v z j beta gamma b).getD 5 0) c.val) :
    Selected v (u56 z.val j) beta.val gamma.val := by
  rcases hv with rfl | rfl
  · exact cells3 z j beta gamma b c incoming ports pair future
  · exact cells7 z j beta gamma b c incoming ports pair future

#print axioms certificate

theorem seventeen_nine_excluded (beta gamma : Nat) (h : Selected 7 9 beta gamma) : False := by
  simp [Selected] at h

theorem three_three_ports (beta gamma : Nat) (h : Selected 3 3 beta gamma) :
    beta=0 ∧ gamma=0 := by simpa [Selected] using h

theorem three_four_ports (beta gamma : Nat) (h : Selected 3 4 beta gamma) :
    beta+gamma=1 := by
  simp [Selected] at h
  omega

theorem seven_five_ports (beta gamma : Nat) (h : Selected 7 5 beta gamma) :
    beta=0 ∧ gamma=0 := by simpa [Selected] using h

theorem seven_fifteen_seventeen_ports (u beta gamma : Nat)
    (h : Selected 7 u beta gamma) (hu : u=15 ∨ u=17) : beta=0 ∧ gamma=1 := by
  rcases hu with rfl | rfl
  all_goals simpa [Selected] using h

#print axioms seventeen_nine_excluded
#print axioms three_three_ports
#print axioms three_four_ports
#print axioms seven_five_ports
#print axioms seven_fifteen_seventeen_ports
end W20ScalarT240.Terminal55SevenNineForward
