import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenFiveCorridor
import P196.NeutralNineCap.EightBulkPhaseOneSevenTail

/-! Actual first images for the ten-penultimate branch.
Only the auxiliary OpeningWindows row is transported by the accepted
one/ten equality. The returned family and every later row stay unchanged. -/
namespace NeutralNineCap.EightBulkTenOpeningImages
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

macro "existingTenOpeningSingle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_single))
macro "existingTenOpeningPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_pair))

/-- An actual root coefficient10+u gives the same actual phase1 suffix
as the one branch, without making the auxiliary root into a return. -/
theorem returning_ten_first_single
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat) (hu : u≤8)
    (hroot : word 0++R 0=P++[10+u,9,0,1,10,4]) :
    ∃ P1, word 1++R 1=P1++[u,10,1,2,5] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hp : X 0=(P++[10+u,9,0])++[1,10,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hOne := existingTenFiveOpening X C (fun _ => 9) hW (P++[10+u,9,0]) hp
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro a ha
    apply hW.source_bounded 0 (by decide) a
    change a∈word 0++R 0
    rw [hroot]
    exact List.mem_append_left [10+u,9,0,1,10,4] ha)
  have hw0 : window (P++[10+u,9,0,1,1,4]) (C 0) 1
      [exitCarry (P++[10+u,9,0,1,1,4]) (C 0)] [9] []=X 1++[5] := by
    simpa [List.append_assoc] using hOne.window0
  obtain ⟨P1,hP1⟩ := even_window_split P [9,0,1,1,4] (10+u) (C 0) 1 0 9
  refine ⟨P1,?_⟩
  have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
  change P1++evenTail [10+u,9,0,1,1,4] c0 1 0=X 1++[5] at he
  rw [existingTenOpeningSingle u c0 hu hc0] at he
  have hh : (P1++[u,10,1,2,5])++[5]=X 1++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
  exact (List.append_cancel_right hh).symm

/-- The preceding actual root coefficient is retained in the image,
including the actual carry from its unchanged source prefix P. -/
theorem returning_ten_first_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a u : Nat) (hu : u≤8)
    (hroot : word 0++R 0=P++[a,10+u,9,0,1,10,4]) :
    ∃ P1, word 1++R 1=
      P1++[u+(a+exitCarry P 1)/10+(a+1)%10,u,10,1,2,5] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hp : X 0=(P++[a,10+u,9,0])++[1,10,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hOne := existingTenFiveOpening X C (fun _ => 9) hW (P++[a,10+u,9,0]) hp
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by
    change a∈word 0++R 0
    rw [hroot]
    simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro b hb
    apply hW.source_bounded 0 (by decide) b
    change b∈word 0++R 0
    rw [hroot]
    exact List.mem_append_left [a,10+u,9,0,1,10,4] hb)
  have hw0 : window (P++[a,10+u,9,0,1,1,4]) (C 0) 1
      [exitCarry (P++[a,10+u,9,0,1,1,4]) (C 0)] [9] []=X 1++[5] := by
    simpa [List.append_assoc] using hOne.window0
  obtain ⟨P1,hP1⟩ := even_window_split P [10+u,9,0,1,1,4] a (C 0) 1 0 9
  refine ⟨P1,?_⟩
  have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
  change P1++evenTail [a,10+u,9,0,1,1,4] c0 1 0=X 1++[5] at he
  rw [existingTenOpeningPair a u c0 ha hu hc0] at he
  have hh : (P1++[u+(a+c0)/10+(a+1)%10,u,10,1,2,5])++[5]=X 1++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
  exact (List.append_cancel_right hh).symm

/-- The new actual phase1 entry obstruction eliminates the ten branch
with preceding17, using exactly the same complete returned family. -/
theorem returning_full_not_seventeen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[17,9,0,1,10,4]) : False := by
  have hr : word 0++R 0=P++[10+7,9,0,1,10,4] := by
    simpa only [Nat.reduceAdd] using hroot
  obtain ⟨P1,h1⟩ := returning_ten_first_single k R hk h P 7 (by decide) hr
  exact EightBulkPhaseOneSevenTail.returning_phase_one_seven_impossible
    k R hk h P1 h1

/-- Free-cap form with its complete physical collar retained. -/
theorem returning_cap_not_seventeen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[17,9,0,1,10,4]) : False := by
  apply returning_full_not_seventeen_ten_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_ten_first_single
#print axioms returning_ten_first_pair
#print axioms returning_full_not_seventeen_ten_tail
#print axioms returning_cap_not_seventeen_ten_tail
end NeutralNineCap.EightBulkTenOpeningImages
