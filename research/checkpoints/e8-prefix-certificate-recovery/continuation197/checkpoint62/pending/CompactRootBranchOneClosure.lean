import CompactRootBranchOneIncoming
import CompactRootFourthIncoming
import CompactRootTurnMerge
import CompactRootZeroOneObstruction
import CompactRootZeroBranchIncoming

/-! A finite branching statement for the same supplied original B path.
The seven-Link construction is a spatial cycle of interfaces, not a decimal
row return or a donor attachment. Every column remains an original Link. -/
namespace Rec0Rotation.CompactRootBranchOneClosure
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootThirdLayer
open Rec0Rotation.CompactRootOneThirdLayer
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactRootBranchOneIncoming
open Rec0Rotation.CompactRootFourthIncoming
open Rec0Rotation.CompactRootTurnMerge
open Rec0Rotation.CompactRootZeroOneObstruction
open Rec0Rotation.CompactRootZeroBranchIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Eight incoming original Links either reach an actual generalized root
at the second supplied interface, merge with the A-side profile at the fifth,
or return to B at the seventh. Every supplied profile and column is retained. -/
theorem branch_one_eight_incoming_cases
    (p1 p2 p3 p4 p5 p6 p7 p8 : Time80 → Port)
    (x1 x2 x3 x4 x5 x6 x7 x8 : Time80 → Nat)
    (h1 : Link (liftEighty p1) (liftEighty x1) (liftEighty branchOneInner))
    (h2 : Link (liftEighty p2) (liftEighty x2) (liftEighty p1))
    (h3 : Link (liftEighty p3) (liftEighty x3) (liftEighty p2))
    (h4 : Link (liftEighty p4) (liftEighty x4) (liftEighty p3))
    (h5 : Link (liftEighty p5) (liftEighty x5) (liftEighty p4))
    (h6 : Link (liftEighty p6) (liftEighty x6) (liftEighty p5))
    (h7 : Link (liftEighty p7) (liftEighty x7) (liftEighty p6))
    (h8 : Link (liftEighty p8) (liftEighty x8) (liftEighty p7)) :
    (∃ f : Block → Bit,
      p2=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
      x2=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn) ∨
      p5=mergeProfile ∨ p7=branchOneInner := by
  obtain ⟨c,d,hp1,_⟩ := (branch_one_incoming_iff p1 x1).mp h1
  have h2' : Link (liftEighty p2) (liftEighty x2) (liftEighty (secondProfile c d)) := by
    simpa only [hp1] using h2
  obtain ⟨cValue,hc,hzero⟩ := third_link_forces_branch_constancy c d p2 x2 h2'
  have hcBound := cValue.isLt
  have hcCases : cValue.val=0 ∨ cValue.val=1 := by omega
  rcases hcCases with hcValue|hcValue
  · have hv : cValue=0 := Fin.ext hcValue
    have hc0 : c=(fun _ => 0) := funext (fun j => (hc j).trans hv)
    obtain ⟨dValue,hd⟩ := hzero hv
    have hdBound := dValue.isLt
    have hdCases : dValue.val=0 ∨ dValue.val=1 := by omega
    rcases hdCases with hdValue|hdValue
    · have hw : dValue=0 := Fin.ext hdValue
      have hd0 : d=(fun _ => 0) := funext (fun j => (hd j).trans hw)
      have hin : Link (liftEighty p2) (liftEighty x2)
          (liftEighty (secondProfile (fun _ => 0) (fun _ => 0))) := by
        simpa only [hc0,hd0] using h2'
      exact Or.inl ((zero_branch_incoming_iff p2 x2).mp hin)
    · have hw : dValue=1 := Fin.ext hdValue
      have hd1 : d=(fun _ => 1) := funext (fun j => (hd j).trans hw)
      have hin : Link (liftEighty p2) (liftEighty x2)
          (liftEighty (secondProfile (fun _ => 0) (fun _ => 1))) := by
        simpa only [hc0,hd1] using h2'
      exact False.elim (zero_one_no_two_incoming_links p3 p2 x3 x2 hin h3)
  · have hv : cValue=1 := Fin.ext hcValue
    have hc1 : c=(fun _ => 1) := funext (fun j => (hc j).trans hv)
    obtain ⟨e,l,hp2,_⟩ := (branch_one_third_incoming_iff d p2 x2).mp
      (by simpa only [hc1] using h2')
    obtain ⟨_,v,hp3,_⟩ := (fourth_actual_incoming_iff d e l p3 x3).mp
      (by simpa only [hp2] using h3)
    obtain ⟨_,f,hp4,_⟩ := two_incoming_force_turn v p4 p5 x4 x5
      (by simpa only [hp3] using h4) h5
    exact Or.inr (turn_four_incoming_merge f p5 p6 p7 p8 x5 x6 x7 x8
      (by simpa only [hp4] using h5) h6 h7 h8)

/-- An explicit seven-column spatial cycle rooted at B. These are the
same original Link constructions; no original compact row is asserted. -/
theorem branch_one_seven_link_cycle :
    ∃ p q : Time80 → Port,
      Link (liftEighty branchOneInner) (liftEighty (phaseColumn 18 14 9 8))
        (liftEighty p) ∧
      Link (liftEighty p) (liftEighty (phaseColumn 5 10 2 12)) (liftEighty q) ∧
      Link (liftEighty q) (liftEighty (phaseColumn 5 14 9 12))
        (liftEighty (turnProfile (fun _ => 0))) ∧
      Link (liftEighty (turnProfile (fun _ => 0))) (liftEighty turnColumn)
        (liftEighty (fourthProfile (fun _ => 1))) ∧
      Link (liftEighty (fourthProfile (fun _ => 1))) (liftEighty fourthColumn)
        (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ∧
      Link (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0)))
        (liftEighty (oneThirdColumn (fun _ => 0)))
        (liftEighty (secondProfile (fun _ => 1) (fun _ => 0))) ∧
      Link (liftEighty (secondProfile (fun _ => 1) (fun _ => 0)))
        (liftEighty (secondColumn (fun _ => 1))) (liftEighty branchOneInner) := by
  obtain ⟨p,q,hp,hq,ht⟩ := turn_branch_one_construct
  exact ⟨p,q,hp,hq,ht,
    (turn_link_construct (fun _ => 0)).1,
    (fourth_link_construct (fun _ => 1)).1,
    (branch_one_third_construct (fun _ => 0) (fun _ => 1) (fun _ => 0)).1,
    (branch_one_two_links (fun _ => 1) (fun _ => 0)).1⟩

#print axioms branch_one_eight_incoming_cases
#print axioms branch_one_seven_link_cycle
end Rec0Rotation.CompactRootBranchOneClosure
