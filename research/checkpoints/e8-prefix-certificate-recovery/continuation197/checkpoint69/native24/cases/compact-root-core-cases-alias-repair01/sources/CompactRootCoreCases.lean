import CompactRootCapFramework
import CompactRootBoundarySeparation
import CompactRootShortBoundarySeparation
import CompactVariableRootReturn
import CompactRootBranchOneIncoming
import CompactRootFourthIncoming
import CompactRootZeroBranchIncoming
import CompactRootZeroOneObstruction
import Lean.PrivateName
namespace Rec0Rotation.CompactRootCoreCases
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootBoundarySeparation
open Rec0Rotation.CompactRootShortBoundarySeparation
open Rec0Rotation.CompactVariableRoot hiding Time80 Block Bit liftEighty
open Rec0Rotation.CompactVariableRootCharacterization
open Rec0Rotation.CompactVariableRootExtraLink
open Rec0Rotation.CompactVariableRootReturn
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootThirdLayer
open Rec0Rotation.CompactRootOneThirdLayer
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactRootBranchOneIncoming
open Rec0Rotation.CompactRootFourthIncoming
open Rec0Rotation.CompactRootZeroBranchIncoming
open Rec0Rotation.CompactRootZeroOneObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

macro "coreFixedProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactVariableRootExtraLink
    `Rec0Rotation.CompactVariableRootExtraLink.fixed_profile_eq))
macro "coreLiftNeDonor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootBoundarySeparation
    `Rec0Rotation.CompactRootBoundarySeparation.lift_ne_donor))

private theorem core_of_fixed_predecessor (p : Time80 → Port)
    (h : p=predecessorProfile (fun _ => 0) (fun _ => 1) ∨
      p=predecessorProfile (fun _ => 1) (fun _ => 0)) : Core p := by
  rcases h with h|h
  · rw [h]; exact Core.branchZero
  · rw [h]; exact Core.branchOne

theorem root_step (n : Nat) (f : Block → Bit)
    (hs : ShorterSafe n) : Safe (rootFamily f) n := by
  intro P X hb hp
  by_cases hn0 : n=0
  · subst n
    simpa only [hb] using variable_root_ne_donor f
  have h1 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty (rootFamily f)) := by
    simpa only [hb] using hp 0 (by omega)
  obtain ⟨a,b,e,had,hp1,_⟩ :=
    (variable_root_predecessor_eighty_iff f (P 1) (X 0)).mp h1
  by_cases hn1 : n=1
  · subst n
    simpa only [hp1] using variable_outer_ne_donor f a b e
  have h2 := hp 1 (by omega)
  by_cases hn3 : 3≤n
  · have h3 := hp 2 (by omega)
    have hh := variable_root_three_links_return f (P 1) (P 2) (P 3)
      (X 0) (X 1) (X 2) h1 h2 h3
    exact terminal_ne_of_shorter n 1 P X hs (by decide) (by omega)
      (core_of_fixed_predecessor (P 1) hh.2) hp
  have hn2 : n=2 := by omega
  subst n
  have h2' : Link (liftEighty (P 2)) (liftEighty (X 1))
      (liftEighty (outerProfile f a b e)) := by simpa only [hp1] using h2
  rcases variable_root_extra_link_words f a b e had (P 2) (X 1) h2' with
    ⟨hf,ha,he⟩ | ⟨hf,hab⟩
  · have heq : outerProfile f a b e =
        outerProfile (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
      rw [funext hf,funext ha,funext he]
      rfl
    exact zero_predecessor_incoming_ne_donor (P 2) (X 1)
      (by simpa only [heq] using h2')
  · have hp' : P 1=predecessorProfile a e := by
      rw [hp1,funext hf]
      exact coreFixedProfile a b e
    have hc : Core (P 1) := by
      rcases hab with ⟨ha,he⟩ | ⟨ha,he⟩
      · rw [hp',funext ha,funext he]; exact Core.branchZero
      · rw [hp',funext ha,funext he]; exact Core.branchOne
    exact terminal_ne_of_shorter 2 1 P X hs (by decide) (by decide) hc hp

theorem branch_one_step (n : Nat) (hs : ShorterSafe n) : Safe branchOneInner n := by
  intro P X hb hp
  by_cases hn0 : n=0
  · subst n
    simpa only [hb] using branch_one_ne_donor
  have h1 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty branchOneInner) := by simpa only [hb] using hp 0 (by omega)
  obtain ⟨c,d,hp1,_⟩ := (branch_one_incoming_iff (P 1) (X 0)).mp h1
  by_cases hn1 : n=1
  · subst n
    simpa only [hp1] using second_profile_ne_donor c d
  have h2 : Link (liftEighty (P 2)) (liftEighty (X 1))
      (liftEighty (secondProfile c d)) := by simpa only [hp1] using hp 1 (by omega)
  obtain ⟨cv,hc,hz⟩ := third_link_forces_branch_constancy c d (P 2) (X 1) h2
  have hcv : cv.val=0 ∨ cv.val=1 := by have := cv.isLt; omega
  rcases hcv with hcv|hcv
  · have hcv0 : cv=0 := Fin.ext hcv
    have hc0 : c=(fun _ => 0) := funext (fun j => (hc j).trans hcv0)
    obtain ⟨dv,hd⟩ := hz hcv0
    have hdv : dv.val=0 ∨ dv.val=1 := by have := dv.isLt; omega
    rcases hdv with hdv|hdv
    · have hdv0 : dv=0 := Fin.ext hdv
      have hd0 : d=(fun _ => 0) := funext (fun j => (hd j).trans hdv0)
      obtain ⟨f,hp2,_⟩ := (zero_branch_incoming_iff (P 2) (X 1)).mp
        (by simpa only [hc0,hd0] using h2)
      have hcore : Core (P 2) := by rw [hp2]; exact Core.root f
      exact terminal_ne_of_shorter n 2 P X hs (by decide) (by omega) hcore hp
    · have hdv1 : dv=1 := Fin.ext hdv
      have hd1 : d=(fun _ => 1) := funext (fun j => (hd j).trans hdv1)
      have hin : Link (liftEighty (P 2)) (liftEighty (X 1))
          (liftEighty (secondProfile (fun _ => 0) (fun _ => 1))) := by
        simpa only [hc0,hd1] using h2
      by_cases hn2 : n=2
      · subst n
        obtain ⟨hp2,_⟩ := (zero_one_incoming_iff (P 2) (X 1)).mp hin
        simpa only [hp2] using zero_one_dead_profile_ne_donor
      · exact False.elim (zero_one_no_two_incoming_links
          (P 3) (P 2) (X 2) (X 1) hin (hp 2 (by omega)))
  · have hcv1 : cv=1 := Fin.ext hcv
    have hc1 : c=(fun _ => 1) := funext (fun j => (hc j).trans hcv1)
    obtain ⟨e,l,hp2,_⟩ := (branch_one_third_incoming_iff d (P 2) (X 1)).mp
      (by simpa only [hc1] using h2)
    by_cases hn2 : n=2
    · subst n
      simpa only [hp2] using one_third_ne_donor d e l
    · obtain ⟨_,v,hp3,_⟩ := (fourth_actual_incoming_iff d e l (P 3) (X 2)).mp
        (by simpa only [hp2] using hp 2 (by omega))
      have hcore : Core (P 3) := by rw [hp3]; exact Core.fourth v
      exact terminal_ne_of_shorter n 3 P X hs (by decide) (by omega) hcore hp

private theorem dead_fourth_ne_donor :
    liftEighty deadProfile≠zeroDonorProfile := by
  apply coreLiftNeDonor
  intro h
  have hh := congrArg Port.hi h
  change (0 : Nat)=1 at hh
  omega

theorem fourth_step (n : Nat) (v : Block → Bit)
    (hs : ShorterSafe n) : Safe (fourthProfile v) n := by
  intro P X hb hp
  by_cases hn0 : n=0
  · subst n
    simpa only [hb] using fourth_profile_ne_donor v
  have h1 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty (fourthProfile v)) := by simpa only [hb] using hp 0 (by omega)
  by_cases hn1 : n=1
  · subst n
    rcases (fourth_incoming_iff v (P 1) (X 0)).mp h1 with
      ⟨_,hp1,_⟩ | ⟨_,f,hp1,_⟩
    · simpa only [hp1] using dead_fourth_ne_donor
    · have hcore : Core (P 1) := by rw [hp1]; exact Core.turn f
      exact terminal_ne_of_shorter 1 1 P X hs (by decide) (by decide) hcore hp
  · obtain ⟨_,f,hp1,_⟩ := two_incoming_force_turn v (P 1) (P 2)
      (X 0) (X 1) h1 (hp 1 (by omega))
    have hcore : Core (P 1) := by rw [hp1]; exact Core.turn f
    exact terminal_ne_of_shorter n 1 P X hs (by decide) (by omega) hcore hp

#print axioms root_step
#print axioms branch_one_step
#print axioms fourth_step
end Rec0Rotation.CompactRootCoreCases
