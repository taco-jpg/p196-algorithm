import CompactRootCapFramework
import CompactRootZeroFiniteOutcome
import CompactRootShortBoundarySeparation

/-! The A and merge steps in finite-cap strong induction.
Every reduction uses a positive index on the supplied original Path.
The remaining Core constructors are handled by separate step suppliers. -/
namespace Rec0Rotation.CompactRootCapASteps
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootBoundarySeparation
open Rec0Rotation.CompactRootShortBoundarySeparation
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootZeroSecondLayer
open Rec0Rotation.CompactRootZeroThirdLayer
open Rec0Rotation.CompactRootZeroFourthLayer
open Rec0Rotation.CompactRootZeroFifthLayer
open Rec0Rotation.CompactRootZeroFiniteOutcome
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootThirdLayer
open Rec0Rotation.CompactRootZeroOneObstruction
open Rec0Rotation.CompactRootZeroBranchIncoming
open Rec0Rotation.CompactRootTurnMerge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem merge_profile_eq :
    mergeProfile=zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0) := rfl

private theorem second_zero_incoming_ne_donor (b : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (hin : Link (liftEighty p) (liftEighty x)
      (liftEighty (secondProfile (fun _ => 0) b))) :
    liftEighty p ≠ zeroDonorProfile := by
  obtain ⟨c,hc,hd⟩ :=
    third_link_forces_branch_constancy (fun _ => 0) b p x hin
  have hc0 : c=0 := (hc 0).symm
  obtain ⟨d,hb⟩ := hd hc0
  have hcases : d.val=0 ∨ d.val=1 := by have := d.isLt; omega
  rcases hcases with hd0|hd1
  · have hd : d=0 := Fin.ext hd0
    have hb0 : b=(fun _ => 0) := funext (fun j => (hb j).trans hd)
    have h0 : Link (liftEighty p) (liftEighty x)
        (liftEighty (secondProfile (fun _ => 0) (fun _ => 0))) := by
      simpa only [hb0] using hin
    obtain ⟨f,hp,_⟩ := (zero_branch_incoming_iff p x).mp h0
    rw [hp]
    exact variable_root_ne_donor f
  · have hd : d=1 := Fin.ext hd1
    have hb1 : b=(fun _ => 1) := funext (fun j => (hb j).trans hd)
    have h1 : Link (liftEighty p) (liftEighty x)
        (liftEighty (secondProfile (fun _ => 0) (fun _ => 1))) := by
      simpa only [hb1] using hin
    have hp := ((zero_one_incoming_iff p x).mp h1).1
    rw [hp]
    exact zero_one_dead_profile_ne_donor

/-- All finite lengths in the A branch, including the three short cases.
A third Link forces the actual second interface to be Core.merge. -/
theorem branch_zero_step (n : Nat) (hs : ShorterSafe n) :
    Safe branchZeroInner n := by
  intro P X hbase hp
  by_cases hn0 : n=0
  · subst n
    simpa only [hbase] using branch_zero_ne_donor
  have h0 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty branchZeroInner) := by
    simpa only [hbase] using hp 0 (by omega)
  obtain ⟨e,hp1,_⟩ := (branch_zero_incoming_iff (P 1) (X 0)).mp h0
  by_cases hn1 : n=1
  · subst n
    simpa only [hp1] using zero_outer_ne_donor e
  have h1 : Link (liftEighty (P 2)) (liftEighty (X 1))
      (liftEighty (zeroOuterProfile e)) := by
    simpa only [hp1] using hp 1 (by omega)
  obtain ⟨a,b,hcomp,hp2,_⟩ := (zero_second_incoming_iff e (P 2) (X 1)).mp h1
  by_cases hn2 : n=2
  · subst n
    simpa only [hp2] using zero_second_profile_ne_donor e a b
  have h2 : Link (liftEighty (P 3)) (liftEighty (X 2))
      (liftEighty (zeroSecondProfile e a b)) := by
    simpa only [hp2] using hp 2 (by omega)
  have hw := zero_third_forces_zero_word e a b hcomp (P 3) (X 2) h2
  have he : e=(fun _ => 0) := funext (fun j => (hw j).1)
  have ha : a=(fun _ => 1) := funext (fun j => (hw j).2.1)
  have hb : b=(fun _ => 0) := funext (fun j => (hw j).2.2)
  have hm : P 2=mergeProfile := by
    calc
      P 2=zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
        simpa only [he,ha,hb] using hp2
      _=mergeProfile := merge_profile_eq.symm
  have hc : Core (P 2) := by
    rw [hm]
    exact Core.merge
  exact terminal_ne_of_shorter n 2 P X hs (by decide) (by omega) hc hp

/-- The merge step covers n=0,1,2,3,4 explicitly. Longer paths reduce
to the actual fourth interface root, or the earlier first-interface B merge. -/
theorem merge_step (n : Nat) (hs : ShorterSafe n) :
    Safe mergeProfile n := by
  intro P X hbase hp
  by_cases hn0 : n=0
  · subst n
    simpa only [hbase,merge_profile_eq] using
      zero_second_profile_ne_donor (fun _ => 0) (fun _ => 1) (fun _ => 0)
  have hcomp : ZeroSecondCompatible (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
    intro j
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have h0 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) := by
    simpa only [hbase,merge_profile_eq] using hp 0 (by omega)
  obtain ⟨_,h,v,hp1,_⟩ :=
    (zero_third_incoming_iff (fun _ => 0) (fun _ => 1) (fun _ => 0)
      hcomp (P 1) (X 0)).mp h0
  by_cases hn1 : n=1
  · subst n
    simpa only [hp1] using zero_third_ne_donor h v
  have h1 : Link (liftEighty (P 2)) (liftEighty (X 1))
      (liftEighty (zeroThirdProfile h v)) := by
    simpa only [hp1] using hp 1 (by omega)
  have hconst := zero_fourth_forces_constant_h h v (P 2) (X 1) h1
  have hcases : (h 0).val=0 ∨ (h 0).val=1 := by have := (h 0).isLt; omega
  rcases hcases with hh0|hh1
  · have hv0 : h 0=0 := Fin.ext hh0
    have hh : h=(fun _ => 0) := funext (fun j => (hconst j).trans hv0)
    have hzero : Link (liftEighty (P 2)) (liftEighty (X 1))
        (liftEighty (zeroThirdProfile (fun _ => 0) v)) := by
      simpa only [hh] using h1
    obtain ⟨l,a,hp2,_⟩ := (zero_fourth_zero_incoming_iff v (P 2) (X 1)).mp hzero
    by_cases hn2 : n=2
    · subst n
      simpa only [hp2] using zero_fourth_ne_donor v l a
    have h2 : Link (liftEighty (P 3)) (liftEighty (X 2))
        (liftEighty (zeroFourthProfile v l a)) := by
      simpa only [hp2] using hp 2 (by omega)
    obtain ⟨_,b,hp3,_⟩ := (zero_fifth_incoming_iff v l a (P 3) (X 2)).mp h2
    by_cases hn3 : n=3
    · subst n
      simpa only [hp3] using second_profile_ne_donor (fun _ => 0) b
    have h3 : Link (liftEighty (P 4)) (liftEighty (X 3))
        (liftEighty (secondProfile (fun _ => 0) b)) := by
      simpa only [hp3] using hp 3 (by omega)
    by_cases hn4 : n=4
    · subst n
      exact second_zero_incoming_ne_donor b (P 4) (X 3) h3
    obtain ⟨_,_,_,_,_,f,hroot,_⟩ :=
      zero_h0_four_link_return v (P 2) (P 3) (P 4) (P 5)
        (X 1) (X 2) (X 3) (X 4) hzero
        (hp 2 (by omega)) (hp 3 (by omega)) (hp 4 (by omega))
    have hc : Core (P 4) := by
      rw [hroot]
      exact Core.root f
    exact terminal_ne_of_shorter n 4 P X hs (by decide) (by omega) hc hp
  · have hv1 : h 0=1 := Fin.ext hh1
    have hh : h=(fun _ => 1) := funext (fun j => (hconst j).trans hv1)
    have hfourth : P 1=Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v := by
      calc
        P 1=zeroThirdProfile (fun _ => 1) v := by
          simpa only [hh] using hp1
        _=Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v :=
          zero_third_common_profile v
    have hc : Core (P 1) := by
      rw [hfourth]
      exact Core.fourth v
    exact terminal_ne_of_shorter n 1 P X hs (by decide) (by omega) hc hp

#print axioms branch_zero_step
#print axioms merge_step
end Rec0Rotation.CompactRootCapASteps
