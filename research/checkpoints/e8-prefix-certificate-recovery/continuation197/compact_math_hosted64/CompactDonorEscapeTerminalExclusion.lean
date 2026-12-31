import CompactDonorEscapeSecondBarrier
import CompactDonorTerminalThreeLinkExclusion

/-! The selected carry-escape second profile cannot terminate in the
full twelve-phase terminal family at any finite spatial distance.
The 0/1/2 cases use accepted donor ports and terminal necessary data.
The longer cases use the same three actual Links in SecondBarrier.
This concerns the selected profileTwo, not every second profile. -/
namespace Rec0Rotation.CompactDonorEscapeTerminalExclusion
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelveTwoIncoming
open Rec0Rotation.CompactDonorTerminalTwoLinkExclusion
open Rec0Rotation.CompactDonorTerminalThreeLinkExclusion
open Rec0Rotation.CompactDonorEscapeFourColumns (profileTwo)
open Rec0Rotation.CompactDonorEscapeSecondBarrier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem profile_two_at35 :
    profileTwo (35 : Time)=(⟨0,1,0⟩ : Port) := by
  change donorProfile 2 (35 : Time)=(⟨0,1,0⟩ : Port)
  have h := donor_high_witness_port (2 : Fin 20)
  change donorProfile 2 (35 : Time)=(⟨0,1,0⟩ : Port) at h
  exact h

private theorem profile_two_at108 :
    profileTwo (108 : Time)=(⟨0,1,3⟩ : Port) := by
  change donorProfile 2 (108 : Time)=(⟨0,1,3⟩ : Port)
  have h := donor_witness_port (2 : Fin 20)
  change donorProfile 2 (108 : Time)=(⟨0,1,3⟩ : Port) at h
  exact h

private theorem terminal_at35 (E : Time → Fin 2) :
    fullCenterProfile E (35 : Time)=(⟨0,0,0⟩ : Port) := by
  rfl

private theorem profile_two_not_terminal (E : Time → Fin 2)
    (h : profileTwo=fullCenterProfile E) : False := by
  have hp := congrArg (fun p : Profile => p (35 : Time)) h
  change profileTwo (35 : Time) = fullCenterProfile E (35 : Time) at hp
  rw [profile_two_at35,terminal_at35] at hp
  have hh := congrArg Port.hi hp
  change 1=0 at hh
  omega

private theorem profile_two_no_one_terminal (E : Time → Fin 2) (x : Column)
    (h : Link profileTwo x (fullCenterProfile E)) : False := by
  have hs := h (35 : Time)
  rw [profile_two_at35,terminal_at35] at hs
  have hl := hs.2.2.2.1
  have hh := hs.2.2.2.2.1
  change (x (35 : Time)+0)/10=0 at hl
  change (x (35 : Time)+0)/10=1 at hh
  omega

private theorem profile_two_no_two_terminal
    (E : Time → Fin 2) (p : Profile) (x y : Column)
    (h1 : Link profileTwo x p)
    (h2 : Link p y (fullCenterProfile E)) : False := by
  have hd := (two_incoming_forced_data E p profileTwo y x h2 h1).2 9
  rcases hd with ⟨_,_,_,_,_,_,_,hdelay,_,_,_⟩
  change (profileTwo (108 : Time)).delay=2+(profileTwo (108 : Time)).lo at hdelay
  rw [profile_two_at108] at hdelay
  change 3=2+0 at hdelay
  omega

/-- Every finite chain uses the original Link and its SAME shared profiles.
No choices of later columns or intermediate targets are restricted. -/
theorem profile_two_no_finite_terminal_path
    (n : Nat) (P : Nat → Profile) (X : Nat → Column)
    (E : Time → Fin 2)
    (hstart : P 0=profileTwo)
    (hend : P n=fullCenterProfile E)
    (hchain : ∀ k : Nat, k<n → Link (P k) (X k) (P (k+1))) : False := by
  cases n with
  | zero =>
    exact profile_two_not_terminal E (hstart.symm.trans hend)
  | succ n =>
    cases n with
    | zero =>
      have h0 := hchain 0 (by omega)
      change Link (P 0) (X 0) (P 1) at h0
      rw [hstart,hend] at h0
      exact profile_two_no_one_terminal E (X 0) h0
    | succ n =>
      cases n with
      | zero =>
        have h0 := hchain 0 (by omega)
        have h1 := hchain 1 (by omega)
        change Link (P 0) (X 0) (P 1) at h0
        change Link (P 1) (X 1) (P 2) at h1
        rw [hstart] at h0
        rw [hend] at h1
        exact profile_two_no_two_terminal E (P 1) (X 0) (X 1) h0 h1
      | succ n =>
        have h0 := hchain 0 (by omega)
        have h1 := hchain 1 (by omega)
        have h2 := hchain 2 (by omega)
        change Link (P 0) (X 0) (P 1) at h0
        change Link (P 1) (X 1) (P 2) at h1
        change Link (P 2) (X 2) (P 3) at h2
        rw [hstart] at h0
        exact profile_two_no_three_more (P 1) (P 2) (P 3)
          (X 0) (X 1) (X 2) h0 h1 h2

#print axioms profile_two_no_finite_terminal_path
end Rec0Rotation.CompactDonorEscapeTerminalExclusion
