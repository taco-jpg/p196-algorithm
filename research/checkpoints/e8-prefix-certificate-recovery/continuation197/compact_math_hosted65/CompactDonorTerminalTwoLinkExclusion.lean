import CompactSpatialTwelveTwoIncoming
import CompactCutRotation
import CompactDonorNineteenRingMeeting
import CompactDonorSecondBranchPatch
import CompactSpatialMeetingCycle
import Lean.PrivateName

/-! Every original donor cut is excluded from a two-Link meeting with
the full terminal profile family. The accepted two-incoming necessary
data and accepted donor rotation supply the obstruction directly.
Both actual Links retain the same middle profile. Longer caps remain open. -/
namespace Rec0Rotation.CompactDonorTerminalTwoLinkExclusion
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactCutRotation
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactSpatialTwelveTwoIncoming
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactSpatialMeetingCycle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

macro "terminalDonorRotation" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.donorPort_rotation))
macro "terminalDonorNineteenPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorNineteenRingMeeting
    `Rec0Rotation.CompactDonorNineteenRingMeeting.donor_ports))
macro "terminalDonorAtPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.at_phase))
macro "terminalDonorProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.profile_at))

def witnessBlock (u : Fin 20) : TwelveBlock :=
  ⟨(3*u.val+3)%20,by omega⟩

private theorem donor_zero_thirty_six :
    donorPort 0 36=(⟨0,1,3⟩ : Port) := by
  have hr := terminalDonorRotation (19 : Fin 20) (0 : Fin 80)
  change donorPort 19 0=donorPort 0 36 at hr
  have hp : donorPort 19 0=(⟨0,1,3⟩ : Port) :=
    (terminalDonorNineteenPorts).1
  exact hr.symm.trans hp

/-- A twelve-block phase0 at which every donor cut has the obstructing port. -/
theorem donor_witness_port (u : Fin 20) :
    donorProfile u.val (atTime (witnessBlock u) 0)=(⟨0,1,3⟩ : Port) := by
  let i : Time := atTime (witnessBlock u) 0
  let r : Fin 80 := ⟨i.val%80,by omega⟩
  have hp : donorProfile u.val i=donorPort u.val r.val := by
    calc
      donorProfile u.val i =
          donorProfile u.val (CompactDonorBranchPatch.at80 (epoch80 i) r) :=
        congrArg (donorProfile u.val) (terminalDonorAtPhase i r rfl)
      _ = donorPort u.val r.val := terminalDonorProfileAt u.val (epoch80 i) r
  have hs : (r.val+cutShift u)%80=36 := by
    dsimp only [r,i,atTime,witnessBlock,cutShift]
    omega
  change donorProfile u.val i=(⟨0,1,3⟩ : Port)
  exact hp.trans ((terminalDonorRotation u r).trans
    ((congrArg (donorPort 0) hs).trans donor_zero_thirty_six))

/-- No two SAME original Links join any original donor cut to any member
of the full terminal family. E retains every Time240 carry choice. -/
theorem donor_no_two_terminal_links
    (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (p : Profile) (x y : Column)
    (hout : Link (donorProfile u) x p)
    (hin : Link p y (fullCenterProfile E)) : False := by
  let v : Fin 20 := ⟨u,by omega⟩
  have hd := (two_incoming_forced_data E p (donorProfile u) y x hin hout).2
    (witnessBlock v)
  rcases hd with ⟨_,_,_,_,_,_,_,hdelay,_,_,_⟩
  have hp := donor_witness_port v
  change donorProfile u (atTime (witnessBlock v) 0)=(⟨0,1,3⟩ : Port) at hp
  rw [hp] at hdelay
  change 3=2+0 at hdelay
  omega

/-- The accepted complete cyclic meeting solver returns none on this
entire all-cut terminal-family input, without executing its search. -/
theorem donor_terminal_meeting_none
    (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (hp : ∀ i : Time, (donorProfile u i).lo≤1) :
    solveMeeting (donorProfile u) (fullCenterProfile E) hp=none := by
  have ht := (terminal_profile_iff (fullCenterProfile E)).mpr
    ⟨E,fun _ => rfl⟩
  have hq : ∀ i : Time, ((fullCenterProfile E) i).hi≤1 :=
    fun i => (ht i).1.2.1
  cases he : solveMeeting (donorProfile u) (fullCenterProfile E) hp with
  | none => rfl
  | some m =>
    have hm := solveMeeting_sound (donorProfile u) (fullCenterProfile E) hp hq m he
    exact False.elim (donor_no_two_terminal_links u hu E
      m.middleProfile m.outerColumn m.innerColumn hm.1 hm.2.1)

#print axioms donor_witness_port
#print axioms donor_no_two_terminal_links
#print axioms donor_terminal_meeting_none
end Rec0Rotation.CompactDonorTerminalTwoLinkExclusion
