import CompactDonorTerminalTwoLinkExclusion

/-! A third incoming Link still cannot reach an original donor cut.
The accepted two-incoming theorem fixes both carry bits to zero at
every phase11. The original donor has a high carry at one such phase,
for every cut. No statement about four or more Links is made. -/
namespace Rec0Rotation.CompactDonorTerminalThreeLinkExclusion
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactCutRotation
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelveTwoIncoming
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorTerminalTwoLinkExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

macro "terminalDonorZeroPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_ports))

def highWitnessBlock (u : Fin 20) : TwelveBlock :=
  ⟨(3*u.val+16)%20,by omega⟩

private theorem donor_zero_forty_three :
    donorPort 0 43=(⟨0,1,0⟩ : Port) := by
  have h := terminalDonorZeroPorts (3 : Fin 10)
  change donorPort 0 43=(⟨0,1,0⟩ : Port) at h
  exact h

theorem donor_high_witness_port (u : Fin 20) :
    donorProfile u.val (atTime (highWitnessBlock u) 11)=(⟨0,1,0⟩ : Port) := by
  let i : Time := atTime (highWitnessBlock u) 11
  let r : Fin 80 := ⟨i.val%80,by omega⟩
  have hp : donorProfile u.val i=donorPort u.val r.val := by
    calc
      donorProfile u.val i =
          donorProfile u.val (CompactDonorBranchPatch.at80 (epoch80 i) r) :=
        congrArg (donorProfile u.val) (terminalDonorAtPhase i r rfl)
      _ = donorPort u.val r.val := terminalDonorProfileAt u.val (epoch80 i) r
  have hs : (r.val+cutShift u)%80=43 := by
    dsimp only [r,i,atTime,highWitnessBlock,cutShift]
    omega
  change donorProfile u.val i=(⟨0,1,0⟩ : Port)
  exact hp.trans ((terminalDonorRotation u r).trans
    ((congrArg (donorPort 0) hs).trans donor_zero_forty_three))

theorem donor_no_three_terminal_links
    (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (p q : Profile) (x y z : Column)
    (h1 : Link (donorProfile u) x p)
    (h2 : Link p y q)
    (h3 : Link q z (fullCenterProfile E)) : False := by
  let v : Fin 20 := ⟨u,by omega⟩
  have hd := (two_incoming_forced_data E q p z y h3 h2).2
    (highWitnessBlock v)
  rcases hd with ⟨_,_,_,_,_,_,_,_,hlo,hhi,_⟩
  have hp := donor_high_witness_port v
  change donorProfile u (atTime (highWitnessBlock v) 11)=(⟨0,1,0⟩ : Port) at hp
  have hs := h1 (atTime (highWitnessBlock v) 11)
  have hlow := hs.2.2.2.1
  have hhigh := hs.2.2.2.2.1
  rw [hp,hlo] at hlow
  rw [hp,hhi] at hhigh
  change (x (atTime (highWitnessBlock v) 11)+0)/10=0 at hlow
  change (x (atTime (highWitnessBlock v) 11)+0)/10=1 at hhigh
  omega

#print axioms donor_high_witness_port
#print axioms donor_no_three_terminal_links
end Rec0Rotation.CompactDonorTerminalThreeLinkExclusion
