import CompactDonorEscapeFourColumns
import Lean.PrivateName

/-! A continuation barrier for the actual escaped second profile.
All later columns and full profiles remain arbitrary. The local proof
retains the intermediate high fields and the coefficient9 boundary case.
No claim is made for another second target or another donor-side recipe. -/
namespace Rec0Rotation.CompactDonorEscapeSecondBarrier
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorThirdBranchPatch
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "secondBarrierDonorTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeFourColumns
    `Rec0Rotation.CompactDonorEscapeFourColumns.donor_two_at))

macro "secondBarrierSource" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeFourColumns
    `Rec0Rotation.CompactDonorEscapeFourColumns.third_source_window))

private theorem profile_two_before40 (i : Time) (h : phase80 i<40) :
    profileTwo i=donorProfile 2 i := by
  have h40 : phase80 i≠40 := by omega
  have h41 : phase80 i≠41 := by omega
  have h42 : phase80 i≠42 := by omega
  have h43 : phase80 i≠43 := by omega
  have h44 : phase80 i≠44 := by omega
  have h45 : phase80 i≠45 := by omega
  have h46 : phase80 i≠46 := by omega
  have h47 : phase80 i≠47 := by omega
  have h48 : phase80 i≠48 := by omega
  simp only [Rec0Rotation.CompactDonorEscapeFourColumns.profileTwo,
    Rec0Rotation.CompactDonorThirdBranchPatch.retargetedProfile,
    Rec0Rotation.CompactDonorSecondBranchPatch.innerProfile,
    h40,h41,h42,h43,h44,h45,h46,h47,h48,ite_false]

private theorem profile_two_34 :
    profileTwo (⟨34,by omega⟩ : Time)=(⟨0,0,7⟩ : Port) := by
  have hd := secondBarrierDonorTwo (⟨34,by omega⟩ : Time) 34 (by omega) (by rfl)
  have hz := fourZeroPorts (⟨2,by omega⟩ : Fin 10)
  change donorProfile 2 (⟨34,by omega⟩ : Time)=donorPort 0 42 at hd
  change donorPort 0 42=(⟨0,0,7⟩ : Port) at hz
  have hp := hd.trans hz
  exact (profile_two_before40 (⟨34,by omega⟩ : Time)
    (by
      change (34 : Nat)%80<40
      omega)).trans hp

private theorem profile_two_35 :
    profileTwo (⟨35,by omega⟩ : Time)=(⟨0,1,0⟩ : Port) := by
  have hd := secondBarrierDonorTwo (⟨35,by omega⟩ : Time) 35 (by omega) (by rfl)
  have hz := fourZeroPorts (⟨3,by omega⟩ : Fin 10)
  change donorProfile 2 (⟨35,by omega⟩ : Time)=donorPort 0 43 at hd
  change donorPort 0 43=(⟨0,1,0⟩ : Port) at hz
  have hp := hd.trans hz
  exact (profile_two_before40 (⟨35,by omega⟩ : Time)
    (by
      change (35 : Nat)%80<40
      omega)).trans hp

private theorem local_two_link_barrier
    (p q r : Profile) (x y : Column)
    (h1 : Link p x q) (h2 : Link q y r)
    (h34 : (p (⟨34,by omega⟩ : Time)).delay+
      (p (⟨34,by omega⟩ : Time)).lo=
      4+(p (⟨34,by omega⟩ : Time)).hi)
    (h35l : (p (⟨35,by omega⟩ : Time)).lo=1)
    (h35h : (p (⟨35,by omega⟩ : Time)).hi=1)
    (h36l : (p (⟨36,by omega⟩ : Time)).lo=0)
    (h36 : (p (⟨36,by omega⟩ : Time)).delay+
      (p (⟨36,by omega⟩ : Time)).hi=5)
    (h37h : (p (⟨37,by omega⟩ : Time)).hi=0) : False := by
  have s34 := h1 (⟨34,by omega⟩ : Time)
  change Step 34 (p ⟨34,by omega⟩) (x ⟨34,by omega⟩)
    (x ⟨35,by omega⟩) (q ⟨34,by omega⟩) at s34
  have s35 := h1 (⟨35,by omega⟩ : Time)
  change Step 35 (p ⟨35,by omega⟩) (x ⟨35,by omega⟩)
    (x ⟨36,by omega⟩) (q ⟨35,by omega⟩) at s35
  have s36 := h1 (⟨36,by omega⟩ : Time)
  change Step 36 (p ⟨36,by omega⟩) (x ⟨36,by omega⟩)
    (x ⟨37,by omega⟩) (q ⟨36,by omega⟩) at s36
  have s37 := h1 (⟨37,by omega⟩ : Time)
  change Step 37 (p ⟨37,by omega⟩) (x ⟨37,by omega⟩)
    (x ⟨38,by omega⟩) (q ⟨37,by omega⟩) at s37
  have t34 := h2 (⟨34,by omega⟩ : Time)
  change Step 34 (q ⟨34,by omega⟩) (y ⟨34,by omega⟩)
    (y ⟨35,by omega⟩) (r ⟨34,by omega⟩) at t34
  have t35 := h2 (⟨35,by omega⟩ : Time)
  change Step 35 (q ⟨35,by omega⟩) (y ⟨35,by omega⟩)
    (y ⟨36,by omega⟩) (r ⟨35,by omega⟩) at t35
  have t36 := h2 (⟨36,by omega⟩ : Time)
  change Step 36 (q ⟨36,by omega⟩) (y ⟨36,by omega⟩)
    (y ⟨37,by omega⟩) (r ⟨36,by omega⟩) at t36
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance]
    at s34 s35 s36 s37 t34 t35 t36
  have h36h : (p (⟨36,by omega⟩ : Time)).hi=0 := by omega
  have hx36 : x (⟨36,by omega⟩ : Time)=5 := by omega
  have hx35 : x (⟨35,by omega⟩ : Time)=12 := by omega
  have hx34 : x (⟨34,by omega⟩ : Time)=
      8+9*(p (⟨34,by omega⟩ : Time)).hi := by omega
  have hq34d : 7≤(q (⟨34,by omega⟩ : Time)).delay := by omega
  have hq35l : (q (⟨35,by omega⟩ : Time)).lo=1 := by omega
  have hq35h : (q (⟨35,by omega⟩ : Time)).hi=0 := by omega
  have hx37 : x (⟨37,by omega⟩ : Time)≤9 := by omega
  have hq36l : (q (⟨36,by omega⟩ : Time)).lo=0 := by omega
  have hq36d : (q (⟨36,by omega⟩ : Time)).delay≤4 := by omega
  have hy36 : y (⟨36,by omega⟩ : Time)≤14 ∧
      y (⟨36,by omega⟩ : Time)≠9 := by omega
  have hy35 : y (⟨35,by omega⟩ : Time)≤6 := by omega
  omega

/-- The escaped second profile cannot have three further original Links,
even when all three later columns and profiles are left arbitrary. -/
theorem profile_two_no_three_more (p q r : Profile) (x y z : Column)
    (h1 : Link profileTwo x p)
    (h2 : Link p y q)
    (h3 : Link q z r) : False := by
  have hp34 := profile_two_34
  have hp35 := profile_two_35
  have hp36 := secondBarrierSource (⟨36,by omega⟩ : Time)
    (⟨0,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨36,by omega⟩ : Time)=(⟨1,0,4⟩ : Port) at hp36
  have hp37 := secondBarrierSource (⟨37,by omega⟩ : Time)
    (⟨1,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨37,by omega⟩ : Time)=(⟨1,0,0⟩ : Port) at hp37
  have hp38 := secondBarrierSource (⟨38,by omega⟩ : Time)
    (⟨2,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨38,by omega⟩ : Time)=(⟨0,1,4⟩ : Port) at hp38
  have hp39 := secondBarrierSource (⟨39,by omega⟩ : Time)
    (⟨3,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨39,by omega⟩ : Time)=(⟨1,1,0⟩ : Port) at hp39
  have hp40 := secondBarrierSource (⟨40,by omega⟩ : Time)
    (⟨4,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨40,by omega⟩ : Time)=(⟨0,0,4⟩ : Port) at hp40
  have s34 := h1 (⟨34,by omega⟩ : Time)
  change Step 34 (profileTwo ⟨34,by omega⟩) (x ⟨34,by omega⟩)
    (x ⟨35,by omega⟩) (p ⟨34,by omega⟩) at s34
  rw [hp34] at s34
  have hh34 := (h2 (⟨34,by omega⟩ : Time)).1.2.1
  have s35 := h1 (⟨35,by omega⟩ : Time)
  change Step 35 (profileTwo ⟨35,by omega⟩) (x ⟨35,by omega⟩)
    (x ⟨36,by omega⟩) (p ⟨35,by omega⟩) at s35
  rw [hp35] at s35
  have hh35 := (h2 (⟨35,by omega⟩ : Time)).1.2.1
  have s36 := h1 (⟨36,by omega⟩ : Time)
  change Step 36 (profileTwo ⟨36,by omega⟩) (x ⟨36,by omega⟩)
    (x ⟨37,by omega⟩) (p ⟨36,by omega⟩) at s36
  rw [hp36] at s36
  have hh36 := (h2 (⟨36,by omega⟩ : Time)).1.2.1
  have s37 := h1 (⟨37,by omega⟩ : Time)
  change Step 37 (profileTwo ⟨37,by omega⟩) (x ⟨37,by omega⟩)
    (x ⟨38,by omega⟩) (p ⟨37,by omega⟩) at s37
  rw [hp37] at s37
  have hh37 := (h2 (⟨37,by omega⟩ : Time)).1.2.1
  have s38 := h1 (⟨38,by omega⟩ : Time)
  change Step 38 (profileTwo ⟨38,by omega⟩) (x ⟨38,by omega⟩)
    (x ⟨39,by omega⟩) (p ⟨38,by omega⟩) at s38
  rw [hp38] at s38
  have hh38 := (h2 (⟨38,by omega⟩ : Time)).1.2.1
  have s39 := h1 (⟨39,by omega⟩ : Time)
  change Step 39 (profileTwo ⟨39,by omega⟩) (x ⟨39,by omega⟩)
    (x ⟨40,by omega⟩) (p ⟨39,by omega⟩) at s39
  rw [hp39] at s39
  have hh39 := (h2 (⟨39,by omega⟩ : Time)).1.2.1
  have s40 := h1 (⟨40,by omega⟩ : Time)
  change Step 40 (profileTwo ⟨40,by omega⟩) (x ⟨40,by omega⟩)
    (x ⟨41,by omega⟩) (p ⟨40,by omega⟩) at s40
  rw [hp40] at s40
  have hh40 := (h2 (⟨40,by omega⟩ : Time)).1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance]
    at s34 s35 s36 s37 s38 s39 s40
  have hx36 : x (⟨36,by omega⟩ : Time)=3 := by omega
  have hx35 : x (⟨35,by omega⟩ : Time)=11 := by omega
  have hx34 : x (⟨34,by omega⟩ : Time)=4 := by omega
  have hx40 : x (⟨40,by omega⟩ : Time)=4 := by omega
  have hx39 : x (⟨39,by omega⟩ : Time)=11 := by omega
  have hx38 : x (⟨38,by omega⟩ : Time)=17 := by omega
  have hx37 : x (⟨37,by omega⟩ : Time)=8 := by omega
  apply local_two_link_barrier p q r y z h2 h3 <;> omega

#check @profile_two_no_three_more
#print axioms profile_two_no_three_more
end Rec0Rotation.CompactDonorEscapeSecondBarrier
