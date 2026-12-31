import CompactDonorHighFiftySeam
import Lean.PrivateName

/-! The original high50 readout is joined to the SAME third-Link exits46/47.
The fourth Link supplies the actual third-profile high bound.
No independent validity, canonical profile replacement, or terminal cap
hypothesis is added. -/
namespace Rec0Rotation.CompactDonorHighFiftyLow48
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorHighFiftySeam
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "highFiftyLowPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "highFiftyLowLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem local_high_exit
    (h k : Nat) (bh : h≤1) (bk : k≤1)
    (q46 r46 r47 : Port) (x46 x47 x48 : Nat)
    (d46 : q46.delay=5+q46.hi)
    (g46 : Step 2 q46 x46 x47 r46)
    (g47 : Step 3 (⟨0,1,0⟩ : Port) x47 x48 r47)
    (b47 : r47.hi≤1) (e48 : x48=3+2*h+9*k) :
    k=0 ∧ x47=11+h ∧ r47=(⟨1,1,0⟩ : Port) := by
  have upper47 : x47≤15 := by
    have hb:=g46.1.2.1
    have hm : (x46+q46.lo)%10≤9 := by omega
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g46
    omega
  clear g46 d46
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47
  have upper48 : x48≤11 := by omega
  have hk : k=0 := by omega
  have e47 : x47=11+h := by
    have hc : h=0 ∨ h=1 := by omega
    rcases hc with hz | ho <;> omega
  have rl : r47.lo=1 := by omega
  have rh : r47.hi=1 := by omega
  have rd : r47.delay=0 := by omega
  exact ⟨hk,e47,highFiftyLowPortEq r47 1 1 0 rl rh rd⟩

theorem b_one_four_links_high_fifty_low48
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    (q (at80 j 48)).hi=0 ∧
    y (at80 j 47)=11+(p (at80 j 52)).hi ∧
    r (at80 j 47)=(⟨1,1,0⟩ : Port) := by
  have read:=b_one_four_links_high_fifty B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
  have i44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=44
    rfl
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [i44] using
      ((patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB)
  rcases b_one_third_window B p q r x y hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,qd46,q47,_⟩
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have g46 : Step 2 (q (at80 j 46)) (y (at80 j 46))
      (y (at80 j 47)) (r (at80 j 46)) := by
    simpa only [phase46] using
      (highFiftyLowLinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have g47 : Step 3 (⟨0,1,0⟩ : Port) (y (at80 j 47))
      (y (at80 j 48)) (r (at80 j 47)) := by
    simpa only [phase47,q47] using
      (highFiftyLowLinkAt _ _ _ hthird j (47 : Fin 80) (48 : Fin 80) (by rfl))
  exact local_high_exit
    (h := (p (at80 j 52)).hi) (k := (q (at80 j 48)).hi)
    (bh := (hsecond (at80 j 52)).1.2.1)
    (bk := (hthird (at80 j 48)).1.2.1)
    (d46 := qd46) (g46 := g46) (g47 := g47)
    (b47 := (hfourth (at80 j 47)).1.2.1) (e48 := read.coefficient48)

#print axioms b_one_four_links_high_fifty_low48
end Rec0Rotation.CompactDonorHighFiftyLow48
