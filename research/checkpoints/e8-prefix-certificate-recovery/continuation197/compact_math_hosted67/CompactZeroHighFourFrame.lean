import CompactDonorLow30Window
import CompactFiniteColumnCycle
import CompactSpatialTwelvePorts

/-! A four-port frame excludes every finite original terminal continuation.
The successor target is the actual remainder of the same Joined chain. -/
namespace Rec0Rotation.CompactZeroHighFourFrame
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_four_frame_contradiction
    (c : Nat) (w0 w1 w2 w3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (f0 : Step 0 (⟨0,0,0⟩ : Port) x0 x1 w0)
    (f1 : Step 1 (⟨0,1,0⟩ : Port) x1 x2 w1)
    (f2 : Step 2 (⟨1,c,6+c⟩ : Port) x2 x3 w2)
    (f3 : Step 3 (⟨0,1,0⟩ : Port) x3 x4 w3)
    (b0 : w0.hi≤1) (d0 : w0.delay≤9)
    (b1 : w1.hi≤1) (b2 : w2.hi≤1) (b3 : w3.hi≤1) : False := by
  have bc:=f2.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f0 f1 f2 f3
  have zero0 : x0=0 := by omega
  have upper1 : x1≤10 := by omega
  have lower1 : 9≤x1 := by omega
  have lower3 : 9≤x3 := by omega
  have choices : x1=9 ∨ x1=10 := by omega
  rcases choices with nine | ten
  · have nine2 : x2=9 := by omega
    have upper3 : x3≤7 := by omega
    omega
  · have small2 : x2≤1 := by omega
    have zeroC : c=0 := by omega
    have upper3 : x3≤8 := by omega
    omega

theorem zero_high_four_frame_no_terminal_cap
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (j : Epoch) (c : Nat)
    (h36 : p (at80 j 36)=(⟨0,0,0⟩ : Port))
    (h37 : p (at80 j 37)=(⟨0,1,0⟩ : Port))
    (h38 : p (at80 j 38)=(⟨1,c,6+c⟩ : Port))
    (h39 : p (at80 j 39)=(⟨0,1,0⟩ : Port)) :
    ¬Joined cs p (fun i => portFamily i.val (E i)) := by
  intro htail
  cases cs with
  | nil =>
    change p=(fun i => portFamily i.val (E i)) at htail
    have d : (p (at80 j 36)).delay =
        (portFamily (at80 j 36).val (E (at80 j 36))).delay :=
      congrArg (fun q : Profile => (q (at80 j 36)).delay) htail
    rw [h36] at d
    have val36 : (36 : Fin 80).val=36 := rfl
    have hj:=j.isLt
    have choices : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases choices with h0 | h1 | h2
    · simp [at80,val36,portFamily,h0] at d
      omega
    · simp [at80,val36,portFamily,h1] at d
      omega
    · simp [at80,val36,portFamily,h2] at d
      omega
  | cons x xs =>
    obtain ⟨q,hx,hq⟩:=htail
    have hv (i : Time) : Valid i.val (q i) :=
      (joined_rows_physical E xs q hq i).1
    have phase36 : (36 : Fin 80).val%4=0 := by
      change (36 : Nat)%4=0
      decide +kernel
    have phase37 : (37 : Fin 80).val%4=1 := by
      change (37 : Nat)%4=1
      decide +kernel
    have phase38 : (38 : Fin 80).val%4=2 := by
      change (38 : Nat)%4=2
      decide +kernel
    have phase39 : (39 : Fin 80).val%4=3 := by
      change (39 : Nat)%4=3
      decide +kernel
    have f36 : Step 0 (⟨0,0,0⟩ : Port)
        (x (at80 j 36)) (x (at80 j 37)) (q (at80 j 36)) := by
      simpa only [phase36,h36] using
        (lowThirtyLinkAt _ _ _ hx j (36 : Fin 80) (37 : Fin 80) (by rfl))
    have f37 : Step 1 (⟨0,1,0⟩ : Port)
        (x (at80 j 37)) (x (at80 j 38)) (q (at80 j 37)) := by
      simpa only [phase37,h37] using
        (lowThirtyLinkAt _ _ _ hx j (37 : Fin 80) (38 : Fin 80) (by rfl))
    have f38 : Step 2 (⟨1,c,6+c⟩ : Port)
        (x (at80 j 38)) (x (at80 j 39)) (q (at80 j 38)) := by
      simpa only [phase38,h38] using
        (lowThirtyLinkAt _ _ _ hx j (38 : Fin 80) (39 : Fin 80) (by rfl))
    have f39 : Step 3 (⟨0,1,0⟩ : Port)
        (x (at80 j 39)) (x (at80 j 40)) (q (at80 j 39)) := by
      simpa only [phase39,h39] using
        (lowThirtyLinkAt _ _ _ hx j (39 : Fin 80) (40 : Fin 80) (by rfl))
    exact local_four_frame_contradiction
      (f0 := f36) (f1 := f37) (f2 := f38) (f3 := f39)
      (b0 := (hv (at80 j 36)).2.1)
      (d0 := (hv (at80 j 36)).2.2.1)
      (b1 := (hv (at80 j 37)).2.1)
      (b2 := (hv (at80 j 38)).2.1)
      (b3 := (hv (at80 j 39)).2.1)

#print axioms zero_high_four_frame_no_terminal_cap
end Rec0Rotation.CompactZeroHighFourFrame
