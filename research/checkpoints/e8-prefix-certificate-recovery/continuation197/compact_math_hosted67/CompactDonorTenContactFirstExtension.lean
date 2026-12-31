import CompactDonorTenContactNextModes
import Lean.PrivateName

namespace Rec0Rotation.CompactDonorTenContactFirstExtension
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactDonorTenContactNextModes
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "tenExtPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "tenExtLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem next102
    (w34 w35 w36 : Port) (d34 d35 d36 d37 : Nat)
    (g34 : Step 2 (⟨1,0,9⟩ : Port) d34 d35 w34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) d35 d36 w35)
    (g36 : Step 0 (⟨1,0,2⟩ : Port) d36 d37 w36)
    (h34 : w34.hi≤1) (h35 : w35.hi≤1) (h36 : w36.hi≤1) :
    d34=0 ∧ d35=10 ∧ d36=1 ∧ w34.lo=0 ∧
    w34.delay=w34.hi ∧ w35=(⟨1,1,0⟩ : Port) ∧ w36.lo=0 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g34 g35 g36
  have ed34 : d34=0 := by omega
  have ed35 : d35=10 := by omega
  have ed36 : d36=1 := by omega
  exact ⟨ed34,ed35,ed36,by omega,by omega,
    tenExtPortEq w35 1 1 0 (by omega) (by omega) (by omega),by omega⟩

private theorem next111
    (w34 w35 w36 : Port) (d34 d35 d36 d37 : Nat)
    (g34 : Step 2 (⟨1,0,9⟩ : Port) d34 d35 w34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) d35 d36 w35)
    (g36 : Step 0 (⟨1,1,1⟩ : Port) d36 d37 w36)
    (h34 : w34.hi≤1) (h35 : w35.hi≤1) (h36 : w36.hi≤1) :
    d34=5 ∧ d35=15 ∧ d36=10 ∧ w34.lo=0 ∧
    w34.delay=5+w34.hi ∧ w35=(⟨1,0,0⟩ : Port) ∧ w36.lo=1 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g34 g35 g36
  have ed34 : d34=5 := by omega
  have ed35 : d35=15 := by omega
  have ed36 : d36=10 := by omega
  exact ⟨ed34,ed35,ed36,by omega,by omega,
    tenExtPortEq w35 1 0 0 (by omega) (by omega) (by omega),by omega⟩

theorem ten_contact_first_extension
    (t u v w : Profile) (a b c d : Column)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hc : TenContact t u v a b c j)
    (hnext : Link v d w) (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs w (fun i => portFamily i.val (E i))) :
    (v (at80 j ⟨36,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
     d (at80 j ⟨34,by omega⟩)=0 ∧ d (at80 j ⟨35,by omega⟩)=10 ∧
     d (at80 j ⟨36,by omega⟩)=1 ∧ (w (at80 j ⟨34,by omega⟩)).lo=0 ∧
     (w (at80 j ⟨34,by omega⟩)).delay=(w (at80 j ⟨34,by omega⟩)).hi ∧
     w (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
     (w (at80 j ⟨36,by omega⟩)).lo=0) ∨
    (v (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port) ∧
     d (at80 j ⟨34,by omega⟩)=5 ∧ d (at80 j ⟨35,by omega⟩)=15 ∧
     d (at80 j ⟨36,by omega⟩)=10 ∧ (w (at80 j ⟨34,by omega⟩)).lo=0 ∧
     (w (at80 j ⟨34,by omega⟩)).delay=5+(w (at80 j ⟨34,by omega⟩)).hi ∧
     w (at80 j ⟨35,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
     (w (at80 j ⟨36,by omega⟩)).lo=1) := by
  have hcap : Joined (d::cs) v (fun i => portFamily i.val (E i)) :=
    ⟨w,hnext,htail⟩
  have modes := (ten_contact_terminal_next_modes
    t u v a b c hsixth hseventh j hc E (d::cs) hcap).1
  have hw := fun i => (joined_rows_physical E cs w htail i).1
  have phase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have g34:=tenExtLinkAt _ _ _ hnext j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at g34
  have phase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have g35:=tenExtLinkAt _ _ _ hnext j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at g35
  have phase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have g36:=tenExtLinkAt _ _ _ hnext j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  rw [hc.v34] at g34
  rw [hc.v35] at g35
  rcases modes with h | h
  · rw [h] at g36
    exact Or.inl ⟨h,next102 _ _ _ _ _ _ _ g34 g35 g36
      (hw (at80 j ⟨34,by omega⟩)).2.1 (hw (at80 j ⟨35,by omega⟩)).2.1 (hw (at80 j ⟨36,by omega⟩)).2.1⟩
  · rw [h] at g36
    exact Or.inr ⟨h,next111 _ _ _ _ _ _ _ g34 g35 g36
      (hw (at80 j ⟨34,by omega⟩)).2.1 (hw (at80 j ⟨35,by omega⟩)).2.1 (hw (at80 j ⟨36,by omega⟩)).2.1⟩

#print axioms ten_contact_first_extension
end Rec0Rotation.CompactDonorTenContactFirstExtension
