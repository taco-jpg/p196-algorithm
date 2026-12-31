import CompactDonorLow30One38TenContact
import CompactDonorPersistentNinePair
import Lean.PrivateName

/-! The next actual ports after the retained TenContact.
The first endpoint needs only the same sixth/seventh Links.
The second obtains final-profile validity from the supplied Joined tail. -/
namespace Rec0Rotation.CompactDonorTenContactNextModes
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30One38TenContact
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "tenNextPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "tenNextLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem sixth_mid
    (u : Port) (f : Step 2 (⟨0,1,7⟩ : Port) 13 10 u)
    (hu : u.hi≤1) :
    u.lo=1 ∧ u.delay=3+u.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f
  exact ⟨by omega,by omega⟩

private theorem next_exit_bound
    (u38 v38 v39 : Port) (c38 c39 c40 : Nat)
    (ul : u38.lo=1) (ud : u38.delay=3+u38.hi)
    (g38 : Step 2 u38 c38 c39 v38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) c39 c40 v39) :
    c38≤14 := by
  have bu:=g38.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g38 g39
  have upper39 : c39≤9 := by omega
  by_cases hc : c38≤14
  · exact hc
  · have one38 : u38.hi=1 := by omega
    have low38 : v38.lo=1 := by omega
    omega

private theorem next_prefix
    (v36 v37 : Port) (c37 c38 : Nat) (hc38 : c38≤14)
    (g36 : Step 0 (⟨1,1,8⟩ : Port) 17 c37 v36)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) c37 c38 v37) :
    c37=9 ∧ c38=9 ∧ v36.lo=1 ∧ v36.delay+v36.hi=2 ∧
    v37=(⟨1,0,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g36 g37
  have upper37 : c37≤9 := by omega
  have lower37 : 7≤c37 := by omega
  have ec37 : c37=9 := by
    by_cases he : c37=9
    · exact he
    · have upper : c37≤8 := by omega
      have low37 : v37.lo=0 := by omega
      have lower38 : 15≤c38 := by omega
      omega
  exact ⟨ec37,by omega,by omega,by omega,
    tenNextPortEq v37 1 0 0 (by omega) (by omega) (by omega)⟩

private theorem terminal_mid
    (u38 v38 v39 : Port) (c39 c40 : Nat)
    (ul : u38.lo=1) (ud : u38.delay=3+u38.hi)
    (g38 : Step 2 u38 9 c39 v38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) c39 c40 v39)
    (b38 : v38.hi≤1) (b39 : v39.hi≤1) :
    v38.lo=1 ∧ u38.hi=v38.hi ∧ v38.delay+9*v38.hi=9 ∧
    v39.lo=0 ∧ v39.delay=0 ∧
    c39=3+v38.hi ∧ c40=7+2*v38.hi+v39.hi := by
  have cases38 : v38.hi=0 ∨ v38.hi=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g38 g39
  have same38 : u38.hi=v38.hi := by
    rcases cases38 with hh | hh <;> omega
  have ed38 : v38.delay+9*v38.hi=9 := by
    rcases cases38 with hh | hh <;> omega
  have ec39 : c39=3+v38.hi := by omega
  exact ⟨by omega,same38,ed38,by omega,by omega,ec39,by omega⟩

theorem ten_contact_next_readout
    (t u v : Profile) (a b c : Column)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hc : TenContact t u v a b c j) :
    c (at80 j ⟨37,by omega⟩)=9 ∧
    c (at80 j ⟨38,by omega⟩)=9 ∧
    (v (at80 j ⟨36,by omega⟩)).lo=1 ∧
    (v (at80 j ⟨36,by omega⟩)).delay+
      (v (at80 j ⟨36,by omega⟩)).hi=2 ∧
    v (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) := by
  have phase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have f38:=tenNextLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
  rw [hc.t38,hc.b38,hc.b39] at f38
  have g36:=tenNextLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  rw [hc.u36,hc.c36] at g36
  have g37:=tenNextLinkAt _ _ _ hseventh j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at g37
  rw [hc.u37] at g37
  have g38:=tenNextLinkAt _ _ _ hseventh j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=tenNextLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  rw [hc.u39] at g39
  obtain ⟨ul,ud⟩:=sixth_mid _ f38 g38.1.2.1
  have upper38:=next_exit_bound _ _ _ _ _ _ ul ud g38 g39
  exact next_prefix _ _ _ _ upper38 g36 g37

theorem ten_contact_terminal_next_modes
    (t u v : Profile) (a b c : Column)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hc : TenContact t u v a b c j)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (v (at80 j ⟨36,by omega⟩)=(⟨1,0,2⟩ : Port) ∨
     v (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port)) ∧
    (v (at80 j ⟨38,by omega⟩)).lo=1 ∧
    (u (at80 j ⟨38,by omega⟩)).hi=(v (at80 j ⟨38,by omega⟩)).hi ∧
    (v (at80 j ⟨38,by omega⟩)).delay+
      9*(v (at80 j ⟨38,by omega⟩)).hi=9 ∧
    (v (at80 j ⟨39,by omega⟩)).lo=0 ∧
    (v (at80 j ⟨39,by omega⟩)).delay=0 ∧
    c (at80 j ⟨39,by omega⟩)=3+(v (at80 j ⟨38,by omega⟩)).hi ∧
    c (at80 j ⟨40,by omega⟩)=7+2*(v (at80 j ⟨38,by omega⟩)).hi+
      (v (at80 j ⟨39,by omega⟩)).hi ∧
    1≤(v (at80 j ⟨38,by omega⟩)).hi+(v (at80 j ⟨39,by omega⟩)).hi := by
  obtain ⟨_,ec38,lv36,dv36,_⟩:=
    ten_contact_next_readout t u v a b c hsixth hseventh j hc
  have hv : ∀ i : Time, Valid i.val (v i) :=
    fun i => (joined_rows_physical E cs v htail i).1
  have bv36:=(hv (at80 j ⟨36,by omega⟩)).2.1
  have modes36 :
      v (at80 j ⟨36,by omega⟩)=(⟨1,0,2⟩ : Port) ∨
      v (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port) := by
    by_cases hz : (v (at80 j ⟨36,by omega⟩)).hi=0
    · exact Or.inl (tenNextPortEq _ 1 0 2 lv36 hz (by omega))
    · have ho : (v (at80 j ⟨36,by omega⟩)).hi=1 := by omega
      exact Or.inr (tenNextPortEq _ 1 1 1 lv36 ho (by omega))
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have f38:=tenNextLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
  rw [hc.t38,hc.b38,hc.b39] at f38
  have g38:=tenNextLinkAt _ _ _ hseventh j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=tenNextLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  rw [hc.u39] at g39
  obtain ⟨ul,ud⟩:=sixth_mid _ f38 g38.1.2.1
  rw [ec38] at g38
  obtain ⟨lv38,same38,dv38,lv39,dv39,ec39,ec40⟩:=
    terminal_mid _ _ _ _ _ ul ud g38 g39
      (hv (at80 j ⟨38,by omega⟩)).2.1
      (hv (at80 j ⟨39,by omega⟩)).2.1
  have positive :
      1≤(v (at80 j ⟨38,by omega⟩)).hi+(v (at80 j ⟨39,by omega⟩)).hi := by
    by_cases hp :
        1≤(v (at80 j ⟨38,by omega⟩)).hi+(v (at80 j ⟨39,by omega⟩)).hi
    · exact hp
    · have hz38 : (v (at80 j ⟨38,by omega⟩)).hi=0 := by omega
      have hz39 : (v (at80 j ⟨39,by omega⟩)).hi=0 := by omega
      have ev38 : v (at80 j ⟨38,by omega⟩)=(⟨1,0,9⟩ : Port) :=
        tenNextPortEq _ 1 0 9 lv38 hz38 (by omega)
      have ev39 : v (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) :=
        tenNextPortEq _ 0 0 0 lv39 hz39 dv39
      have hj:=j.isLt
      have hphase : (at80 j ⟨38,by omega⟩).val%4=2 := by
        dsimp only [at80]
        omega
      have hnext : tick (at80 j ⟨38,by omega⟩)=at80 j ⟨39,by omega⟩ := by
        apply Fin.ext
        dsimp only [tick,at80]
        omega
      have pair : NinePair v (at80 j ⟨38,by omega⟩) :=
        ⟨ev38,by simpa only [hnext] using ev39⟩
      exact False.elim ((nine_pair_no_terminal_cap E cs v _ hphase pair) htail)
  exact ⟨modes36,lv38,same38,dv38,lv39,dv39,ec39,ec40,positive⟩

#print axioms ten_contact_next_readout
#print axioms ten_contact_terminal_next_modes
end Rec0Rotation.CompactDonorTenContactNextModes
