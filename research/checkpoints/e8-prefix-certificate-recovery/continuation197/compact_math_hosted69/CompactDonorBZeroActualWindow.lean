import CompactDonorSecondSeam4952
import CompactDonorHigh30Obstruction
import CompactDonorFirstColumnInterface

/-! Necessary actual ports and coefficients for the zero branch at phase45.
The first target stays arbitrary. Four SAME Links supply the high bound
needed at the third target; no canonical donor target is substituted. -/
namespace Rec0Rotation.CompactDonorBZeroActualWindow
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorSecondSeam4952
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem first_values (B : Branches) (j : Epoch) (hB : B j=0) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 42)=4 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 43)=11 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 44)=3 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 45)=4 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 46)=9 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 47)=13 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 48)=7 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 49)=10 := by
  have h42 : bWindowHead 42=4 := (bWindowHeads (10 : Fin 20)).2.1
  have h43 : bWindowHead 43=11 := (bWindowHeads (10 : Fin 20)).2.2.1
  have h44 : bWindowHead 44=3 := (bWindowHeads (10 : Fin 20)).2.2.2
  have h46 : bWindowHead 46=9 := (bWindowHeads (11 : Fin 20)).2.1
  have h47 : bWindowHead 47=13 := (bWindowHeads (11 : Fin 20)).2.2.1
  have h48 : bWindowHead 48=7 := (bWindowHeads (11 : Fin 20)).2.2.2
  have h49 : bWindowHead 49=10 := (bWindowHeads (12 : Fin 20)).1
  have val42 : (42 : Fin 80).val=42 := rfl
  have val43 : (43 : Fin 80).val=43 := rfl
  have val44 : (44 : Fin 80).val=44 := rfl
  have val45 : (45 : Fin 80).val=45 := rfl
  have val46 : (46 : Fin 80).val=46 := rfl
  have val47 : (47 : Fin 80).val=47 := rfl
  have val48 : (48 : Fin 80).val=48 := rfl
  have val49 : (49 : Fin 80).val=49 := rfl
  simp [seamFirstCoefficient,hB,val42,val43,val44,val45,val46,val47,val48,val49,
    h42,h43,h44,h46,h47,h48,h49]

private theorem first_ports (j : Epoch) :
    donorProfile 0 (at80 j 42)=(⟨0,0,7⟩ : Port) ∧
    donorProfile 0 (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j 44)=(⟨1,0,4⟩ : Port) ∧
    donorProfile 0 (at80 j 45)=(⟨1,0,0⟩ : Port) ∧
    donorProfile 0 (at80 j 46)=(⟨0,1,4⟩ : Port) ∧
    donorProfile 0 (at80 j 47)=(⟨1,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j 48)=(⟨0,0,7⟩ : Port) := by
  have h42 : donorPort 0 42=(⟨0,0,7⟩ : Port) := bWindowPorts (2 : Fin 10)
  have h43 : donorPort 0 43=(⟨0,1,0⟩ : Port) := bWindowPorts (3 : Fin 10)
  have h44 : donorPort 0 44=(⟨1,0,4⟩ : Port) := bWindowPorts (4 : Fin 10)
  have h45 : donorPort 0 45=(⟨1,0,0⟩ : Port) := bWindowPorts (5 : Fin 10)
  have h46 : donorPort 0 46=(⟨0,1,4⟩ : Port) := bWindowPorts (6 : Fin 10)
  have h47 : donorPort 0 47=(⟨1,1,0⟩ : Port) := bWindowPorts (7 : Fin 10)
  have h48 : donorPort 0 48=(⟨0,0,7⟩ : Port) := bWindowPorts (8 : Fin 10)
  exact ⟨(bWindowDonorAt 0 j 42).trans h42,
    (bWindowDonorAt 0 j 43).trans h43,(bWindowDonorAt 0 j 44).trans h44,
    (bWindowDonorAt 0 j 45).trans h45,(bWindowDonorAt 0 j 46).trans h46,
    (bWindowDonorAt 0 j 47).trans h47,(bWindowDonorAt 0 j 48).trans h48⟩

private theorem local_first
    (p42 p43 p44 p45 p46 p47 p48 : Port)
    (f42 : Step 2 (⟨0,0,7⟩ : Port) 4 11 p42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) 11 3 p43)
    (f44 : Step 0 (⟨1,0,4⟩ : Port) 3 4 p44)
    (f45 : Step 1 (⟨1,0,0⟩ : Port) 4 9 p45)
    (f46 : Step 2 (⟨0,1,4⟩ : Port) 9 13 p46)
    (f47 : Step 3 (⟨1,1,0⟩ : Port) 13 7 p47)
    (f48 : Step 0 (⟨0,0,7⟩ : Port) 7 10 p48)
    (b42 : p42.hi≤1) (b44 : p44.hi≤1)
    (b46 : p46.hi≤1) (b48 : p48.hi≤1) :
    p42.lo=0 ∧ p42.delay=4+p42.hi ∧ p43=(⟨1,1,0⟩ : Port) ∧
    p44.lo=0 ∧ p44.delay+p44.hi=1 ∧
    p45=(⟨0,0,0⟩ : Port) ∧ p46=(⟨0,1,0⟩ : Port) ∧
    p47=(⟨1,0,0⟩ : Port) ∧ p48.lo=0 ∧ p48.delay+p48.hi=3 := by
  have e42 : p42.lo=0 ∧ p42.delay=4+p42.hi := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f42
    exact ⟨by omega,by omega⟩
  have e43 : p43=(⟨1,1,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f43
    exact seamPortEq _ 1 1 0 (by omega) (by omega) (by omega)
  have e44 : p44.lo=0 ∧ p44.delay+p44.hi=1 := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44
    exact ⟨by omega,by omega⟩
  have e45 : p45=(⟨0,0,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45
    exact seamPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  have e46 : p46=(⟨0,1,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f46
    exact seamPortEq _ 0 1 0 (by omega) (by omega) (by omega)
  have e47 : p47=(⟨1,0,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47
    exact seamPortEq _ 1 0 0 (by omega) (by omega) (by omega)
  have e48 : p48.lo=0 ∧ p48.delay+p48.hi=3 := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f48
    exact ⟨by omega,by omega⟩
  exact ⟨e42.1,e42.2,e43,e44.1,e44.2,e45,e46,e47,e48.1,e48.2⟩

private theorem local_tail
    (p48 q45 q46 q47 q48 : Port) (x45 x46 x47 x48 x49 : Nat)
    (l48 : p48.lo=0) (d48 : p48.delay+p48.hi=3)
    (h45 : Step 1 (⟨0,0,0⟩ : Port) x45 x46 q45)
    (h46 : Step 2 (⟨0,1,0⟩ : Port) x46 x47 q46)
    (h47 : Step 3 (⟨1,0,0⟩ : Port) x47 x48 q47)
    (h48 : Step 0 p48 x48 x49 q48)
    (v45 : q45.hi≤1) (v46 : q46.hi≤1)
    (v47 : q47.hi≤1) (v48 : q48.hi≤1) :
    x45=5+2*p48.hi ∧ x46=11+4*p48.hi ∧
    x47=1+4*p48.hi ∧ x48=3+9*p48.hi ∧
    q45=(⟨0,1,0⟩ : Port) ∧ q46.lo=1 ∧
    q46.delay=1+4*p48.hi+q46.hi ∧
    q47=(⟨0,p48.hi,0⟩ : Port) ∧ q48.lo=p48.hi ∧
    q48.delay+q48.hi+3=p48.hi+x49 := by
  have bp48:=h48.1.2.1
  have bits : p48.hi=0 ∨ p48.hi=1 := by omega
  have e48 : x48=3+9*p48.hi ∧ q48.lo=p48.hi ∧
      q48.delay+q48.hi+3=p48.hi+x49 := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,l48] at h48
    rcases bits with bh | bh <;> exact ⟨by omega,by omega,by omega⟩
  have e47 : x47=1+4*p48.hi ∧ q47=(⟨0,p48.hi,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h47
    have a47 : x47=1+4*p48.hi := by rcases bits with bh | bh <;> omega
    refine ⟨a47,seamPortEq _ 0 p48.hi 0 ?_ ?_ ?_⟩
    · rcases bits with bh | bh <;> omega
    · rcases bits with bh | bh <;> omega
    · omega
  have e46 : x46=11+4*p48.hi ∧ q46.lo=1 ∧
      q46.delay=1+4*p48.hi+q46.hi := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h46
    rcases bits with bh | bh <;> exact ⟨by omega,by omega,by omega⟩
  have e45 : x45=5+2*p48.hi ∧ q45=(⟨0,1,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h45
    have a45 : x45=5+2*p48.hi := by rcases bits with bh | bh <;> omega
    refine ⟨a45,seamPortEq _ 0 1 0 ?_ ?_ ?_⟩
    · omega
    · rcases bits with bh | bh <;> omega
    · omega
  exact ⟨e45.1,e46.1,e47.1,e48.1,e45.2,e46.2.1,e46.2.2,
    e47.2,e48.2.1,e48.2.2⟩

private theorem local_high44_impossible
    (p42 p44 q42 q43 q44 r42 r43 r44 : Port)
    (x42 x43 x44 x45 y42 y43 y44 y45 : Nat)
    (lp42 : p42.lo=0) (dp42 : p42.delay=4+p42.hi)
    (lp44 : p44.lo=0) (dp44 : p44.delay+p44.hi=1)
    (hp44 : p44.hi=1) (lower45 : 5≤x45)
    (h42 : Step 2 p42 x42 x43 q42)
    (h43 : Step 3 (⟨1,1,0⟩ : Port) x43 x44 q43)
    (h44 : Step 0 p44 x44 x45 q44)
    (g42 : Step 2 q42 y42 y43 r42)
    (g43 : Step 3 q43 y43 y44 r43)
    (g44 : Step 0 q44 y44 y45 r44)
    (br43 : r43.hi≤1) : False := by
  have bq42:=g42.1.2.1
  have bq43:=g43.1.2.1
  have bq44:=g44.1.2.1
  have e44 : x44=10 ∧ q44.lo=1 ∧ q44.delay+q44.hi=x45 := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lp44,hp44] at h44
    exact ⟨by omega,by omega,by omega⟩
  have e43 : x43=14 ∧ q43=(⟨1,1,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h43
    refine ⟨by omega,seamPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩
  have e42 : q42=(⟨0,1,0⟩ : Port) := by
    have bp42:=h42.1.2.1
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lp42,dp42] at h42
    have one : p42.hi=1 := by omega
    have nine : x42=9 := by omega
    exact seamPortEq _ 0 1 0 (by omega) (by omega) (by omega)
  have small43 : y43≤9 := by
    rw [e42] at g42
    have em:=g42.2.2.2.2.2.1
    simp [Emit,clock,advance] at em
    omega
  have zero44 : y44=0 := by
    rw [e43.2] at g43
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g43
    omega
  have delay44 : q44.delay=1 := by
    have em:=g44.2.2.2.2.2.1
    simp [Emit,clock,advance,zero44,e44.2.1] at em
    omega
  omega

private theorem local_second_prefix
    (p42 q42 q43 q44 : Port) (H x42 x43 x44 x45 : Nat)
    (lp42 : p42.lo=0) (dp42 : p42.delay=4+p42.hi)
    (hH : H≤1) (a45 : x45=5+2*H)
    (h42 : Step 2 p42 x42 x43 q42)
    (h43 : Step 3 (⟨1,1,0⟩ : Port) x43 x44 q43)
    (h44 : Step 0 (⟨0,0,1⟩ : Port) x44 x45 q44)
    (bq42 : q42.hi≤1) (bq43 : q43.hi≤1) (bq44 : q44.hi≤1) :
    x43=10 ∧ x44=1 ∧ q43=(⟨1,0,0⟩ : Port) ∧
    q44.lo=0 ∧ q44.delay+q44.hi=4+2*H ∧
    q42.delay+p42.hi=6+q42.hi := by
  have e44 : x44=1 ∧ q44.lo=0 ∧ q44.delay+q44.hi=4+2*H := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h44
    exact ⟨by omega,by omega,by omega⟩
  have e43 : x43=10 ∧ q43=(⟨1,0,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h43
    exact ⟨by omega,seamPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩
  have d42 : q42.delay+p42.hi=6+q42.hi := by
    have bp42:=h42.1.2.1
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lp42,dp42] at h42
    have bits : p42.hi=0 ∨ p42.hi=1 := by omega
    rcases bits with hp | hp <;> omega
  exact ⟨e43.1,e44.1,e43.2,e44.2.1,e44.2.2,d42⟩

private theorem local_third44
    (q42 q44 r42 r43 r44 : Port) (A H y42 y43 y44 y45 : Nat)
    (hA : A≤1) (hH : H≤1) (d42 : q42.delay+A=6+q42.hi)
    (l44 : q44.lo=0) (d44 : q44.delay+q44.hi=4+2*H)
    (g42 : Step 2 q42 y42 y43 r42)
    (g43 : Step 3 (⟨1,0,0⟩ : Port) y43 y44 r43)
    (g44 : Step 0 q44 y44 y45 r44) (br43 : r43.hi≤1) :
    q44=(⟨0,1,3+2*H⟩ : Port) ∧
    y43=6+H ∧ y44=13+2*H ∧ r43=(⟨0,0,0⟩ : Port) := by
  have lower43 : 5≤y43 := by
    have em:=g42.2.2.2.2.2.1
    simp [Emit,clock,advance] at em
    omega
  have lower44 : 9≤y44 := by
    have hh:=g43.2.2.2.2.1
    have em:=g43.2.2.2.2.2.1
    change (y43+r43.hi)/10=0 at hh
    simp [Emit,clock,advance] at em
    by_cases h9 : y43=9
    · omega
    · have small : y43+1<10 := by omega
      have small' : y43+r43.hi<10 := by omega
      rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small'] at em
      omega
  have high44 : q44.hi=1 := by
    have hq:=g44.1.2.1
    by_cases one : q44.hi=1
    · exact one
    have zero : q44.hi=0 := by omega
    have hh:=g44.2.2.2.2.1
    have em:=g44.2.2.2.2.2.1
    simp [Emit,clock,advance,l44] at em
    rw [zero] at hh
    have small : y44<10 := by omega
    rw [Nat.mod_eq_of_lt small] at em
    omega
  have eq44 : q44=(⟨0,1,3+2*H⟩ : Port) :=
    seamPortEq _ 0 1 (3+2*H) l44 high44 (by omega)
  have a44 : y44=13+2*H := by
    have ey:=g44.2.1
    have em:=g44.2.2.2.2.2.1
    simp [Emit,clock,advance,l44] at em
    have bits : H=0 ∨ H=1 := by omega
    rcases bits with h | h <;> omega
  have out : y43=6+H ∧ r43=(⟨0,0,0⟩ : Port) := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g43
    have bits : H=0 ∨ H=1 := by omega
    have a43 : y43=6+H := by rcases bits with h | h <;> omega
    refine ⟨a43,seamPortEq _ 0 0 0 ?_ ?_ ?_⟩
    · rcases bits with h | h <;> omega
    · rcases bits with h | h <;> omega
    · omega
  exact ⟨eq44,out.1,a44,out.2⟩

private theorem local_low48_high50
    (q46 r46 r47 r48 : Port) (y46 y47 y48 y49 : Nat)
    (d46 : 1≤q46.delay)
    (g46 : Step 2 q46 y46 y47 r46)
    (g47 : Step 3 (⟨0,0,0⟩ : Port) y47 y48 r47)
    (g48 : Step 0 (⟨0,0,0⟩ : Port) y48 y49 r48) : False := by
  have lower47 : 1≤y47 := by
    have em:=g46.2.2.2.2.2.1
    simp [Emit,clock,advance] at em
    omega
  have zero48 : y48=0 := by
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g48
    omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47
  omega

theorem b_zero_four_links_right_window
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0) :
    p (at80 j 44)=(⟨0,0,1⟩ : Port) ∧
    x (at80 j 43)=10 ∧ x (at80 j 44)=1 ∧
    x (at80 j 45)=5+2*(p (at80 j 48)).hi ∧
    x (at80 j 46)=11+4*(p (at80 j 48)).hi ∧
    x (at80 j 47)=1+4*(p (at80 j 48)).hi ∧
    x (at80 j 48)=3+9*(p (at80 j 48)).hi ∧
    q (at80 j 43)=(⟨1,0,0⟩ : Port) ∧
    q (at80 j 44)=(⟨0,1,3+2*(p (at80 j 48)).hi⟩ : Port) ∧
    q (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    (q (at80 j 46)).lo=1 ∧
    (q (at80 j 46)).delay=1+4*(p (at80 j 48)).hi+(q (at80 j 46)).hi ∧
    q (at80 j 47)=(⟨0,(p (at80 j 48)).hi,0⟩ : Port) ∧
    (q (at80 j 48)).lo=(p (at80 j 48)).hi ∧
    (q (at80 j 48)).delay+(q (at80 j 48)).hi+3=
      (p (at80 j 48)).hi+x (at80 j 49) ∧
    y (at80 j 43)=6+(p (at80 j 48)).hi ∧
    y (at80 j 44)=13+2*(p (at80 j 48)).hi ∧
    r (at80 j 43)=(⟨0,0,0⟩ : Port) ∧
    1≤(p (at80 j 48)).hi+(p (at80 j 50)).hi := by
  obtain ⟨c42,c43,c44,c45,c46,c47,c48,c49⟩ := first_values B j hB
  obtain ⟨d42,d43,d44,d45,d46,d47,d48⟩ := first_ports j
  have phase42 : (42 : Fin 80).val%4=2 := by change (42 : Nat)%4=2; decide +kernel
  have phase43 : (43 : Fin 80).val%4=3 := by change (43 : Nat)%4=3; decide +kernel
  have phase44 : (44 : Fin 80).val%4=0 := by change (44 : Nat)%4=0; decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by change (45 : Nat)%4=1; decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by change (46 : Nat)%4=2; decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by change (47 : Nat)%4=3; decide +kernel
  have phase48 : (48 : Fin 80).val%4=0 := by change (48 : Nat)%4=0; decide +kernel
  have f42 := seamLinkAt _ _ _ hfirst j (42 : Fin 80) (43 : Fin 80) (by rfl)
  have f43 := seamLinkAt _ _ _ hfirst j (43 : Fin 80) (44 : Fin 80) (by rfl)
  have f44 := seamLinkAt _ _ _ hfirst j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have f45 := seamLinkAt _ _ _ hfirst j (45 : Fin 80) (46 : Fin 80) (by rfl)
  have f46 := seamLinkAt _ _ _ hfirst j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have f47 := seamLinkAt _ _ _ hfirst j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have f48 := seamLinkAt _ _ _ hfirst j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase42,c42,c43,d42] at f42
  simp only [phase43,c43,c44,d43] at f43
  simp only [phase44,c44,c45,d44] at f44
  simp only [phase45,c45,c46,d45] at f45
  simp only [phase46,c46,c47,d46] at f46
  simp only [phase47,c47,c48,d47] at f47
  simp only [phase48,c48,c49,d48] at f48
  have h42 := seamLinkAt _ _ _ hsecond j (42 : Fin 80) (43 : Fin 80) (by rfl)
  have h43 := seamLinkAt _ _ _ hsecond j (43 : Fin 80) (44 : Fin 80) (by rfl)
  have h44 := seamLinkAt _ _ _ hsecond j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have h45 := seamLinkAt _ _ _ hsecond j (45 : Fin 80) (46 : Fin 80) (by rfl)
  have h46 := seamLinkAt _ _ _ hsecond j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have h47 := seamLinkAt _ _ _ hsecond j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have h48 := seamLinkAt _ _ _ hsecond j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase42] at h42
  simp only [phase43] at h43
  simp only [phase44] at h44
  simp only [phase45] at h45
  simp only [phase46] at h46
  simp only [phase47] at h47
  simp only [phase48] at h48
  have g42 := seamLinkAt _ _ _ hthird j (42 : Fin 80) (43 : Fin 80) (by rfl)
  have g43 := seamLinkAt _ _ _ hthird j (43 : Fin 80) (44 : Fin 80) (by rfl)
  have g44 := seamLinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have g46 := seamLinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have g47 := seamLinkAt _ _ _ hthird j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have g48 := seamLinkAt _ _ _ hthird j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase42] at g42
  simp only [phase43] at g43
  simp only [phase44] at g44
  simp only [phase46] at g46
  simp only [phase47] at g47
  simp only [phase48] at g48
  obtain ⟨lp42,dp42,ep43,lp44,dp44,ep45,ep46,ep47,lp48,dp48⟩ :=
    local_first _ _ _ _ _ _ _ f42 f43 f44 f45 f46 f47 f48
      h42.1.2.1 h44.1.2.1 h46.1.2.1 h48.1.2.1
  rw [ep43] at h43
  rw [ep45] at h45
  rw [ep46] at h46
  rw [ep47] at h47
  obtain ⟨a45,a46,a47,a48,eq45,lq46,dq46,eq47,lq48,dq48⟩ :=
    local_tail _ _ _ _ _ _ _ _ _ _ lp48 dp48 h45 h46 h47 h48
      (hthird (at80 j 45)).1.2.1 g46.1.2.1 g47.1.2.1 g48.1.2.1
  have high44 : (p (at80 j 44)).hi=0 := by
    by_cases hz : (p (at80 j 44)).hi=0
    · exact hz
    have ho : (p (at80 j 44)).hi=1 := by have hb:=h44.1.2.1; omega
    exact False.elim (local_high44_impossible _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      lp42 dp42 lp44 dp44 ho (by omega) h42 h43 h44 g42 g43 g44
      (hfourth (at80 j 43)).1.2.1)
  have ep44 : p (at80 j 44)=(⟨0,0,1⟩ : Port) :=
    seamPortEq _ 0 0 1 lp44 high44 (by omega)
  rw [ep44] at h44
  obtain ⟨a43,a44,eq43,lq44,dq44,dq42⟩ :=
    local_second_prefix _ _ _ _ _ _ _ _ _ lp42 dp42 h48.1.2.1 a45
      h42 h43 h44 g42.1.2.1 g43.1.2.1 g44.1.2.1
  rw [eq43] at g43
  obtain ⟨eq44,b43,b44,er43⟩ :=
    local_third44 _ _ _ _ _ _ _ _ _ _ _ h42.1.2.1 h48.1.2.1
      dq42 lq44 dq44 g42 g43 g44 (hfourth (at80 j 43)).1.2.1
  have seam := donor_second_seam B p q x hfirst hsecond
    (fun i => (hthird i).1) j
  have lateChoice : 1≤(p (at80 j 48)).hi+(p (at80 j 50)).hi := by
    by_cases positive : 1≤(p (at80 j 48)).hi+(p (at80 j 50)).hi
    · exact positive
    have zero48 : (p (at80 j 48)).hi=0 := by omega
    have zero50 : (p (at80 j 50)).hi=0 := by omega
    have bound52 := (hsecond (at80 j 52)).1.2.1
    have coef49 := seam.coefficient49
    have charge : (q (at80 j 48)).delay+(q (at80 j 48)).hi=0 := by omega
    have zeroQ48 : q (at80 j 48)=(⟨0,0,0⟩ : Port) :=
      seamPortEq _ 0 0 0 (by omega) (by omega) (by omega)
    have zeroQ47 : q (at80 j 47)=(⟨0,0,0⟩ : Port) := by
      simpa only [zero48] using eq47
    rw [zeroQ47] at g47
    rw [zeroQ48] at g48
    exact False.elim (local_low48_high50 _ _ _ _ _ _ _ _ (by omega) g46 g47 g48)
  exact ⟨ep44,a43,a44,a45,a46,a47,a48,eq43,eq44,eq45,lq46,dq46,
    eq47,lq48,dq48,b43,b44,er43,lateChoice⟩

theorem donor_six_links_zero_branch_carries
    (a x y z w v : Column) (p q r s t u : Profile)
    (h0 : Link (donorProfile 0) a p) (h1 : Link p x q)
    (h2 : Link q y r) (h3 : Link r z s)
    (h4 : Link s w t) (h5 : Link t v u) :
    ∃ B : Branches,
      a=Rec0Rotation.CompactDonorSecondBranchPatch.firstColumn B ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, (p (at80 j 30)).hi=0 ∧
        (B j=0 →
          p (at80 j 44)=(⟨0,0,1⟩ : Port) ∧
          q (at80 j 44)=(⟨0,1,3+2*(p (at80 j 48)).hi⟩ : Port) ∧
          y (at80 j 44)=13+2*(p (at80 j 48)).hi ∧
          r (at80 j 43)=(⟨0,0,0⟩ : Port) ∧
          1≤(p (at80 j 48)).hi+(p (at80 j 50)).hi) := by
  obtain ⟨B,ha,hp⟩ :=
    Rec0Rotation.CompactDonorFirstColumnInterface.donor_three_links_firstColumn
      a x y p q r h0 h1 h2
  have hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    rw [Rec0Rotation.CompactDonorFirstColumnInterface.patch_one_eq_firstColumn,← ha]
    exact h0
  have low30 :=
    Rec0Rotation.CompactDonorHigh30Obstruction.donor_six_links_low30
      a x y z w v p q r s t u h0 h1 h2 h3 h4 h5
  refine ⟨B,ha,hp,?_⟩
  intro j
  refine ⟨low30 j,?_⟩
  intro hB
  obtain ⟨p44,_,_,_,_,_,_,_,q44,_,_,_,_,_,_,_,y44,r43,choice⟩ :=
    b_zero_four_links_right_window B p q r s x y z hfirst h1 h2 h3 j hB
  exact ⟨p44,q44,y44,r43,choice⟩

#print axioms b_zero_four_links_right_window
#print axioms donor_six_links_zero_branch_carries
end Rec0Rotation.CompactDonorBZeroActualWindow
