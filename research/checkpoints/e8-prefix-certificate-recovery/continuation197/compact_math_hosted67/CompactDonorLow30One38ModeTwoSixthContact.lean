import CompactDonorLow30One38ModeTwoFifthContact

/-! Actual sixth-column contact of the coefficient-two C1 branch.
The seven original Links remain shared, and no final-target validity is added. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
open Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_sixth_data
    (A : Nat) (t44 u39 u40 u41 u42 u43 u44 : Port)
    (b39 b40 b41 b42 b43 b44 b45 : Nat)
    (lt44 : t44.lo=0) (dt44 : t44.delay+t44.hi+1=A)
    (rangeA : A=3 ∨ A=4 ∨ A=7 ∨ A=8)
    (g39 : Step 3 (⟨0,0,0⟩ : Port) b39 b40 u39)
    (g40 : Step 0 (⟨0,1,3⟩ : Port) b40 b41 u40)
    (g41 : Step 1 (⟨0,1,0⟩ : Port) b41 b42 u41)
    (g42 : Step 2 (⟨0,0,8⟩ : Port) b42 b43 u42)
    (g43 : Step 3 (⟨1,1,0⟩ : Port) b43 b44 u43)
    (g44 : Step 0 t44 b44 b45 u44)
    (bu39 : u39.hi≤1) (bu40 : u40.hi≤1) (du40 : u40.delay≤9)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1)
    (bu43 : u43.hi≤1) (bu44 : u44.hi≤1) :
    b39=6 ∧ b40=13 ∧ u39=(⟨0,1,0⟩ : Port) ∧
    u40.lo=1 ∧ u40.delay+u40.hi+3=b41 ∧
    u42.lo=0 ∧ u42.delay=b42+u42.hi ∧ u44.lo=t44.hi ∧
    ((A=3 ∧ t44.hi=0 ∧ b41=11 ∧ b42=2 ∧ b43=10 ∧ b44=2 ∧
      u41=(⟨1,0,0⟩ : Port) ∧ u43=(⟨1,1,0⟩ : Port)) ∨
     (A=3 ∧ t44.hi=1 ∧ b41=13 ∧ b42=7 ∧ b43=15 ∧ b44=11 ∧
      u41=(⟨1,1,0⟩ : Port) ∧ u43=(⟨1,0,0⟩ : Port)) ∨
     (A=4 ∧ t44.hi=0 ∧ b41=11 ∧ b42=3 ∧ b43=11 ∧ b44=3 ∧
      u41=(⟨1,1,0⟩ : Port) ∧ u43=(⟨1,0,0⟩ : Port)) ∨
     (A=4 ∧ t44.hi=1 ∧ b41=13 ∧ b42=7 ∧ b43=15 ∧ b44=12 ∧
      u41=(⟨1,1,0⟩ : Port) ∧ u43=(⟨1,1,0⟩ : Port)) ∨
     (A=7 ∧ t44.hi=0 ∧ b41=12 ∧ b42=4 ∧ b43=12 ∧ b44=6 ∧
      u41=(⟨1,0,0⟩ : Port) ∧ u43=(⟨1,1,0⟩ : Port)) ∨
     (A=7 ∧ t44.hi=1 ∧ b41=9 ∧ b42=9 ∧ b43=17 ∧ b44=15 ∧
      u41=(⟨0,1,0⟩ : Port) ∧ u43=(⟨1,0,0⟩ : Port)) ∨
     (A=8 ∧ t44.hi=0 ∧ b41=12 ∧ b42=5 ∧ b43=13 ∧ b44=7 ∧
      u41=(⟨1,1,0⟩ : Port) ∧ u43=(⟨1,0,0⟩ : Port)) ∨
     (A=8 ∧ t44.hi=1 ∧ b41=9 ∧ b42=9 ∧ b43=17 ∧ b44=16 ∧
      u41=(⟨0,1,0⟩ : Port) ∧ u43=(⟨1,1,0⟩ : Port))) := by
  have bt44:=g44.1.2.1
  have high39:=g39.2.2.2.2.1
  have high40:=g40.2.2.2.2.1
  have high41:=g41.2.2.2.2.1
  have high42:=g42.2.2.2.2.1
  have high43:=g43.2.2.2.2.1
  have high44:=g44.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt44]
    at g39 g40 g41 g42 g43 g44
  have boundsA : 3≤A ∧ A≤8 := by
    rcases rangeA with h3 | h4 | h7 | h8 <;> omega
  have bit44 : t44.hi=0 ∨ t44.hi=1 := by omega
  have eb40 : b40=13 := by omega
  have eb39 : b39=6 := by omega
  have upper41 : b41≤13 := by omega
  have equation44 : b44+1=A+9*t44.hi := by
    rcases bit44 with n0 | n1 <;> omega
  have low44 : u44.lo=t44.hi := by
    rcases bit44 with n0 | n1 <;> omega
  have eu39 : u39=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)
  refine ⟨eb39,eb40,eu39,by omega,by omega,by omega,by omega,low44,?_⟩
  rcases rangeA with h3 | h4 | h7 | h8 <;> rcases bit44 with n0 | n1
  · exact Or.inl (⟨h3,n0,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩)
  · exact Or.inr (Or.inl (⟨h3,n1,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨h4,n0,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨h4,n1,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h7,n0,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h7,n1,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h8,n0,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h8,n1,by omega,by omega,by omega,by omega,
      lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩)))))))

private theorem local_seven_seven_high_impossible
    (u44 u45 v42 v43 v44 : Port)
    (b45 b46 c42 c43 c44 c45 : Nat)
    (lu44 : u44.lo=1)
    (g44 : Step 0 (⟨0,1,5⟩ : Port) 15 b45 u44)
    (g45 : Step 1 (⟨0,1,0⟩ : Port) b45 b46 u45)
    (n42 : Step 2 (⟨0,0,9⟩ : Port) c42 c43 v42)
    (n43 : Step 3 (⟨1,0,0⟩ : Port) c43 c44 v43)
    (n44 : Step 0 u44 c44 c45 v44)
    (bu44 : u44.hi≤1) (bu45 : u45.hi≤1) : False := by
  have high44:=g44.2.2.2.2.1
  have high45:=g45.2.2.2.2.1
  have finalHigh42:=n42.2.2.2.2.1
  have finalHigh43:=n43.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu44]
    at g44 g45 n42 n43 n44
  have ec43 : c43=9 := by omega
  have ec44 : c44=9 := by omega
  have zeroDelay : u44.delay=0 := by omega
  have upper45 : b45≤6 := by omega
  have lower45 : 9≤b45 := by omega
  omega

theorem b_one_mode_two_zero50_sixth_contact
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1)
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (hzero : (p (at80 j 50)).hi=0) :
    (a (at80 j 45)=7 → (t (at80 j 44)).hi=0) ∧
    b (at80 j 39)=6 ∧ b (at80 j 40)=13 ∧ u (at80 j 39)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j 40)).lo=1 ∧ (u (at80 j 40)).delay+(u (at80 j 40)).hi+3=b (at80 j 41) ∧
    (u (at80 j 42)).lo=0 ∧ (u (at80 j 42)).delay=b (at80 j 42)+(u (at80 j 42)).hi ∧
    (u (at80 j 44)).lo=(t (at80 j 44)).hi ∧
    ((a (at80 j 45)=3 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=11 ∧ b (at80 j 42)=2 ∧ b (at80 j 43)=10 ∧ b (at80 j 44)=2 ∧
      u (at80 j 41)=(⟨1,0,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port)) ∨
     (a (at80 j 45)=3 ∧ (t (at80 j 44)).hi=1 ∧
      b (at80 j 41)=13 ∧ b (at80 j 42)=7 ∧ b (at80 j 43)=15 ∧ b (at80 j 44)=11 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,0,0⟩ : Port)) ∨
     (a (at80 j 45)=4 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=11 ∧ b (at80 j 42)=3 ∧ b (at80 j 43)=11 ∧ b (at80 j 44)=3 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,0,0⟩ : Port)) ∨
     (a (at80 j 45)=4 ∧ (t (at80 j 44)).hi=1 ∧
      b (at80 j 41)=13 ∧ b (at80 j 42)=7 ∧ b (at80 j 43)=15 ∧ b (at80 j 44)=12 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port)) ∨
     (a (at80 j 45)=7 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=12 ∧ b (at80 j 42)=4 ∧ b (at80 j 43)=12 ∧ b (at80 j 44)=6 ∧
      u (at80 j 41)=(⟨1,0,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port)) ∨
     (a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=0 ∧
      b (at80 j 41)=12 ∧ b (at80 j 42)=5 ∧ b (at80 j 43)=13 ∧ b (at80 j 44)=7 ∧
      u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,0,0⟩ : Port)) ∨
     (a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=1 ∧
      b (at80 j 41)=9 ∧ b (at80 j 42)=9 ∧ b (at80 j 43)=17 ∧ b (at80 j 44)=16 ∧
      u (at80 j 41)=(⟨0,1,0⟩ : Port) ∧ u (at80 j 43)=(⟨1,1,0⟩ : Port))) := by
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  obtain ⟨_,_,_,et40,et41,et42,lt45,dt45,_,_,modes45⟩ :=
    b_one_mode_two_zero50_fifth_contact B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  obtain ⟨_,_,_,_,es44,_,_,ea44,_,et43⟩ :=
    b_one_mode_two_zero50_zero46 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have range45 : a (at80 j 45)=3 ∨ a (at80 j 45)=4 ∨
      a (at80 j 45)=7 ∨ a (at80 j 45)=8 := by
    rcases modes45 with m1 | m2 | m3 | m4 | m5 | m6
    · obtain ⟨_,ha,_,_,_⟩ := m1
      omega
    · obtain ⟨_,ha,_,_,_⟩ := m2
      omega
    · obtain ⟨_,ha,_,_,_⟩ := m3
      omega
    · obtain ⟨_,ha,_,_,_⟩ := m4
      omega
    · obtain ⟨_,ha,_,_,_⟩ := m5
      omega
    · obtain ⟨_,ha,_,_,_⟩ := m6
      omega
  have index38 : (⟨38,by omega⟩ : Fin 80)=(38 : Fin 80) := by
    apply Fin.ext
    change (38 : Nat)=(38 : Fin 80).val
    decide +kernel
  have index39 : (⟨39,by omega⟩ : Fin 80)=(39 : Fin 80) := by
    apply Fin.ext
    change (39 : Nat)=(39 : Fin 80).val
    decide +kernel
  have hm : a (at80 j 38)=2 := by
    simpa only [index38] using hmode
  have middle := b_one_one38_middle_modes B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38
  simp only [index38,index39] at middle
  obtain ⟨_,_,_,middleModes⟩ := middle
  have et39 : t (at80 j 39)=(⟨0,0,0⟩ : Port) := by
    rcases middleModes with m1 | m2 | m3
    · have h := m1.2.1
      omega
    · exact m2.2.2.2.2.2.2
    · have h := m3.2.1
      omega
  have phase39 : ((39 : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((40 : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((41 : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : ((42 : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : ((43 : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : ((44 : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : ((45 : Fin 80).val%4)=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have f44 : Step 0 (⟨1,0,2⟩ : Port) 1 (a (at80 j 45))
      (t (at80 j 44)) := by
    simpa only [phase44,es44,ea44] using
      (lowThirtyLinkAt s t a hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have data44 : (t (at80 j 44)).lo=0 ∧
      (t (at80 j 44)).delay+(t (at80 j 44)).hi+1=a (at80 j 45) := by
    have bt44 := (ht (at80 j 44)).2.1
    have high44 := f44.2.2.2.2.1
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44
    exact ⟨by omega,by omega⟩
  have g39 : Step 3 (⟨0,0,0⟩ : Port) (b (at80 j 39))
      (b (at80 j 40)) (u (at80 j 39)) := by
    simpa only [phase39,et39] using
      (lowThirtyLinkAt t u b hsixth j (39 : Fin 80) (40 : Fin 80) (by rfl))
  have g40 : Step 0 (⟨0,1,3⟩ : Port) (b (at80 j 40))
      (b (at80 j 41)) (u (at80 j 40)) := by
    simpa only [phase40,et40] using
      (lowThirtyLinkAt t u b hsixth j (40 : Fin 80) (41 : Fin 80) (by rfl))
  have g41 : Step 1 (⟨0,1,0⟩ : Port) (b (at80 j 41))
      (b (at80 j 42)) (u (at80 j 41)) := by
    simpa only [phase41,et41] using
      (lowThirtyLinkAt t u b hsixth j (41 : Fin 80) (42 : Fin 80) (by rfl))
  have g42 : Step 2 (⟨0,0,8⟩ : Port) (b (at80 j 42))
      (b (at80 j 43)) (u (at80 j 42)) := by
    simpa only [phase42,et42] using
      (lowThirtyLinkAt t u b hsixth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have g43 : Step 3 (⟨1,1,0⟩ : Port) (b (at80 j 43))
      (b (at80 j 44)) (u (at80 j 43)) := by
    simpa only [phase43,et43] using
      (lowThirtyLinkAt t u b hsixth j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have g44 : Step 0 (t (at80 j 44)) (b (at80 j 44))
      (b (at80 j 45)) (u (at80 j 44)) := by
    simpa only [phase44] using
      (lowThirtyLinkAt t u b hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨eb39,eb40,eu39,lu40,du40,lu42,du42,lu44,modes⟩ :=
    local_sixth_data (a (at80 j 45)) (t (at80 j 44))
      (u (at80 j 39)) (u (at80 j 40)) (u (at80 j 41))
      (u (at80 j 42)) (u (at80 j 43)) (u (at80 j 44))
      (b (at80 j 39)) (b (at80 j 40)) (b (at80 j 41))
      (b (at80 j 42)) (b (at80 j 43)) (b (at80 j 44)) (b (at80 j 45))
      data44.1 data44.2 range45 g39 g40 g41 g42 g43 g44
      (hu (at80 j 39)).2.1 (hu (at80 j 40)).2.1 (hu (at80 j 40)).2.2.1
      (hu (at80 j 41)).2.1 (hu (at80 j 42)).2.1
      (hu (at80 j 43)).2.1 (hu (at80 j 44)).2.1
  have excluded : ¬(a (at80 j 45)=7 ∧ (t (at80 j 44)).hi=1) := by
    rintro ⟨ha,hn⟩
    have high45 : (t (at80 j 45)).hi=1 := by
      rcases modes45 with m1 | m2 | m3 | m4 | m5 | m6
      · obtain ⟨_,ha',_,_,hh⟩ := m1
        omega
      · obtain ⟨_,ha',_,_,hh⟩ := m2
        omega
      · obtain ⟨_,ha',_,_,hh⟩ := m3
        omega
      · obtain ⟨_,ha',_,_,hh⟩ := m4
        omega
      · obtain ⟨_,ha',_,_,hh⟩ := m5
        omega
      · obtain ⟨_,ha',_,_,hh⟩ := m6
        omega
    have et45 : t (at80 j 45)=(⟨0,1,0⟩ : Port) :=
      lowThirtyPortEq _ 0 1 0 lt45 high45 dt45
    have et44 : t (at80 j 44)=(⟨0,1,5⟩ : Port) :=
      lowThirtyPortEq _ 0 1 5 data44.1 hn (by have hd:=data44.2; omega)
    have selected : b (at80 j 42)=9 ∧ b (at80 j 44)=15 ∧
        u (at80 j 43)=(⟨1,0,0⟩ : Port) := by
      rcases modes with m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8
      · have hA:=m1.1
        have hN:=m1.2.1
        omega
      · have hA:=m2.1
        have hN:=m2.2.1
        omega
      · have hA:=m3.1
        have hN:=m3.2.1
        omega
      · have hA:=m4.1
        have hN:=m4.2.1
        omega
      · have hA:=m5.1
        have hN:=m5.2.1
        omega
      · obtain ⟨_,_,_,h42,_,h44,_,hp43⟩ := m6
        exact ⟨h42,h44,hp43⟩
      · have hA:=m7.1
        have hN:=m7.2.1
        omega
      · have hA:=m8.1
        have hN:=m8.2.1
        omega
    obtain ⟨eb42,eb44,eu43⟩ := selected
    have boundDelay42 := (hu (at80 j 42)).2.2.1
    have zero42 : (u (at80 j 42)).hi=0 := by omega
    have eu42 : u (at80 j 42)=(⟨0,0,9⟩ : Port) :=
      lowThirtyPortEq _ 0 0 9 lu42 zero42 (by omega)
    have one44 : (u (at80 j 44)).lo=1 := by
      simpa only [hn] using lu44
    have gg44 : Step 0 (⟨0,1,5⟩ : Port) 15 (b (at80 j 45))
        (u (at80 j 44)) := by
      simpa only [et44,eb44] using g44
    have g45 : Step 1 (⟨0,1,0⟩ : Port) (b (at80 j 45))
        (b (at80 j 46)) (u (at80 j 45)) := by
      simpa only [phase45,et45] using
        (lowThirtyLinkAt t u b hsixth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have n42 : Step 2 (⟨0,0,9⟩ : Port) (c (at80 j 42))
        (c (at80 j 43)) (v (at80 j 42)) := by
      simpa only [phase42,eu42] using
        (lowThirtyLinkAt u v c hseventh j (42 : Fin 80) (43 : Fin 80) (by rfl))
    have n43 : Step 3 (⟨1,0,0⟩ : Port) (c (at80 j 43))
        (c (at80 j 44)) (v (at80 j 43)) := by
      simpa only [phase43,eu43] using
        (lowThirtyLinkAt u v c hseventh j (43 : Fin 80) (44 : Fin 80) (by rfl))
    have n44 : Step 0 (u (at80 j 44)) (c (at80 j 44))
        (c (at80 j 45)) (v (at80 j 44)) := by
      simpa only [phase44] using
        (lowThirtyLinkAt u v c hseventh j (44 : Fin 80) (45 : Fin 80) (by rfl))
    exact local_seven_seven_high_impossible
      (u (at80 j 44)) (u (at80 j 45))
      (v (at80 j 42)) (v (at80 j 43)) (v (at80 j 44))
      (b (at80 j 45)) (b (at80 j 46))
      (c (at80 j 42)) (c (at80 j 43)) (c (at80 j 44)) (c (at80 j 45))
      one44 gg44 g45 n42 n43 n44
      (hu (at80 j 44)).2.1 (hu (at80 j 45)).2.1
  have sevenLow : a (at80 j 45)=7 → (t (at80 j 44)).hi=0 := by
    intro ha
    have ht44 := (ht (at80 j 44)).2.1
    by_cases hz : (t (at80 j 44)).hi=0
    · exact hz
    · have ho : (t (at80 j 44)).hi=1 := by omega
      exact False.elim (excluded ⟨ha,ho⟩)
  refine ⟨sevenLow,eb39,eb40,eu39,lu40,du40,lu42,du42,lu44,?_⟩
  rcases modes with m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8
  · exact Or.inl m1
  · exact Or.inr (Or.inl m2)
  · exact Or.inr (Or.inr (Or.inl m3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl m4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m5))))
  · exact False.elim (excluded ⟨m6.1,m6.2.1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m7)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (m8))))))

#print axioms b_one_mode_two_zero50_sixth_contact
end Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact
