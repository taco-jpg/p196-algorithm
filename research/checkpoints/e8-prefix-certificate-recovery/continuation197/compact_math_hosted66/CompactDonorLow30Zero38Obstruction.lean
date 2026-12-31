import CompactDonorLow30Zero38Seventh

/-! Exclusion of the zero38 alternative under eight SAME original Links.
The eighth Link supplies validity of the actual seventh target. -/
namespace Rec0Rotation.CompactDonorLow30Zero38Obstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30Zero38Seventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_zero38_contradiction
    (t38 u34 u36 u37 u38 u39 v32 v33 v34 v35 v36 : Port)
    (b37 b38 b39 b40 c32 c33 c34 c35 c36 c37 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (lu34 : u34.lo=0) (du34 : u34.delay=u34.hi) (lu36 : u36.lo=0)
    (f36 : Step 0 (⟨1,0,3⟩ : Port) 2 b37 u36)
    (f37 : Step 1 (⟨0,0,0⟩ : Port) b37 b38 u37)
    (f38 : Step 2 t38 b38 b39 u38)
    (f39 : Step 3 (⟨1,0,0⟩ : Port) b39 b40 u39)
    (g32 : Step 0 (⟨0,1,9⟩ : Port) c32 c33 v32)
    (g33 : Step 1 (⟨1,1,0⟩ : Port) c33 c34 v33)
    (g34 : Step 2 u34 c34 c35 v34)
    (g35 : Step 3 (⟨0,0,0⟩ : Port) c35 c36 v35)
    (g36 : Step 0 u36 c36 c37 v36)
    (bu37 : u37.hi≤1) (bu38 : u38.hi≤1)
    (bv32 : v32.hi≤1) (dv32 : v32.delay≤9)
    (bv33 : v33.hi≤1) (bv34 : v34.hi≤1)
    (bv35 : v35.hi≤1) (bv36 : v36.hi≤1) : False := by
  have bt38:=f38.1.2.1
  have bu34:=g34.1.2.1
  have bu36:=g36.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f36 f37 f38 f39 g32 g33 g34 g35 g36
  have a32 : c32=9 := by omega
  have a33 : c33=9 := by omega
  have a34 : c34=0 := by omega
  have zero34 : u34.hi=0 := by omega
  have a35 : c35=0 := by omega
  have bound36 : c36≤1 := by omega
  have zero36 : u36.hi=0 := by omega
  have delay36 : u36.delay≤1 := by omega
  have range37 : 2≤b37 ∧ b37≤3 := by omega
  have range38 : 4≤b38 ∧ b38≤7 := by omega
  have zeroT38 : t38.hi=0 := by omega
  have lower39 : 10≤b39 := by omega
  omega

theorem b_one_zero_zero_eight_links_high38
    (B : Branches) (p q r s t u v w : Profile) (x y z a b c d : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v) (heighth : Link v d w)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    (p (at80 j ⟨38,by omega⟩)).hi=1 := by
  have bp:=(hsecond (at80 j ⟨38,by omega⟩)).1.2.1
  by_cases hzero : (p (at80 j ⟨38,by omega⟩)).hi=0
  · exfalso
    have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
    have hv : ∀ i : Time, Valid i.val (v i) := fun i => (heighth i).1
    obtain ⟨_,_,_,_,_,_,_,_,_,et36,et37,lt38,dt38,et39,
        _,_,_,_,b36two,eu32,eu33,lu34,du34,eu35,lu36⟩ :=
      b_one_zero38_seven_links B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 hzero
    have phase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
      change (32 : Nat)%4=0
      decide +kernel
    have phase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
      change (33 : Nat)%4=1
      decide +kernel
    have phase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
      change (34 : Nat)%4=2
      decide +kernel
    have phase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
      change (35 : Nat)%4=3
      decide +kernel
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
    have f36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
    simp only [phase36] at f36
    have f37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
    simp only [phase37] at f37
    have f38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
    simp only [phase38] at f38
    have f39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
    simp only [phase39] at f39
    have g32:=lowThirtyLinkAt _ _ _ hseventh j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    simp only [phase32] at g32
    have g33:=lowThirtyLinkAt _ _ _ hseventh j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
    simp only [phase33] at g33
    have g34:=lowThirtyLinkAt _ _ _ hseventh j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
    simp only [phase34] at g34
    have g35:=lowThirtyLinkAt _ _ _ hseventh j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
    simp only [phase35] at g35
    have g36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
    simp only [phase36] at g36
    rw [et36,b36two] at f36
    rw [et37] at f37
    rw [et39] at f39
    rw [eu32] at g32
    rw [eu33] at g33
    rw [eu35] at g35
    exact local_zero38_contradiction
      (lt38 := lt38) (dt38 := dt38) (lu34 := lu34) (du34 := du34) (lu36 := lu36)
      (f36 := f36) (f37 := f37) (f38 := f38) (f39 := f39)
      (g32 := g32) (g33 := g33) (g34 := g34) (g35 := g35) (g36 := g36)
      (bu37 := (hu (at80 j ⟨37,by omega⟩)).2.1)
      (bu38 := (hu (at80 j ⟨38,by omega⟩)).2.1)
      (bv32 := (hv (at80 j ⟨32,by omega⟩)).2.1)
      (dv32 := (hv (at80 j ⟨32,by omega⟩)).2.2.1)
      (bv33 := (hv (at80 j ⟨33,by omega⟩)).2.1)
      (bv34 := (hv (at80 j ⟨34,by omega⟩)).2.1)
      (bv35 := (hv (at80 j ⟨35,by omega⟩)).2.1)
      (bv36 := (hv (at80 j ⟨36,by omega⟩)).2.1)
  · omega

#print axioms b_one_zero_zero_eight_links_high38
end Rec0Rotation.CompactDonorLow30Zero38Obstruction
