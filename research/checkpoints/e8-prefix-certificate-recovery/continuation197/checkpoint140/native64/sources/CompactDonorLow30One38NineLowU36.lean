import CompactDonorLow30One38NineSixthMiddle
import CompactDonorLow30One38TenLow36
import Lean.PrivateName

/-! The next actual source-high restriction in the nine finite-cap branch.
The common left-prefix proofs are reused literally from TenLow36. -/
namespace Rec0Rotation.CompactDonorLow30One38NineLowU36
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "nineLow36Left" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorLow30One38TenLow36
    `Rec0Rotation.CompactDonorLow30One38TenLow36.local_low36_left))
macro "nineSeventhHigh34" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorLow30One38TenLow36
    `Rec0Rotation.CompactDonorLow30One38TenLow36.local_seventh_high34))

private theorem local_sixth37_choices
    (t38 u37 u38 : Port) (b37 b38 b39 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (h39 : b39=8 ∨ b39=9)
    (f37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (f38 : Step 2 t38 b38 b39 u38)
    (bu37 : u37.hi≤1) (bu38 : u38.hi≤1) :
    b37=10 ∨ b37=11 ∨ b37=15 := by
  have bt38:=f38.1.2.1
  have high37:=f37.2.2.2.2.1
  have high38:=f38.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f37 f38
  have coefficients38 : b38=2 ∨ b38=3 ∨ b38=11 ∨ b38=12 := by
    by_cases hz : t38.hi=0
    · have upper38 : b38≤9 := by omega
      rcases h39 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · have ho : t38.hi=1 := by omega
      have lower38 : 10≤b38 := by
        have bound : 9≤b38 := by omega
        by_cases hn : b38=9
        · omega
        · omega
      rcases h39 with h | h
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  have lower37 : 10≤b37 := by
    have bound : 9≤b37 := by omega
    by_cases hn : b37=9
    · rcases coefficients38 with h | h | h | h <;> omega
    · omega
  rcases coefficients38 with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inr (by omega))

private theorem local_seventh_zero36
    (u36 v34 v35 v36 : Port) (c34 c35 c36 c37 : Nat)
    (lu36 : u36.lo=0)
    (lower36 : 2≤u36.delay+u36.hi)
    (upper36 : u36.delay+u36.hi≤7)
    (g34 : Step 2 (⟨1,1,4⟩ : Port) c34 c35 v34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) c35 c36 v35)
    (g36 : Step 0 u36 c36 c37 v36)
    (bv35 : v35.hi≤1) (bv36 : v36.hi≤1) :
    u36.hi=0 ∧ c36=u36.delay := by
  have bu36:=g36.1.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have residue34 : (c34+1)%10≤9 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g34 g35 g36
  have upper35 : c35≤13 := by omega
  have lower35 : 9≤c35 := by omega
  have bound36 : c36≤9 := by
    by_cases hn : c35=9
    · omega
    · have ten : 10≤c35 := by omega
      omega
  have zero36 : u36.hi=0 := by
    by_cases hz : u36.hi=0
    · exact hz
    · have ho : u36.hi=1 := by omega
      have lower : 9≤c36 := by omega
      have smallDelay : u36.delay≤6 := by omega
      omega
  exact ⟨zero36,by omega⟩

theorem b_one_one38_nine_terminal_low_u36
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

    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    u (at80 j ⟨34,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
    u (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j ⟨36,by omega⟩)).hi=0 ∧
    (u (at80 j ⟨36,by omega⟩)=(⟨0,0,2⟩ : Port) ∨
      u (at80 j ⟨36,by omega⟩)=(⟨0,0,3⟩ : Port) ∨
      u (at80 j ⟨36,by omega⟩)=(⟨0,0,7⟩ : Port)) ∧
    c (at80 j ⟨36,by omega⟩)=(u (at80 j ⟨36,by omega⟩)).delay ∧
    b (at80 j ⟨37,by omega⟩)=8+(u (at80 j ⟨36,by omega⟩)).delay := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,et36,et37,lt38,dt38,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have modes:=(b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail).2.2.2
  have choice39 : b (at80 j ⟨39,by omega⟩)=8 ∨ b (at80 j ⟨39,by omega⟩)=9 := by
    rcases modes with eight | nine
    · exact Or.inl eight.1
    · exact Or.inr nine.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt32,dt32,et33,et34,et35,_,_⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have phase32 : (⟨32,by omega⟩ : Fin 80).val%4=0 := by
    change (32 : Nat)%4=0
    decide +kernel
  have phase33 : (⟨33,by omega⟩ : Fin 80).val%4=1 := by
    change (33 : Nat)%4=1
    decide +kernel
  have phase34 : (⟨34,by omega⟩ : Fin 80).val%4=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : (⟨35,by omega⟩ : Fin 80).val%4=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : (⟨36,by omega⟩ : Fin 80).val%4=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : (⟨37,by omega⟩ : Fin 80).val%4=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : (⟨38,by omega⟩ : Fin 80).val%4=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have f32:=lowThirtyLinkAt _ _ _ hsixth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at f32
  have f33:=lowThirtyLinkAt _ _ _ hsixth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at f33
  have f34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at f34
  have f35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at f35
  have f36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at f36
  have f37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at f37
  have f38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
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
  rw [et33] at f33
  rw [et34] at f34
  rw [et35] at f35
  rw [et36] at f36
  rw [et37] at f37
  obtain ⟨_,_,_,_,_,lu32,du32,eu33,lu34,du34,eu35,lu36,du36⟩ :=
    nineLow36Left (lt32 := lt32) (dt32 := dt32)
      (f32 := f32) (f33 := f33) (f34 := f34) (f35 := f35) (f36 := f36)
      (h32 := (hseventh (at80 j ⟨32,by omega⟩)).1.2.1)
      (h33 := (hseventh (at80 j ⟨33,by omega⟩)).1.2.1)
      (h34 := (hseventh (at80 j ⟨34,by omega⟩)).1.2.1)
      (h35 := (hseventh (at80 j ⟨35,by omega⟩)).1.2.1)
      (h36 := (hseventh (at80 j ⟨36,by omega⟩)).1.2.1)
  have choice37:=local_sixth37_choices
    (lt38 := lt38) (dt38 := dt38) (h39 := choice39)
    (f37 := f37) (f38 := f38)
    (bu37 := (hseventh (at80 j ⟨37,by omega⟩)).1.2.1)
    (bu38 := (hseventh (at80 j ⟨38,by omega⟩)).1.2.1)
  rw [eu33] at g33
  have bv32:=
    (joined_rows_physical E cs v htail (at80 j ⟨32,by omega⟩)).1.2.1
  obtain ⟨eu34,_,_⟩:=nineSeventhHigh34
    (A := (t (at80 j ⟨32,by omega⟩)).hi)
    (hA := (hsixth (at80 j ⟨32,by omega⟩)).1.2.1)
    (lu32 := lu32) (du32 := du32) (lu34 := lu34) (du34 := du34)
    (g32 := g32) (g33 := g33) (g34 := g34) (bv32 := bv32)
  have lower36 : 2≤(u (at80 j ⟨36,by omega⟩)).delay+(u (at80 j ⟨36,by omega⟩)).hi := by
    rcases choice37 with h | h | h <;> omega
  have upper36 : (u (at80 j ⟨36,by omega⟩)).delay+(u (at80 j ⟨36,by omega⟩)).hi≤7 := by
    rcases choice37 with h | h | h <;> omega
  rw [eu34] at g34
  rw [eu35] at g35
  obtain ⟨hu36,ec36⟩:=local_seventh_zero36
    (lu36 := lu36) (lower36 := lower36) (upper36 := upper36)
    (g34 := g34) (g35 := g35) (g36 := g36)
    (bv35 := (joined_rows_physical E cs v htail (at80 j ⟨35,by omega⟩)).1.2.1)
    (bv36 := (joined_rows_physical E cs v htail (at80 j ⟨36,by omega⟩)).1.2.1)
  have ports36 :
      u (at80 j ⟨36,by omega⟩)=(⟨0,0,2⟩ : Port) ∨
      u (at80 j ⟨36,by omega⟩)=(⟨0,0,3⟩ : Port) ∨
      u (at80 j ⟨36,by omega⟩)=(⟨0,0,7⟩ : Port) := by
    rcases choice37 with h | h | h
    · exact Or.inl (lowThirtyPortEq _ 0 0 2 lu36 hu36 (by omega))
    · exact Or.inr (Or.inl (lowThirtyPortEq _ 0 0 3 lu36 hu36 (by omega)))
    · exact Or.inr (Or.inr (lowThirtyPortEq _ 0 0 7 lu36 hu36 (by omega)))
  exact ⟨eu34,eu35,hu36,ports36,ec36,by omega⟩

#check @b_one_one38_nine_terminal_low_u36
#print axioms b_one_one38_nine_terminal_low_u36
end Rec0Rotation.CompactDonorLow30One38NineLowU36
