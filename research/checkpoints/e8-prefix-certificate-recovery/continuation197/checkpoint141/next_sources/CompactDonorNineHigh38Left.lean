import CompactDonorNineLow39Left
import CompactDonorPersistentNinePair

/-! The actual high-T38 arm of the b39=8 nine contact.
The coefficient9 case keeps every live full-port contact. -/
namespace Rec0Rotation.CompactDonorNineHigh38Left
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_high38_prefix
    (v36 v37 : Port) (c37 c38 : Nat)
    (g36 : Step 0 (⟨0,0,7⟩ : Port) 7 c37 v36)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) c37 c38 v37) :
    7≤c37 ∧ c37≤9 ∧ v36.lo=0 ∧
    v36.delay+v36.hi+7=c37 ∧ v37.delay=0 := by
  have high36:=g36.2.2.2.2.1
  have high37:=g37.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g36 g37
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem local_high38_below_nine
    (u38 v37 v38 : Port) (c37 c38 c39 : Nat)
    (lower : 7≤c37) (upper : c37≤8)
    (lu38 : u38.lo=1) (du38 : u38.delay=1+u38.hi)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) c37 c38 v37)
    (g38 : Step 2 u38 c38 c39 v38)
    (bv37 : v37.hi≤1) (bv38 : v38.hi≤1) :
    v37.lo=0 ∧ c38=2*c37+1+v37.hi ∧
    u38=(⟨1,1,2⟩ : Port) ∧ v38.lo=1 ∧
    v38.delay+9=2*c37+v37.hi+v38.hi ∧
    c39+6=2*c37+v37.hi := by
  have high37:=g37.2.2.2.2.1
  have high38:=g38.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g37 g38
  have ec38 : c38=2*c37+1+v37.hi := by omega
  have lower38 : 15≤c38 := by omega
  have hu38 : u38.hi=1 := by omega
  exact ⟨by omega,ec38,
    lowThirtyPortEq _ 1 1 2 lu38 hu38 (by omega),
    by omega,by omega,by omega⟩

private theorem local_high38_nine
    (u38 u39 v37 v38 v39 : Port) (c38 c39 c40 : Nat)
    (lu38 : u38.lo=1) (du38 : u38.delay=1+u38.hi)
    (lu39 : u39.lo=0)
    (g37 : Step 1 (⟨1,0,0⟩ : Port) 9 c38 v37)
    (g38 : Step 2 u38 c38 c39 v38)
    (g39 : Step 3 u39 c39 c40 v39)
    (bv38 : v38.hi≤1) (bv39 : v39.hi≤1) :
    v37=(⟨1,0,0⟩ : Port) ∧ c38=9 ∧ u39.hi=0 ∧
    v38.lo=1 ∧ u38.hi=v38.hi ∧ v38.delay+9*v38.hi=9 ∧
    v39.lo=0 ∧ v39.delay=0 ∧
    c39=1+v38.hi ∧ c40=2+2*v38.hi+v39.hi := by
  have high37:=g37.2.2.2.2.1
  have high38:=g38.2.2.2.2.1
  have high39:=g39.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g37 g38 g39
  have hv37 : v37.hi=0 := by omega
  have ec38 : c38=9 := by omega
  have bits38 : v38.hi=0 ∨ v38.hi=1 := by omega
  have equal38 : u38.hi=v38.hi := by
    rcases bits38 with hz | ho <;> omega
  have ec39 : c39=1+v38.hi := by omega
  have hu39 : u39.hi=0 := by omega
  have dv38 : v38.delay+9*v38.hi=9 := by
    rcases bits38 with hz | ho <;> omega
  exact ⟨lowThirtyPortEq _ 1 0 0 (by omega) hv37 (by omega),
    ec38,hu39,by omega,equal38,dv38,by omega,by omega,ec39,by omega⟩

theorem b_one_one38_nine_low39_high38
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
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (hK1 : (t (at80 j ⟨38,by omega⟩)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (c (at80 j ⟨37,by omega⟩)=7 ∨
      c (at80 j ⟨37,by omega⟩)=8 ∨ c (at80 j ⟨37,by omega⟩)=9) ∧
    v (at80 j ⟨34,by omega⟩)=
      (⟨1,(v (at80 j ⟨34,by omega⟩)).hi,8+(v (at80 j ⟨34,by omega⟩)).hi⟩ : Port) ∧
    v (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    c (at80 j ⟨36,by omega⟩)=7 ∧
    (v (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (v (at80 j ⟨36,by omega⟩)).delay+(v (at80 j ⟨36,by omega⟩)).hi+7=
      c (at80 j ⟨37,by omega⟩) ∧
    (v (at80 j ⟨37,by omega⟩)).delay=0 ∧
    (c (at80 j ⟨37,by omega⟩)≤8 →
      (v (at80 j ⟨37,by omega⟩)).lo=0 ∧
      c (at80 j ⟨38,by omega⟩)=2*c (at80 j ⟨37,by omega⟩)+1+
        (v (at80 j ⟨37,by omega⟩)).hi ∧
      u (at80 j ⟨38,by omega⟩)=(⟨1,1,2⟩ : Port) ∧
      (v (at80 j ⟨38,by omega⟩)).lo=1 ∧
      (v (at80 j ⟨38,by omega⟩)).delay+9=
        2*c (at80 j ⟨37,by omega⟩)+(v (at80 j ⟨37,by omega⟩)).hi+
          (v (at80 j ⟨38,by omega⟩)).hi ∧
      c (at80 j ⟨39,by omega⟩)+6=
        2*c (at80 j ⟨37,by omega⟩)+(v (at80 j ⟨37,by omega⟩)).hi) ∧
    (c (at80 j ⟨37,by omega⟩)=9 →
      v (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      c (at80 j ⟨38,by omega⟩)=9 ∧
      u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
      (u (at80 j ⟨38,by omega⟩)).hi=(v (at80 j ⟨38,by omega⟩)).hi ∧
      c (at80 j ⟨39,by omega⟩)=1+(v (at80 j ⟨38,by omega⟩)).hi ∧
      c (at80 j ⟨40,by omega⟩)=2+2*(v (at80 j ⟨38,by omega⟩)).hi+
        (v (at80 j ⟨39,by omega⟩)).hi ∧
      ((v (at80 j ⟨38,by omega⟩)=(⟨1,0,9⟩ : Port) ∧
          v (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port)) ∨
       (v (at80 j ⟨38,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
          v (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port)) ∨
       (v (at80 j ⟨38,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
          v (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port)))) := by
  obtain ⟨_,_,pu36,pu37,pu38,_,_,pc36,pv34,pv35⟩ :=
    b_one_one38_nine_low39_left B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 E cs htail
  have eu36 : u (at80 j ⟨36,by omega⟩)=(⟨0,0,7⟩ : Port) := by
    simpa only [hK1,Nat.mul_one,(show (2 : Nat)+5=7 from rfl)] using pu36
  have eu37 : u (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa only [hK1,Nat.sub_self] using pu37
  have eu38 : u (at80 j ⟨38,by omega⟩)=
      (⟨1,(u (at80 j ⟨38,by omega⟩)).hi,1+(u (at80 j ⟨38,by omega⟩)).hi⟩ : Port) := by
    simpa only [hK1,(show (2 : Nat)-1=1 from rfl)] using pu38
  have ec36 : c (at80 j ⟨36,by omega⟩)=7 := by
    simpa only [hK1,Nat.mul_one,(show (2 : Nat)+5=7 from rfl)] using pc36
  have ev34 : v (at80 j ⟨34,by omega⟩)=
      (⟨1,(v (at80 j ⟨34,by omega⟩)).hi,8+(v (at80 j ⟨34,by omega⟩)).hi⟩ : Port) := by
    simpa only [hK1,Nat.mul_one,(show (6 : Nat)+2=8 from rfl)] using pv34
  have ev35 : v (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [hK1] using pv35
  have phase36 : (⟨36,by omega⟩ : Fin 80).val%4=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : (⟨37,by omega⟩ : Fin 80).val%4=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : (⟨38,by omega⟩ : Fin 80).val%4=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : (⟨39,by omega⟩ : Fin 80).val%4=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have g36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  rw [eu36,ec36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hseventh j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at g37
  rw [eu37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hseventh j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  have hv (i : Time) : Valid i.val (v i) :=
    (joined_rows_physical E cs v htail i).1
  obtain ⟨lower37,upper37,lv36,dv36,dv37⟩ :=
    local_high38_prefix (g36 := g36) (g37 := g37)
  refine ⟨by omega,ev34,ev35,ec36,lv36,dv36,dv37,?_,?_⟩
  · intro hc37
    exact local_high38_below_nine
      (lower := lower37) (upper := hc37)
      (lu38 := congrArg Port.lo eu38) (du38 := congrArg Port.delay eu38)
      (g37 := g37) (g38 := g38)
      (bv37 := (hv (at80 j ⟨37,by omega⟩)).2.1)
      (bv38 := (hv (at80 j ⟨38,by omega⟩)).2.1)
  · intro h9
    obtain ⟨_,_,eu39,_⟩ :=
      Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    have g37':=g37
    rw [h9] at g37'
    have bh38:=(hv (at80 j ⟨38,by omega⟩)).2.1
    have bh39:=(hv (at80 j ⟨39,by omega⟩)).2.1
    obtain ⟨ev37,ec38,hu39,lv38,equal38,dv38,lv39,dv39,ec39,ec40⟩ :=
      local_high38_nine
        (lu38 := congrArg Port.lo eu38) (du38 := congrArg Port.delay eu38)
        (lu39 := congrArg Port.lo eu39)
        (g37 := g37') (g38 := g38) (g39 := g39)
        (bv38 := bh38) (bv39 := bh39)
    have eu39' : u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) := by
      simpa only [hu39] using eu39
    refine ⟨ev37,ec38,eu39',equal38,ec39,ec40,?_⟩
    have bits38 : (v (at80 j ⟨38,by omega⟩)).hi=0 ∨
        (v (at80 j ⟨38,by omega⟩)).hi=1 := by omega
    have bits39 : (v (at80 j ⟨39,by omega⟩)).hi=0 ∨
        (v (at80 j ⟨39,by omega⟩)).hi=1 := by omega
    rcases bits38 with h38zero | h38one
    · have ev38 : v (at80 j ⟨38,by omega⟩)=(⟨1,0,9⟩ : Port) :=
        lowThirtyPortEq _ 1 0 9 lv38 h38zero (by omega)
      have h39one : (v (at80 j ⟨39,by omega⟩)).hi=1 := by
        rcases bits39 with h39zero | h39one
        · have ev39 : v (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) :=
            lowThirtyPortEq _ 0 0 0 lv39 h39zero dv39
          have hj:=j.isLt
          have clock38 : (at80 j ⟨38,by omega⟩).val%4=2 := by
            dsimp only [at80]
            omega
          have next38 : tick (at80 j ⟨38,by omega⟩)=at80 j ⟨39,by omega⟩ := by
            apply Fin.ext
            dsimp only [tick,at80]
            omega
          have hp : NinePair v (at80 j ⟨38,by omega⟩) :=
            ⟨ev38,by simpa only [next38] using ev39⟩
          exact False.elim
            ((nine_pair_no_terminal_cap E cs v (at80 j ⟨38,by omega⟩) clock38 hp) htail)
        · exact h39one
      exact Or.inl ⟨ev38,lowThirtyPortEq _ 0 1 0 lv39 h39one dv39⟩
    · have ev38 : v (at80 j ⟨38,by omega⟩)=(⟨1,1,0⟩ : Port) :=
        lowThirtyPortEq _ 1 1 0 lv38 h38one (by omega)
      rcases bits39 with h39zero | h39one
      · exact Or.inr (Or.inl ⟨ev38,lowThirtyPortEq _ 0 0 0 lv39 h39zero dv39⟩)
      · exact Or.inr (Or.inr ⟨ev38,lowThirtyPortEq _ 0 1 0 lv39 h39one dv39⟩)

#check @b_one_one38_nine_low39_high38
#print axioms b_one_one38_nine_low39_high38
end Rec0Rotation.CompactDonorNineHigh38Left
