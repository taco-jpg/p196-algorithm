import CompactDonorLow30One38OtherModes
import CompactFiniteColumnCycle

/-! A full-port pair preserved by every original Link.
The resulting finite-cap obstruction retains the SAME Joined chain
and all Time240 terminal-family bits. -/
namespace Rec0Rotation.CompactDonorPersistentNinePair
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def NinePair (p : Profile) (i : Time) : Prop :=
  p i=(⟨1,0,9⟩ : Port) ∧ p (tick i)=(⟨0,0,0⟩ : Port)

private theorem local_pair
    (q2 q3 : Port) (x2 x3 x4 : Nat)
    (f2 : Step 2 (⟨1,0,9⟩ : Port) x2 x3 q2)
    (f3 : Step 3 (⟨0,0,0⟩ : Port) x3 x4 q3) :
    q2=(⟨1,0,9⟩ : Port) ∧ q3=(⟨0,0,0⟩ : Port) ∧
    x2=9 ∧ x3=9 ∧ x4=18 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f2 f3
  have upper2 : x2≤9 := by omega
  have upper3 : x3≤9 := by omega
  have lower3 : 9≤x3 := by omega
  have equal3 : x3=9 := by omega
  have equal2 : x2=9 := by omega
  exact ⟨lowThirtyPortEq q2 1 0 9 (by omega) (by omega) (by omega),
    lowThirtyPortEq q3 0 0 0 (by omega) (by omega) (by omega),
    equal2,equal3,by omega⟩

private theorem terminal_delay_bound (n : Nat) (e : Fin 2) :
    (portFamily n e).delay≤8 := by
  have he:=e.isLt
  have hn : n%12<12 := Nat.mod_lt _ (by omega)
  have casesN : n%12=0 ∨ n%12=1 ∨ n%12=2 ∨ n%12=3 ∨
      n%12=4 ∨ n%12=5 ∨ n%12=6 ∨ n%12=7 ∨
      n%12=8 ∨ n%12=9 ∨ n%12=10 ∨ n%12=11 := by omega
  rcases casesN with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [portFamily,h] <;> omega

theorem link_preserves_nine_pair
    (p q : Profile) (x : Column) (i : Time)
    (hphase : i.val%4=2) (hp : NinePair p i) (h : Link p x q) :
    NinePair q i ∧ x i=9 ∧ x (tick i)=9 ∧ x (tick (tick i))=18 := by
  have hi:=i.isLt
  have htwo : i.val%2=0 := by omega
  have hnext : (tick i).val%4=3 := by
    dsimp only [tick]
    omega
  have hnexttwo : (tick i).val%2=1 := by omega
  have f2raw:=h i
  have f3raw:=h (tick i)
  rw [hp.1] at f2raw
  rw [hp.2] at f3raw
  have f2 : Step 2 (⟨1,0,9⟩ : Port)
      (x i) (x (tick i)) (q i) := by
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hphase,htwo]
      using f2raw
  have f3 : Step 3 (⟨0,0,0⟩ : Port)
      (x (tick i)) (x (tick (tick i))) (q (tick i)) := by
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hnext,hnexttwo]
      using f3raw
  obtain ⟨eq2,eq3,ex2,ex3,ex4⟩ := local_pair _ _ _ _ _ f2 f3
  exact ⟨⟨eq2,eq3⟩,ex2,ex3,ex4⟩

theorem joined_preserves_nine_pair
    (cs : List Column) (p q : Profile) (i : Time)
    (hphase : i.val%4=2) (hp : NinePair p i) (h : Joined cs p q) :
    NinePair q i := by
  induction cs generalizing p with
  | nil =>
    change p=q at h
    subst p
    exact hp
  | cons x xs ih =>
    obtain ⟨m,hx,hm⟩ := h
    have hpair : NinePair m i := (link_preserves_nine_pair p m x i hphase hp hx).1
    exact ih m hpair hm

theorem nine_pair_no_terminal_cap
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (i : Time)
    (hphase : i.val%4=2) (hp : NinePair p i) :
    ¬ Joined cs p (fun t => portFamily t.val (E t)) := by
  intro h
  have hpair := joined_preserves_nine_pair cs p
    (fun t => portFamily t.val (E t)) i hphase hp h
  have hd := congrArg Port.delay hpair.1
  change (portFamily i.val (E i)).delay=9 at hd
  have hb:=terminal_delay_bound i.val (E i)
  omega

theorem c1_nine_zero_bits_no_terminal_cap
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=9)
    (hs42 : (s (at80 j ⟨42,by omega⟩)).hi=0)
    (hs43 : (s (at80 j ⟨43,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs s (fun i => portFamily i.val (E i)) := by
  obtain ⟨_,_,modes⟩ :=
    b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  rcases modes with nine | ten
  · rcases nine with ⟨_,_,_,ls42,ds42,ls43,ds43,_,_,_,_,_⟩
    have es42 : s (at80 j ⟨42,by omega⟩)=(⟨1,0,9⟩ : Port) :=
      lowThirtyPortEq _ 1 0 9 ls42 hs42 (by omega)
    have es43 : s (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq _ 0 0 0 ls43 hs43 ds43
    have hj:=j.isLt
    have hphase : (at80 j ⟨42,by omega⟩).val%4=2 := by
      dsimp only [at80]
      omega
    have hnext : tick (at80 j ⟨42,by omega⟩)=at80 j ⟨43,by omega⟩ := by
      apply Fin.ext
      dsimp only [tick,at80]
      omega
    have hp : NinePair s (at80 j ⟨42,by omega⟩) := by
      exact ⟨es42,by simpa only [hnext] using es43⟩
    exact nine_pair_no_terminal_cap E cs s _ hphase hp
  · rcases ten with ⟨_,_,hz10,_,_,_,_,_,_,_,_,_,_,_⟩
    exfalso
    omega

#print axioms link_preserves_nine_pair
#print axioms joined_preserves_nine_pair
#print axioms nine_pair_no_terminal_cap
#print axioms c1_nine_zero_bits_no_terminal_cap
end Rec0Rotation.CompactDonorPersistentNinePair
