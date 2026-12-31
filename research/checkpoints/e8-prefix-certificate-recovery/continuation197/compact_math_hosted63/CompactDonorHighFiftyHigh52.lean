import CompactDonorHighFiftyLow48
import CompactDonorLow30One38ModeTwo
import Lean.PrivateName

/-! A moving/odd full-port pair propagates through the SAME original Link
when its actual target is valid. A supplied finite Joined tail supplies
that validity at each layer. The high52 branch of the actual C1 mode-two
high50 contact forces this pair at40/41, so every such terminal cap has
the original first-profile high52 carry equal to zero. -/
namespace Rec0Rotation.CompactDonorHighFiftyHigh52
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "high52PortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "high52LinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))
macro "high52TerminalDelay" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorPersistentNinePair
    `Rec0Rotation.CompactDonorPersistentNinePair.terminal_delay_bound))

def MovingNinePair (p : Profile) (i : Time) : Prop :=
  p i=(⟨0,1,9⟩ : Port) ∧ p (tick i)=(⟨1,1,0⟩ : Port)

private theorem local_moving_pair
    (q0 q1 : Port) (x0 x1 x2 : Nat)
    (f0 : Step 0 (⟨0,1,9⟩ : Port) x0 x1 q0)
    (f1 : Step 1 (⟨1,1,0⟩ : Port) x1 x2 q1)
    (b0 : q0.hi≤1) (d0 : q0.delay≤9) (b1 : q1.hi≤1) :
    q0=(⟨0,1,9⟩ : Port) ∧ q1=(⟨1,1,0⟩ : Port) ∧
    x0=9 ∧ x1=9 ∧ x2=0 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f0 f1
  have equal0 : x0=9 := by omega
  have high0 : q0.hi=1 := by omega
  have upper1 : x1≤9 := by omega
  have equal1 : x1=9 := by omega
  exact ⟨high52PortEq q0 0 1 9 (by omega) high0 (by omega),
    high52PortEq q1 1 1 0 (by omega) (by omega) (by omega),
    equal0,equal1,by omega⟩

private theorem link_preserves_moving_pair
    (p q : Profile) (x : Column) (i : Time)
    (hphase : i.val%4=0) (hp : MovingNinePair p i)
    (h : Link p x q) (hq : ∀ k : Time, Valid k.val (q k)) :
    MovingNinePair q i ∧ x i=9 ∧ x (tick i)=9 ∧
      x (tick (tick i))=0 := by
  have hi:=i.isLt
  have htwo : i.val%2=0 := by omega
  have hnext : (tick i).val%4=1 := by
    dsimp only [tick]
    omega
  have hnexttwo : (tick i).val%2=1 := by omega
  have f0raw:=h i
  have f1raw:=h (tick i)
  rw [hp.1] at f0raw
  rw [hp.2] at f1raw
  have f0 : Step 0 (⟨0,1,9⟩ : Port)
      (x i) (x (tick i)) (q i) := by
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hphase,htwo]
      using f0raw
  have f1 : Step 1 (⟨1,1,0⟩ : Port)
      (x (tick i)) (x (tick (tick i))) (q (tick i)) := by
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hnext,hnexttwo]
      using f1raw
  obtain ⟨eq0,eq1,ex0,ex1,ex2⟩ :=
    local_moving_pair _ _ _ _ _ f0 f1
      (hq i).2.1 (hq i).2.2.1 (hq (tick i)).2.1
  exact ⟨⟨eq0,eq1⟩,ex0,ex1,ex2⟩

theorem moving_nine_pair_no_terminal_cap
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (i : Time)
    (hphase : i.val%4=0) (hp : MovingNinePair p i) :
    ¬ Joined cs p (fun t => portFamily t.val (E t)) := by
  intro h
  induction cs generalizing p with
  | nil =>
    change p=(fun t => portFamily t.val (E t)) at h
    subst p
    have hd:=congrArg Port.delay hp.1
    change (portFamily i.val (E i)).delay=9 at hd
    have hb:=high52TerminalDelay i.val (E i)
    omega
  | cons x xs ih =>
    obtain ⟨m,hx,hm⟩:=h
    have hmvalid : ∀ k : Time, Valid k.val (m k) :=
      fun k => (joined_rows_physical E xs m hm k).1
    have hpair : MovingNinePair m i :=
      (link_preserves_moving_pair p m x i hphase hp hx hmvalid).1
    exact ih m hpair hm

private theorem local_high52_exit
    (q46 r44 r45 r46 : Port) (y44 y45 y46 : Nat)
    (l46 : q46.lo=1) (d46 : q46.delay=5+q46.hi)
    (f44 : Step 0 (⟨0,0,1⟩ : Port) y44 y45 r44)
    (f45 : Step 1 (⟨0,0,0⟩ : Port) y45 y46 r45)
    (f46 : Step 2 q46 y46 12 r46)
    (b44 : r44.hi≤1) (b45 : r45.hi≤1) (b46 : r46.hi≤1) :
    r44.delay+r44.hi=2 ∨ r44.delay+r44.hi=6 := by
  have bq46:=f46.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have ey44 : y44=1 := by omega
  have ey45 : y45=1+r44.delay+r44.hi := by omega
  have ey46 : y46=2*y45+r45.hi := by omega
  have cases46 : q46.hi=0 ∨ q46.hi=1 := by omega
  rcases cases46 with h | h
  · have equal46 : y46=6 := by omega
    have equal45 : y45=3 := by omega
    exact Or.inl (by omega)
  · have equal46 : y46=15 := by omega
    have equal45 : y45=7 := by omega
    exact Or.inr (by omega)

private theorem mode_two_high52_pair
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
    (h50 : (p (at80 j 50)).hi=1)
    (h52 : (p (at80 j 52)).hi=1) :
    s (at80 j 40)=(⟨0,1,9⟩ : Port) ∧
    s (at80 j 41)=(⟨1,1,0⟩ : Port) := by
  have i40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=40
    rfl
  have i41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=41
    rfl
  have i44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=44
    rfl
  have qh44 : (q (at80 j 44)).hi=0 := by
    simpa only [i44] using
      (b_one_one38_seven_links B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38).1
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [i44] using
      ((patched_third_first_carries B p q r x y
        hfirst hsecond hthird j).2.2 hB)
  rcases b_one_third_window B p q r x y
      hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ql44,qd44,q45,ql46,qd46,_,_⟩
  have q44 : q (at80 j 44)=(⟨0,0,1⟩ : Port) :=
    high52PortEq _ 0 0 1 ql44 qh44 (by omega)
  have ey47 : y (at80 j 47)=12 := by
    have h:=(b_one_four_links_high_fifty_low48 B p q r s x y z
      hfirst hsecond hthird hfourth j hB h50).2.1
    omega
  have phase44 : (44 : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have f44 : Step 0 (⟨0,0,1⟩ : Port)
      (y (at80 j 44)) (y (at80 j 45)) (r (at80 j 44)) := by
    simpa only [phase44,q44] using
      (high52LinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have f45 : Step 1 (⟨0,0,0⟩ : Port)
      (y (at80 j 45)) (y (at80 j 46)) (r (at80 j 45)) := by
    simpa only [phase45,q45] using
      (high52LinkAt _ _ _ hthird j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f46 : Step 2 (q (at80 j 46))
      (y (at80 j 46)) 12 (r (at80 j 46)) := by
    simpa only [phase46,ey47] using
      (high52LinkAt _ _ _ hthird j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have exit44:=local_high52_exit
    (l46 := ql46) (d46 := qd46) (f44 := f44) (f45 := f45) (f46 := f46)
    (b44 := (hfourth (at80 j 44)).1.2.1)
    (b45 := (hfourth (at80 j 45)).1.2.1)
    (b46 := (hfourth (at80 j 46)).1.2.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,modes⟩ :=
    b_one_one38_mode_two_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  rcases modes with low | high
  · rcases low with ⟨_,_,er44⟩
    have hs:=congrArg (fun w : Port => w.delay+w.hi) er44
    change (r (at80 j ⟨44,by omega⟩)).delay+
      (r (at80 j ⟨44,by omega⟩)).hi=7+(s (at80 j ⟨43,by omega⟩)).hi at hs
    simp only [i44] at hs
    rcases exit44 with h | h <;> omega
  · rcases high with ⟨es40,lower | upper⟩
    · rcases lower with ⟨_,er44 | er44 | er44⟩
      · have hs:=congrArg (fun w : Port => w.delay+w.hi) er44
        change (r (at80 j ⟨44,by omega⟩)).delay+
          (r (at80 j ⟨44,by omega⟩)).hi=9 at hs
        simp only [i44] at hs
        rcases exit44 with h | h <;> omega
      · have hs:=congrArg (fun w : Port => w.delay+w.hi) er44
        change (r (at80 j ⟨44,by omega⟩)).delay+
          (r (at80 j ⟨44,by omega⟩)).hi=10 at hs
        simp only [i44] at hs
        rcases exit44 with h | h <;> omega
      · have hs:=congrArg (fun w : Port => w.delay+w.hi) er44
        change (r (at80 j ⟨44,by omega⟩)).delay+
          (r (at80 j ⟨44,by omega⟩)).hi=1 at hs
        simp only [i44] at hs
        rcases exit44 with h | h <;> omega
    · exact ⟨by simpa only [i40] using es40,
        by simpa only [i41] using upper.1⟩

theorem b_one_mode_two_high50_terminal_low52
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
    (h50 : (p (at80 j 50)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (p (at80 j 52)).hi=0 := by
  by_cases hz : (p (at80 j 52)).hi=0
  · exact hz
  · have hb:=(hsecond (at80 j 52)).1.2.1
    have ho : (p (at80 j 52)).hi=1 := by omega
    obtain ⟨es40,es41⟩:=mode_two_high52_pair B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode h50 ho
    have htail : Joined (a::b::c::cs) s (fun i => portFamily i.val (E i)) :=
      ⟨t,hfifth,⟨u,hsixth,⟨v,hseventh,hcap⟩⟩⟩
    have hj:=j.isLt
    have phase40 : (at80 j (40 : Fin 80)).val%4=0 := by
      dsimp only [at80]
      change (80*j.val+40)%4=0
      omega
    have next40 : tick (at80 j (40 : Fin 80))=at80 j (41 : Fin 80) := by
      apply Fin.ext
      dsimp only [tick,at80]
      change (80*j.val+40+1)%240=80*j.val+41
      omega
    have hp : MovingNinePair s (at80 j 40) :=
      ⟨es40,by simpa only [next40] using es41⟩
    exact False.elim
      ((moving_nine_pair_no_terminal_cap E (a::b::c::cs) s
        (at80 j 40) phase40 hp) htail)

#print axioms moving_nine_pair_no_terminal_cap
#print axioms b_one_mode_two_high50_terminal_low52
end Rec0Rotation.CompactDonorHighFiftyHigh52
