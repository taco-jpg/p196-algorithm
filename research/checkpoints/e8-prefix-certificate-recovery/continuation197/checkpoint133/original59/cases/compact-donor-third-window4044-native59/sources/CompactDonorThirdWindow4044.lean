import CompactDonorBOneActualWindow
import CompactDonorSecondWindow32
import CompactDonorBranchTwoLinkObstruction
import Lean.PrivateName

/-! Necessary third-Link carry data for the actual B=1 branch.
The actual32 source window and the phase44 first-target port remain explicit.
No canonical profile or high-carry choice is substituted. -/
namespace Rec0Rotation.CompactDonorThirdWindow4044
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorSecondWindow32
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "third4044PortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "third4044LinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem local_zero40
    (H : Nat) (hH : H≤1)
    (q38 q40 r38 r39 r40 : Port)
    (z38 z39 z40 z41 : Nat)
    (d38 : q38.delay+q38.lo=3+q38.hi)
    (l40 : q40.lo=0) (d40 : q40.delay+q40.hi=4+4*H)
    (g38 : Step 2 q38 z38 z39 r38)
    (g39 : Step 3 (⟨1,1,0⟩ : Port) z39 z40 r39)
    (g40 : Step 0 q40 z40 z41 r40)
    (v39 : r39.hi≤1) (v40 : r40.hi≤1) :
    q40=(⟨0,0,4+4*H⟩ : Port) ∧ z40=4+4*H := by
  have b38:=g38.1.2.1
  have b40:=g40.1.2.1
  have lower40 : q40.hi=1 → 9≤z40 := by
    intro high40
    have carry40:=g40.2.2.2.2.1
    rw [high40] at carry40
    omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g38 g39 g40
  have bd38 : q38.delay≤4 := by omega
  have bz39 : z39≤13 := by omega
  have h40 : q40.hi=0 := by
    by_cases h : q40.hi=0
    · exact h
    have hh : q40.hi=1 := by omega
    have bz40 : 13≤z40 := by
      have hz9:=lower40 hh
      by_cases hH0 : H=0
      · omega
      · have hH1 : H=1 := by omega
        omega
    omega
  have hz40 : z40=4+4*H := by omega
  exact ⟨third4044PortEq q40 0 0 (4+4*H) l40 h40 (by omega),hz40⟩

private theorem local_low42
    (q42 q44 r40 r41 r42 r43 r44 : Port)
    (z40 z41 z42 z43 z44 z45 : Nat)
    (l42 : q42.lo=0) (d42 : q42.delay=8+q42.hi)
    (l44 : q44.lo=0) (d44 : q44.delay+q44.hi=1)
    (g40 : Step 0 (⟨0,0,4⟩ : Port) z40 z41 r40)
    (g41 : Step 1 (⟨0,0,0⟩ : Port) z41 z42 r41)
    (g42 : Step 2 q42 z42 z43 r42)
    (g43 : Step 3 (⟨1,1,0⟩ : Port) z43 z44 r43)
    (g44 : Step 0 q44 z44 z45 r44) :
    q42=(⟨0,1,9⟩ : Port) := by
  have b42:=g42.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g40 g41 g42 g43 g44
  have bz44 : z44≤10 := by omega
  have bz43 : z43≤14 := by omega
  have h42 : q42.hi=1 := by
    by_cases h : q42.hi=1
    · exact h
    have hh : q42.hi=0 := by omega
    have bz42 : z42≤6 := by omega
    have bz41 : z41≤3 := by omega
    omega
  exact third4044PortEq q42 0 1 9 l42 h42 (by omega)

/-- The supplied three actual Links force the second-target phase40 low
carry and its third coefficient. The H42=0 branch forces Q42=019. -/
theorem b_one_third_carry_window
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    q (at80 j 40)=(⟨0,0,4+4*(p (at80 j 42)).hi⟩ : Port) ∧
    z (at80 j 40)=4+4*(p (at80 j 42)).hi ∧
    ((p (at80 j 42)).hi=0 → q (at80 j 42)=(⟨0,1,9⟩ : Port)) := by
  have w:=next_link_window p q r y z hsecond hthird j a b c hp
  rcases b_one_third_window B p q r y z hfirst hsecond hthird j hB hp44 with
    ⟨p48,y40,y41,y42,y43,y44,y45,y46,y47,y48,
      q40l,q40d,q41,q42l,q42d,q43,q44l,q44d,q45,q46l,q46d,q47,q48l⟩
  have d38 : (q (at80 j 38)).delay+(q (at80 j 38)).lo=
      3+(q (at80 j 38)).hi := w.delay38
  have q39 : q (at80 j 39)=(⟨1,1,0⟩ : Port) := w.odd39
  have hphase38 : ((38 : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have hphase39 : ((39 : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have hphase40 : ((40 : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have hphase41 : ((41 : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have hphase42 : ((42 : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have hphase43 : ((43 : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have hphase44 : ((44 : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have g38 : Step 2 (q (at80 j 38)) (z (at80 j 38))
      (z (at80 j 39)) (r (at80 j 38)) := by
    simpa only [hphase38] using
      (third4044LinkAt q r z hthird j (38 : Fin 80) (39 : Fin 80) (by rfl))
  have g39 : Step 3 (q (at80 j 39)) (z (at80 j 39))
      (z (at80 j 40)) (r (at80 j 39)) := by
    simpa only [hphase39] using
      (third4044LinkAt q r z hthird j (39 : Fin 80) (40 : Fin 80) (by rfl))
  have g40 : Step 0 (q (at80 j 40)) (z (at80 j 40))
      (z (at80 j 41)) (r (at80 j 40)) := by
    simpa only [hphase40] using
      (third4044LinkAt q r z hthird j (40 : Fin 80) (41 : Fin 80) (by rfl))
  have g41 : Step 1 (q (at80 j 41)) (z (at80 j 41))
      (z (at80 j 42)) (r (at80 j 41)) := by
    simpa only [hphase41] using
      (third4044LinkAt q r z hthird j (41 : Fin 80) (42 : Fin 80) (by rfl))
  have g42 : Step 2 (q (at80 j 42)) (z (at80 j 42))
      (z (at80 j 43)) (r (at80 j 42)) := by
    simpa only [hphase42] using
      (third4044LinkAt q r z hthird j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have g43 : Step 3 (q (at80 j 43)) (z (at80 j 43))
      (z (at80 j 44)) (r (at80 j 43)) := by
    simpa only [hphase43] using
      (third4044LinkAt q r z hthird j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have g44 : Step 0 (q (at80 j 44)) (z (at80 j 44))
      (z (at80 j 45)) (r (at80 j 44)) := by
    simpa only [hphase44] using
      (third4044LinkAt q r z hthird j (44 : Fin 80) (45 : Fin 80) (by rfl))
  rw [q39] at g39
  rw [q43] at g43
  obtain ⟨eq40,z40⟩:=local_zero40
    (hH := (hsecond (at80 j 42)).1.2.1)
    (d38 := d38) (l40 := q40l) (d40 := q40d)
    (g38 := g38) (g39 := g39) (g40 := g40)
    (v39 := (hr (at80 j 39)).2.1) (v40 := (hr (at80 j 40)).2.1)
  refine ⟨eq40,z40,?_⟩
  intro hH
  have eq40zero : q (at80 j 40)=(⟨0,0,4⟩ : Port) := by
    simpa only [hH,Nat.mul_zero,Nat.add_zero] using eq40
  have eq41zero : q (at80 j 41)=(⟨0,0,0⟩ : Port) := by
    simpa only [hH] using q41
  have l42 : (q (at80 j 42)).lo=0 := by simpa only [hH] using q42l
  have d42 : (q (at80 j 42)).delay=8+(q (at80 j 42)).hi := by
    simpa only [hH,Nat.add_zero] using q42d
  rw [eq40zero] at g40
  rw [eq41zero] at g41
  exact local_low42 (l42 := l42) (d42 := d42) (l44 := q44l) (d44 := q44d)
    (g40 := g40) (g41 := g41) (g42 := g42) (g43 := g43) (g44 := g44)

/-- A fourth actual Link supplies all final-target bounds used above. -/
theorem b_one_four_links_carry_window
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    q (at80 j 40)=(⟨0,0,4+4*(p (at80 j 42)).hi⟩ : Port) ∧
    z (at80 j 40)=4+4*(p (at80 j 42)).hi ∧
    ((p (at80 j 42)).hi=0 → q (at80 j 42)=(⟨0,1,9⟩ : Port)) := by
  exact b_one_third_carry_window B p q r y z hfirst hsecond hthird
    (fun i => (hfourth i).1) j hB hp44 a b c hp


private theorem local_high38
    (q38 r38 r39 : Port) (z38 z39 : Nat)
    (d38 : q38.delay+q38.lo=3+q38.hi)
    (g38 : Step 2 q38 z38 z39 r38)
    (g39 : Step 3 (⟨1,1,0⟩ : Port) z39 8 r39)
    (v38 : r38.hi≤1) (v39 : r39.hi≤1) :
    q38=(⟨0,1,4⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g38 g39
  have hz39 : z39=13 := by omega
  have hh38 : q38.hi=1 := by omega
  have hl38 : q38.lo=0 := by omega
  exact third4044PortEq q38 0 1 4 hl38 hh38 (by omega)

/-- Reuse of the accepted four-port obstruction forces the low branch. -/
theorem b_one_four_links_valid_low42
    (B : Branches) (p q r s : Profile) (y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r) (hfourth : Link r w s)
    (hs : ∀ i : Time, Valid i.val (s i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    (p (at80 j 42)).hi=0 ∧
    q (at80 j 40)=(⟨0,0,4⟩ : Port) ∧
    z (at80 j 40)=4 ∧ q (at80 j 42)=(⟨0,1,9⟩ : Port) := by
  obtain ⟨q40,z40,low42⟩:=b_one_four_links_carry_window
    B p q r s y z w hfirst hsecond hthird hfourth j hB hp44 a b c hp
  have win:=next_link_window p q r y z hsecond hthird j a b c hp
  have q39 : q (at80 j 39)=(⟨1,1,0⟩ : Port) := win.odd39
  have d38 : (q (at80 j 38)).delay+(q (at80 j 38)).lo=
      3+(q (at80 j 38)).hi := win.delay38
  rcases b_one_third_window B p q r y z hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,q41,_,_,_,_,_,_,_,_,_,_⟩
  have hzero : (p (at80 j 42)).hi=0 := by
    by_cases hn : (p (at80 j 42)).hi=0
    · exact hn
    · exfalso
      have hb:=(hsecond (at80 j 42)).1.2.1
      have hone : (p (at80 j 42)).hi=1 := by omega
      have eq40 : q (at80 j 40)=(⟨0,0,8⟩ : Port) := by
        simpa only [hone] using q40
      have ez40 : z (at80 j 40)=8 := by simpa only [hone] using z40
      have eq41 : q (at80 j 41)=(⟨0,1,0⟩ : Port) := by
        simpa only [hone] using q41
      have hphase38 : ((38 : Fin 80).val%4)=2 := by
        change (38 : Nat)%4=2
        decide +kernel
      have hphase39 : ((39 : Fin 80).val%4)=3 := by
        change (39 : Nat)%4=3
        decide +kernel
      have g38 : Step 2 (q (at80 j 38)) (z (at80 j 38))
          (z (at80 j 39)) (r (at80 j 38)) := by
        simpa only [hphase38] using
          (third4044LinkAt q r z hthird j (38 : Fin 80) (39 : Fin 80) (by rfl))
      have g39 : Step 3 (q (at80 j 39)) (z (at80 j 39))
          (z (at80 j 40)) (r (at80 j 39)) := by
        simpa only [hphase39] using
          (third4044LinkAt q r z hthird j (39 : Fin 80) (40 : Fin 80) (by rfl))
      rw [q39,ez40] at g39
      have eq38:=local_high38 (d38 := d38) (g38 := g38) (g39 := g39)
        (v38 := (hfourth (at80 j 38)).1.2.1)
        (v39 := (hfourth (at80 j 39)).1.2.1)
      exact Rec0Rotation.CompactDonorBranchTwoLinkObstruction.four_port_two_link_obstruction
        j q r s z w eq38 q39 eq40 eq41 hthird hfourth hs
  refine ⟨hzero,?_,?_,low42 hzero⟩
  · simpa only [hzero,Nat.mul_zero,Nat.add_zero] using q40
  · simpa only [hzero,Nat.mul_zero,Nat.add_zero] using z40

/-- A fifth actual Link supplies final-target validity. -/
theorem b_one_five_links_low42
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    (p (at80 j 42)).hi=0 ∧
    q (at80 j 40)=(⟨0,0,4⟩ : Port) ∧
    z (at80 j 40)=4 ∧ q (at80 j 42)=(⟨0,1,9⟩ : Port) := by
  exact b_one_four_links_valid_low42 B p q r s y z w hfirst hsecond
    hthird hfourth (fun i => (hfifth i).1) j hB hp44 a b c hp

#print axioms b_one_four_links_valid_low42
#print axioms b_one_five_links_low42

#print axioms b_one_third_carry_window
#print axioms b_one_four_links_carry_window
end Rec0Rotation.CompactDonorThirdWindow4044
