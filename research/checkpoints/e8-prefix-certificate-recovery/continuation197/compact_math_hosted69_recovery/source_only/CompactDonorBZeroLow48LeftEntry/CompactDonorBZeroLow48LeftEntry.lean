import CompactDonorBZeroLow48TerminalModes

/-! Exact actual fourth-column left entry for the two remaining B0/low48
terminal contacts. Both actual R44 and S44 high fields are retained. -/
namespace Rec0Rotation.CompactDonorBZeroLow48LeftEntry
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBZeroActualWindow
open Rec0Rotation.CompactDonorBZeroLow48TerminalModes
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_entry
    (c : Nat) (bc : c≤1) (r44 r45 s43 s44 s45 : Port)
    (z43 z44 z45 z46 : Nat)
    (lr44 : r44.lo=1) (dr44 : r44.delay+r44.hi=6+3*c)
    (hr45 : r45.hi=1)
    (f43 : Step 3 (⟨0,0,0⟩ : Port) z43 z44 s43)
    (f44 : Step 0 r44 z44 z45 s44)
    (f45 : Step 1 r45 z45 z46 s45)
    (bs44 : s44.hi≤1) (bs45 : s45.hi≤1) :
    z44=5+3*c+9*r44.hi ∧ s44.lo=r44.hi ∧
    s44.delay+s44.hi+5+3*c=z45+r44.hi ∧ 9≤z45 ∧
    4+r44.hi≤s44.delay+s44.hi+3*c ∧
    s43.lo=0 ∧ s43.delay=0 ∧
    2*z43+s43.hi=5+3*c+9*r44.hi := by
  obtain ⟨_,_,_,_,_,_,ds43,e43,ll43,ul43,_,uh43⟩ :=
    bZeroContactOdd 3 _ _ _ _ f43 (by rfl) (by rfl)
  obtain ⟨_,br44,_,_,_,bl44,e44,h44,lh44,uh44⟩ :=
    bZeroContactDelete 0 _ _ _ _ f44 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lh45,_⟩ :=
    bZeroContactOdd 1 _ _ _ _ f45 (by rfl) (by rfl)
  clear f43 f44 f45
  change 2*z43+0+s43.hi=10*s43.lo+10*0+z44 at e43
  change 10*s43.lo≤z43+0 at ll43
  change z43+0≤10*s43.lo+9 at ul43
  change z43+s43.hi≤10*0+9 at uh43
  have match44 : s44.lo=r44.hi := by omega
  have ez44 : z44=5+3*c+9*r44.hi := by omega
  have ez45 : s44.delay+s44.hi+5+3*c=z45+r44.hi := by omega
  have lower45 : 9≤z45 := by omega
  have low43 : s43.lo=0 := by omega
  exact ⟨ez44,match44,ez45,lower45,by omega,low43,ds43,by omega⟩

theorem b_zero_low48_terminal_left_entry
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs s (fun k => portFamily k.val (E k))) :
    (r (at80 j 44)).lo=1 ∧
    (r (at80 j 44)).delay+(r (at80 j 44)).hi=6+3*(p (at80 j 52)).hi ∧
    z (at80 j 44)=5+3*(p (at80 j 52)).hi+9*(r (at80 j 44)).hi ∧
    (s (at80 j 44)).lo=(r (at80 j 44)).hi ∧
    (s (at80 j 44)).delay+(s (at80 j 44)).hi+5+3*(p (at80 j 52)).hi=
      z (at80 j 45)+(r (at80 j 44)).hi ∧
    9≤z (at80 j 45) ∧
    4+(r (at80 j 44)).hi≤
      (s (at80 j 44)).delay+(s (at80 j 44)).hi+3*(p (at80 j 52)).hi ∧
    (s (at80 j 43)).lo=0 ∧ (s (at80 j 43)).delay=0 ∧
    2*z (at80 j 43)+(s (at80 j 43)).hi=
      5+3*(p (at80 j 52)).hi+9*(r (at80 j 44)).hi := by
  have selected := b_zero_low48_terminal_modes B p q r s x y z
    hfirst hsecond hthird hfourth j hB h48 E cs htail
  have hy45 : y (at80 j 45)=9+3*(p (at80 j 52)).hi ∧
      (r (at80 j 45)).hi=1 := by
    rcases selected.2.2 with h0 | h1
    · rcases h0 with ⟨hc,_,ey,_,_,_,er,_,_,_,_⟩
      have hh := congrArg Port.hi er
      change (r (at80 j 45)).hi=1 at hh
      exact ⟨by omega,hh⟩
    · rcases h1 with ⟨hc,_,ey,_,_,_,er,_,_,_,_⟩
      have hh := congrArg Port.hi er
      change (r (at80 j 45)).hi=1 at hh
      exact ⟨by omega,hh⟩
  obtain ⟨_,_,_,_,_,_,_,_,eq44,_,_,_,_,_,_,_,hy44,er43,_⟩ :=
    b_zero_four_links_right_window B p q r s x y z
      hfirst hsecond hthird hfourth j hB
  have eq44' : q (at80 j 44)=(⟨0,1,3⟩ : Port) := by
    simpa only [h48,Nat.mul_zero,Nat.add_zero] using eq44
  have hy44' : y (at80 j 44)=13 := by
    simpa only [h48,Nat.mul_zero,Nat.add_zero] using hy44
  have phase43 : (43 : Fin 80).val%4=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : (44 : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have g44 := seamLinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl)
  simp only [phase44,eq44',hy44'] at g44
  obtain ⟨_,_,_,_,_,_,el,eh,_,_⟩ :=
    bZeroContactDelete 0 _ _ _ _ g44 (by rfl) (by rfl)
  change 13+0=10*(r (at80 j 44)).lo+3 at el
  change 13+(r (at80 j 44)).hi+(r (at80 j 44)).delay=
    10*1+y (at80 j 45) at eh
  have lr44 : (r (at80 j 44)).lo=1 := by omega
  have ey45 := hy45.1
  have dr44 : (r (at80 j 44)).delay+(r (at80 j 44)).hi=
      6+3*(p (at80 j 52)).hi := by omega
  have f43 := seamLinkAt _ _ _ hfourth j (43 : Fin 80) (44 : Fin 80) (by rfl)
  have f44 := seamLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have f45 := seamLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl)
  simp only [phase43,er43] at f43
  simp only [phase44] at f44
  simp only [phase45] at f45
  have hs : ∀ k : Time, Valid k.val (s k) :=
    fun k => (joined_rows_physical E cs s htail k).1
  exact ⟨lr44,dr44,local_entry
    (bc := (hsecond (at80 j 52)).1.2.1)
    (lr44 := lr44) (dr44 := dr44) (hr45 := hy45.2)
    (f43 := f43) (f44 := f44) (f45 := f45)
    (bs44 := (hs (at80 j 44)).2.1) (bs45 := (hs (at80 j 45)).2.1)⟩

#print axioms b_zero_low48_terminal_left_entry
end Rec0Rotation.CompactDonorBZeroLow48LeftEntry
