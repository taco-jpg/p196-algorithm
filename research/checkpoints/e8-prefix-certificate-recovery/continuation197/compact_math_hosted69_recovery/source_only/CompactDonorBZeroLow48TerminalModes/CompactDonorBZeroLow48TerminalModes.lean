import CompactDonorBZeroLow48TenObstruction

/-! Two more original-Step exclusions leave two full actual B0/low48
terminal contacts. The SAME Joined tail supplies the target bounds. -/
namespace Rec0Rotation.CompactDonorBZeroLow48TerminalModes
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorBZeroActualWindow
open Rec0Rotation.CompactDonorBZeroLow48Contact
open Rec0Rotation.CompactDonorBZeroLow48TenObstruction
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_nine_high52_impossible
    (r48 s46 s47 s48 : Port) (z46 z47 z48 z49 : Nat)
    (l48 : r48.lo=0) (d48 : r48.delay≤4)
    (f46 : Step 2 (⟨1,1,0⟩ : Port) z46 z47 s46)
    (f47 : Step 3 (⟨0,1,0⟩ : Port) z47 z48 s47)
    (f48 : Step 0 r48 z48 z49 s48)
    (b46 : s46.hi≤1) (b47 : s47.hi≤1) : False := by
  obtain ⟨_,_,_,_,_,bl46,_,e46,h46,ll46,ul46⟩ :=
    bZeroContactGrow 2 _ _ _ _ f46 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl47,_,e47,ll47,ul47,lh47,uh47⟩ :=
    bZeroContactOdd 3 _ _ _ _ f47 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,_,e48,_,_,_⟩ :=
    bZeroContactDelete 0 _ _ _ _ f48 (by rfl) (by rfl)
  clear f46 f47 f48
  change z46+1+0=10*s46.lo+z47 at e46
  change z46+s46.hi=10*1+s46.delay at h46
  change 10*s46.lo≤z46+1 at ll46
  change z46+1≤10*s46.lo+9 at ul46
  change 2*z47+0+s47.hi=10*s47.lo+10*1+z48 at e47
  change 10*s47.lo≤z47+0 at ll47
  change z47+0≤10*s47.lo+9 at ul47
  change 10*1≤z47+s47.hi at lh47
  change z47+s47.hi≤10*1+9 at uh47
  have ez47 : z47=9 := by omega
  have low46 : s46.lo=1 := by omega
  have ez46 : z46=18 := by omega
  have low47 : s47.lo=0 := by omega
  have high47 : s47.hi=1 := by omega
  have ez48 : z48=9 := by omega
  omega

private theorem local_twelve_zero52_impossible
    (r44 r46 s44 s45 s46 s47 : Port)
    (z44 z45 z46 z47 z48 : Nat)
    (l44 : r44.lo=1) (d44 : r44.delay+r44.hi=9)
    (l46 : r46.lo=0) (d46 : r46.delay=4+r46.hi)
    (f44 : Step 0 r44 z44 z45 s44)
    (f45 : Step 1 (⟨1,0,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (f47 : Step 3 (⟨0,0,0⟩ : Port) z47 z48 s47)
    (b44 : s44.hi≤1) : False := by
  obtain ⟨_,br44,_,_,_,bl44,e44,h44,lh44,uh44⟩ :=
    bZeroContactDelete 0 _ _ _ _ f44 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl45,_,e45,ll45,ul45,lh45,uh45⟩ :=
    bZeroContactOdd 1 _ _ _ _ f45 (by rfl) (by rfl)
  obtain ⟨_,br46,_,_,_,bl46,ds46,e46,h46,ll46,ul46⟩ :=
    bZeroContactGrow 2 _ _ _ _ f46 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,uh47⟩ :=
    bZeroContactOdd 3 _ _ _ _ f47 (by rfl) (by rfl)
  clear f44 f45 f46 f47
  change 2*z45+1+s45.hi=10*s45.lo+10*0+z46 at e45
  change 10*s45.lo≤z45+1 at ll45
  change z45+1≤10*s45.lo+9 at ul45
  change 10*0≤z45+s45.hi at lh45
  change z45+s45.hi≤10*0+9 at uh45
  change z47+s47.hi≤10*0+9 at uh47
  have match44 : s44.lo=r44.hi := by omega
  have lower45 : 7≤z45 := by omega
  have upper45 : z45≤9 := by omega
  have upper47 : z47≤9 := by omega
  by_cases h9 : z45=9
  · have low45 : s45.lo=1 := by omega
    have high45 : s45.hi=0 := by omega
    have ez46 : z46=9 := by omega
    have low46 : s46.lo=0 := by omega
    omega
  · have up45 : z45≤8 := by omega
    have low45 : s45.lo=0 := by omega
    have lower46 : 15≤z46 := by omega
    have low46 : s46.lo=1 := by omega
    have high46 : r46.hi=1 := by omega
    omega

theorem b_zero_low48_terminal_modes
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs s (fun k => portFamily k.val (E k))) :
    (p (at80 j 50)).hi=1 ∧ (q (at80 j 46)).hi=0 ∧
    (((p (at80 j 52)).hi=0 ∧ (q (at80 j 48)).hi=0 ∧
      y (at80 j 45)=9 ∧ y (at80 j 46)=9 ∧
      y (at80 j 47)=1 ∧ y (at80 j 48)=3 ∧
      r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
      r (at80 j 46)=(⟨1,0,9⟩ : Port) ∧
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∧
      (r (at80 j 48)).lo=0 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+3=y (at80 j 49)) ∨
    ((p (at80 j 52)).hi=1 ∧ (q (at80 j 48)).hi=1 ∧
      y (at80 j 45)=12 ∧ y (at80 j 46)=5 ∧
      y (at80 j 47)=7 ∧ y (at80 j 48)=14 ∧
      r (at80 j 45)=(⟨1,1,0⟩ : Port) ∧
      r (at80 j 46)=(⟨0,(r (at80 j 46)).hi,5+(r (at80 j 46)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,0,0⟩ : Port) ∧
      (r (at80 j 48)).lo=1 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+4=y (at80 j 49))) := by
  have hs : ∀ k : Time, Valid k.val (s k) :=
    fun k => (joined_rows_physical E cs s htail k).1
  obtain ⟨h50,contacts⟩ :=
    b_zero_low48_four_links_contacts B p q r s x y z
      hfirst hsecond hthird hfourth j hB h48
  have bp52 := (hsecond (at80 j 52)).1.2.1
  have seam := donor_second_seam B p q x hfirst hsecond
    (fun k => (hthird k).1) j
  have q49 : q (at80 j 49)=(⟨0,0,0⟩ : Port) := by
    simpa only [h50,Nat.sub_self] using seam.target49
  have phase44 : (44 : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : (48 : Fin 80).val%4=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have phase49 : (49 : Fin 80).val%4=1 := by
    change (49 : Nat)%4=1
    decide +kernel
  have g49 := seamLinkAt _ _ _ hthird j (49 : Fin 80) (50 : Fin 80) (by rfl)
  simp only [phase49,q49] at g49
  have upper49 : y (at80 j 49)≤9 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hu⟩ :=
      bZeroContactOdd 1 _ _ _ _ g49 (by rfl) (by rfl)
    change y (at80 j 49)+(r (at80 j 49)).hi≤10*0+9 at hu
    omega
  have f44 := seamLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl)
  have f45 := seamLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl)
  have f46 := seamLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl)
  have f47 := seamLinkAt _ _ _ hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl)
  have f48 := seamLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl)
  simp only [phase44] at f44
  simp only [phase45] at f45
  simp only [phase46] at f46
  simp only [phase47] at f47
  simp only [phase48] at f48
  rcases contacts with h9 | h10 | h12
  · rcases h9 with ⟨ey45,hq48,hc,ey46,ey47,ey48,er45,er46,er47,lr48,dr48⟩
    have h52 : (p (at80 j 52)).hi=0 := by
      by_cases hz : (p (at80 j 52)).hi=0
      · exact hz
      · have ho : (p (at80 j 52)).hi=1 := by omega
        have r46' : r (at80 j 46)=(⟨1,1,0⟩ : Port) := by
          simpa only [ho,Nat.mul_one,Nat.sub_self] using er46
        have ff46 : Step 2 (⟨1,1,0⟩ : Port)
            (z (at80 j 46)) (z (at80 j 47)) (s (at80 j 46)) := by
          simpa only [r46'] using f46
        have ff47 : Step 3 (⟨0,1,0⟩ : Port)
            (z (at80 j 47)) (z (at80 j 48)) (s (at80 j 47)) := by
          simpa only [er47] using f47
        exact False.elim (local_nine_high52_impossible
          (l48 := lr48) (d48 := by omega)
          (f46 := ff46) (f47 := ff47) (f48 := f48)
          (b46 := (hs (at80 j 46)).2.1)
          (b47 := (hs (at80 j 47)).2.1))
    exact ⟨h50,by omega,Or.inl ⟨h52,hq48,ey45,ey46,by omega,by omega,
      er45,by simpa only [h52,Nat.mul_zero,Nat.sub_zero] using er46,
      er47,lr48,by omega⟩⟩
  · exact False.elim (b_zero_low48_ten_no_terminal_cap
      B p q r s x y z hfirst hsecond hthird hfourth j hB h48 h10.1 E cs htail)
  · rcases h12 with ⟨ey45,hq46,hq48,ey46,ey47,ey48,er45,er46,er47,lr48,dr48⟩
    have h52 : (p (at80 j 52)).hi=1 := by
      by_cases ho : (p (at80 j 52)).hi=1
      · exact ho
      · have hz : (p (at80 j 52)).hi=0 := by omega
        obtain ⟨_,_,_,_,_,_,_,_,eq44,_,_,_,_,_,_,_,hy44,_,_⟩ :=
          b_zero_four_links_right_window B p q r s x y z
            hfirst hsecond hthird hfourth j hB
        have eq44' : q (at80 j 44)=(⟨0,1,3⟩ : Port) := by
          simpa only [h48,Nat.mul_zero,Nat.add_zero] using eq44
        have hy44' : y (at80 j 44)=13 := by
          simpa only [h48,Nat.mul_zero,Nat.add_zero] using hy44
        have g44 := seamLinkAt _ _ _ hthird j (44 : Fin 80) (45 : Fin 80) (by rfl)
        simp only [phase44,eq44',hy44',ey45] at g44
        obtain ⟨_,_,_,_,_,_,el,eh,_,_⟩ :=
          bZeroContactDelete 0 _ _ _ _ g44 (by rfl) (by rfl)
        change 13+0=10*(r (at80 j 44)).lo+3 at el
        change 13+(r (at80 j 44)).hi+(r (at80 j 44)).delay=10*1+12 at eh
        have l44 : (r (at80 j 44)).lo=1 := by omega
        have d44 : (r (at80 j 44)).delay+(r (at80 j 44)).hi=9 := by omega
        have l46 : (r (at80 j 46)).lo=0 := by
          have hh := congrArg Port.lo er46
          change (r (at80 j 46)).lo=0 at hh
          exact hh
        have d46 : (r (at80 j 46)).delay=4+(r (at80 j 46)).hi := by
          have hh := congrArg Port.delay er46
          change (r (at80 j 46)).delay=
            4+(p (at80 j 52)).hi+(r (at80 j 46)).hi at hh
          simpa only [hz,Nat.add_zero] using hh
        have ff45 : Step 1 (⟨1,0,0⟩ : Port)
            (z (at80 j 45)) (z (at80 j 46)) (s (at80 j 45)) := by
          have r45' : r (at80 j 45)=(⟨1,0,0⟩ : Port) := by
            simpa only [hz] using er45
          simpa only [r45'] using f45
        have ff47 : Step 3 (⟨0,0,0⟩ : Port)
            (z (at80 j 47)) (z (at80 j 48)) (s (at80 j 47)) := by
          simpa only [er47] using f47
        exact False.elim (local_twelve_zero52_impossible
          (l44 := l44) (d44 := d44) (l46 := l46) (d46 := d46)
          (f44 := f44) (f45 := ff45) (f46 := f46) (f47 := ff47)
          (b44 := (hs (at80 j 44)).2.1))
    exact ⟨h50,hq46,Or.inr ⟨h52,hq48,ey45,by omega,by omega,by omega,
      by simpa only [h52] using er45,
      by simpa only [h52] using er46,er47,lr48,by omega⟩⟩

#print axioms b_zero_low48_terminal_modes
end Rec0Rotation.CompactDonorBZeroLow48TerminalModes
