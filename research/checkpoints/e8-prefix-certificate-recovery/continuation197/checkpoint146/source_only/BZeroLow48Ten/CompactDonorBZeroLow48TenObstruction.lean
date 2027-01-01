import CompactDonorBZeroLow48Contact
import CompactGrowingZeroPair
import CompactFiniteColumnCycle
import Lean.PrivateName

/-! The B0 low48 contact with third coefficient45=10 produces the exact
growing-zero pair at46/47. The SAME finite tail supplies all target
bounds and is excluded by the independent generic pair theorem. -/
namespace Rec0Rotation.CompactDonorBZeroLow48TenObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorBZeroLow48Contact
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactGrowingZeroPair
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_five_impossible
    (q50 q52 r49 r50 r51 r52 : Port)
    (y50 y51 y52 y53 : Nat)
    (l50 : q50.lo=1) (d50 : q50.delay=7+q50.hi)
    (l52 : q52.lo=1) (d52 : 3≤q52.delay+q52.hi)
    (f49 : Step 1 (⟨0,0,0⟩ : Port) 5 y50 r49)
    (f50 : Step 2 q50 y50 y51 r50)
    (f51 : Step 3 (⟨0,1,0⟩ : Port) y51 y52 r51)
    (f52 : Step 0 q52 y52 y53 r52)
    (b49 : r49.hi≤1) (b50 : r50.hi≤1)
    (b51 : r51.hi≤1) (b52 : r52.hi≤1) : False := by
  obtain ⟨_,_,_,_,_,_,_,e49,ll49,ul49,_,_⟩ :=
    bZeroContactOdd 1 _ _ _ _ f49 (by rfl) (by rfl)
  obtain ⟨_,bq50,_,_,_,bl50,dr50,e50,h50,ll50,ul50⟩ :=
    bZeroContactGrow 2 _ _ _ _ f50 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl51,_,e51,ll51,ul51,lh51,uh51⟩ :=
    bZeroContactOdd 3 _ _ _ _ f51 (by rfl) (by rfl)
  obtain ⟨_,bq52,dq52,_,_,bl52,e52,_,lh52,uh52⟩ :=
    bZeroContactDelete 0 _ _ _ _ f52 (by rfl) (by rfl)
  clear f49 f50 f51 f52
  change 2*5+0+r49.hi=10*r49.lo+10*0+y50 at e49
  change 10*r49.lo≤5+0 at ll49
  change 5+0≤10*r49.lo+9 at ul49
  change 2*y51+0+r51.hi=10*r51.lo+10*1+y52 at e51
  change 10*r51.lo≤y51+0 at ll51
  change y51+0≤10*r51.lo+9 at ul51
  change 10*1≤y51+r51.hi at lh51
  change y51+r51.hi≤10*1+9 at uh51
  have lo49 : r49.lo=0 := by omega
  have ey50 : y50=10+r49.hi := by omega
  have high50 : q50.hi=1 := by omega
  have low50 : r50.lo=1 := by omega
  have ey51 : y51=9+r49.hi := by omega
  by_cases h49 : r49.hi=0
  · have ey51' : y51=9 := by omega
    have low51 : r51.lo=0 := by omega
    have high51 : r51.hi=1 := by omega
    have ey52 : y52=9 := by omega
    have delay52 : q52.delay=0 := by omega
    omega
  · have h49' : r49.hi=1 := by omega
    have ey51' : y51=10 := by omega
    have low51 : r51.lo=1 := by omega
    have ey52 : y52=r51.hi := by omega
    have high52 : q52.hi=0 := by omega
    omega

private theorem local_ten_pair
    (r46 r48 s46 s47 s48 : Port) (z46 z47 z48 z49 : Nat)
    (l46 : r46.lo=0) (d46 : r46.delay=r46.hi)
    (l48 : r48.lo=0)
    (low48 : 1≤r48.delay+r48.hi) (up48 : r48.delay+r48.hi≤4)
    (f46 : Step 2 r46 z46 z47 s46)
    (f47 : Step 3 (⟨0,1,0⟩ : Port) z47 z48 s47)
    (f48 : Step 0 r48 z48 z49 s48)
    (b46 : s46.hi≤1) (b47 : s47.hi≤1) (b48 : s48.hi≤1) :
    s46=(⟨0,1,0⟩ : Port) ∧ s47=(⟨1,1,0⟩ : Port) := by
  obtain ⟨_,br46,_,uz46,_,bl46,ds46,e46,h46,ll46,ul46⟩ :=
    bZeroContactGrow 2 _ _ _ _ f46 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl47,ds47,e47,ll47,ul47,lh47,uh47⟩ :=
    bZeroContactOdd 3 _ _ _ _ f47 (by rfl) (by rfl)
  obtain ⟨_,br48,_,_,_,bl48,e48,_,lh48,uh48⟩ :=
    bZeroContactDelete 0 _ _ _ _ f48 (by rfl) (by rfl)
  clear f46 f47 f48
  change 2*z47+0+s47.hi=10*s47.lo+10*1+z48 at e47
  change 10*s47.lo≤z47+0 at ll47
  change z47+0≤10*s47.lo+9 at ul47
  change 10*1≤z47+s47.hi at lh47
  change z47+s47.hi≤10*1+9 at uh47
  have lower47 : 9≤z47 := by omega
  have no9 : z48≠9 := by omega
  have high46 : r46.hi=1 := by
    by_cases hh : r46.hi=1
    · exact hh
    · have hz : r46.hi=0 := by omega
      have ez46 : z46=9 := by omega
      have ez47 : z47=9 := by omega
      omega
  have low46 : s46.lo=0 := by
    by_cases hh : s46.lo=0
    · exact hh
    · have hh' : s46.lo=1 := by omega
      have ez47 : z47=9 := by omega
      omega
  have ez46 : z46=9 := by omega
  have ez47 : z47=10 := by omega
  have low47 : s47.lo=1 := by omega
  have ez48 : z48=s47.hi := by omega
  have positive48 : 1≤z48 := by
    by_cases hz : z48=0
    · have dh : r48.delay=0 := by omega
      have hh : r48.hi=0 := by omega
      omega
    · omega
  have high47 : s47.hi=1 := by omega
  exact ⟨seamPortEq _ 0 1 0 low46 (by omega) (by omega),
    seamPortEq _ 1 1 0 low47 high47 ds47⟩

theorem b_zero_low48_ten_no_terminal_cap
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0) (h45 : y (at80 j 45)=10)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs s (fun k => portFamily k.val (E k)) := by
  intro htail
  have hs : ∀ k : Time, Valid k.val (s k) :=
    fun k => (joined_rows_physical E cs s htail k).1
  obtain ⟨h50,contacts⟩ :=
    b_zero_low48_four_links_contacts B p q r s x y z
      hfirst hsecond hthird hfourth j hB h48
  rcases contacts with h9 | h10 | h12
  · have hh := h9.1
    omega
  · rcases h10 with ⟨_,h52,_,_,_,_,_,_,r46,r47,l48,charge48⟩
    obtain ⟨seam,_,join52⟩ :=
      donor_second_joined_seams B p q x hfirst hsecond
        (fun k => (hthird k).1) j
    have q49 : q (at80 j 49)=(⟨0,0,0⟩ : Port) := by
      simpa only [h50,Nat.sub_self] using seam.target49
    have l50 : (q (at80 j 50)).lo=1 := by
      simpa only [h50] using seam.targetLow50
    have d50 : (q (at80 j 50)).delay=7+(q (at80 j 50)).hi := by
      have hd := seam.targetDelay50
      change (q (at80 j 50)).delay+(p (at80 j 50)).hi=
        4+4*(p (at80 j 52)).hi+(q (at80 j 50)).hi at hd
      omega
    have q51 : q (at80 j 51)=(⟨0,1,0⟩ : Port) := by
      simpa only [h52] using seam.target51
    have l52 : (q (at80 j 52)).lo=1 := by
      simpa only [h52] using seam.targetLow52
    have lower52 : 3≤(q (at80 j 52)).delay+(q (at80 j 52)).hi := by omega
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
    have phase50 : (50 : Fin 80).val%4=2 := by
      change (50 : Nat)%4=2
      decide +kernel
    have phase51 : (51 : Fin 80).val%4=3 := by
      change (51 : Nat)%4=3
      decide +kernel
    have phase52 : (52 : Fin 80).val%4=0 := by
      change (52 : Nat)%4=0
      decide +kernel
    have g49 := seamLinkAt _ _ _ hthird j (49 : Fin 80) (50 : Fin 80) (by rfl)
    have g50 := seamLinkAt _ _ _ hthird j (50 : Fin 80) (51 : Fin 80) (by rfl)
    have g51 := seamLinkAt _ _ _ hthird j (51 : Fin 80) (52 : Fin 80) (by rfl)
    have g52 := seamLinkAt _ _ _ hthird j (52 : Fin 80) (53 : Fin 80) (by rfl)
    simp only [phase49,q49] at g49
    simp only [phase50] at g50
    simp only [phase51,q51] at g51
    simp only [phase52] at g52
    have upper49 : y (at80 j 49)≤9 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hu⟩ :=
        bZeroContactOdd 1 _ _ _ _ g49 (by rfl) (by rfl)
      change y (at80 j 49)+(r (at80 j 49)).hi≤10*0+9 at hu
      omega
    have lower49 : 6≤y (at80 j 49) := by
      by_cases he : y (at80 j 49)=5
      · have g49' : Step 1 (⟨0,0,0⟩ : Port) 5
            (y (at80 j 50)) (r (at80 j 49)) := by
          simpa only [he] using g49
        exact False.elim (local_five_impossible
          (l50 := l50) (d50 := d50) (l52 := l52) (d52 := lower52)
          (f49 := g49') (f50 := g50) (f51 := g51) (f52 := g52)
          (b49 := (hfourth (at80 j 49)).1.2.1)
          (b50 := (hfourth (at80 j 50)).1.2.1)
          (b51 := (hfourth (at80 j 51)).1.2.1)
          (b52 := (hfourth (at80 j 52)).1.2.1))
      · omega
    have l46 : (r (at80 j 46)).lo=0 := by
      have hh := congrArg Port.lo r46
      change (r (at80 j 46)).lo=0 at hh
      exact hh
    have d46 : (r (at80 j 46)).delay=(r (at80 j 46)).hi := by
      have hh := congrArg Port.delay r46
      change (r (at80 j 46)).delay=(r (at80 j 46)).hi at hh
      exact hh
    have f46 := seamLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl)
    have f47 := seamLinkAt _ _ _ hfourth j (47 : Fin 80) (48 : Fin 80) (by rfl)
    have f48 := seamLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl)
    simp only [phase46] at f46
    simp only [phase47,r47] at f47
    simp only [phase48] at f48
    have out := local_ten_pair
      (l46 := l46) (d46 := d46) (l48 := l48)
      (low48 := by omega) (up48 := by omega)
      (f46 := f46) (f47 := f47) (f48 := f48)
      (b46 := (hs (at80 j 46)).2.1)
      (b47 := (hs (at80 j 47)).2.1)
      (b48 := (hs (at80 j 48)).2.1)
    have tick46 : tick (at80 j 46)=at80 j 47 := by
      apply Fin.ext
      change (80*j.val+46+1)%240=80*j.val+47
      have hj := j.isLt
      omega
    have hp : GrowingZeroPair s (at80 j 46) := by
      exact ⟨out.1,by simpa only [tick46] using out.2⟩
    have hphase : (at80 j 46).val%4=2 := by
      change (80*j.val+46)%4=2
      omega
    exact growing_zero_pair_no_terminal_cap E cs s (at80 j 46) hphase hp htail
  · have hh := h12.1
    omega

#print axioms b_zero_low48_ten_no_terminal_cap
end Rec0Rotation.CompactDonorBZeroLow48TenObstruction
