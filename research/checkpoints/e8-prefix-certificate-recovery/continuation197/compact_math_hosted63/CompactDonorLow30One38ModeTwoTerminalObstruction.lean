import CompactDonorLow30One38ModeTwoTerminalContact

/-! No finite terminal-family continuation of the actual coefficient-two
C1/zero50 contact. All extra target bounds come from the SAME Joined tail. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix
open Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalContact
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem terminal_boundary (E : Time → Fin 2) (j : Epoch) :
    (portFamily (at80 j 36).val (E (at80 j 36))).hi=0 ∧
    1≤(portFamily (at80 j 34).val (E (at80 j 34))).delay := by
  have general : ∀ e f : Fin 2,
      (portFamily (at80 j 36).val e).hi=0 ∧
      1≤(portFamily (at80 j 34).val f).delay := by
    intro e f
    have hf := f.isLt
    have val34 : (34 : Fin 80).val=34 := by
      change (34 : Nat)%80=34
      decide +kernel
    have val36 : (36 : Fin 80).val=36 := by
      change (36 : Nat)%80=36
      decide +kernel
    change (portFamily (80*j.val+(36 : Fin 80).val) e).hi=0 ∧
      1≤(portFamily (80*j.val+(34 : Fin 80).val) f).delay
    rw [val34,val36]
    have hj:=j.isLt
    have casesj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases casesj with h | h | h <;> constructor <;>
      simp [portFamily,h] <;> omega
  exact general (E (at80 j 36)) (E (at80 j 34))

private theorem continued_middle_data
    (u34 v34 w34 w35 w36 w37 : Port)
    (c34 c35 c36 d34 d35 d36 d37 d38 : Nat)
    (lu34 : u34.lo=1) (du34 : u34.delay=2+u34.hi)
    (n34 : Step 2 u34 c34 c35 v34)
    (n35 : Step 3 (⟨0,1,0⟩ : Port) c35 c36 (⟨0,1,0⟩ : Port))
    (g34 : Step 2 v34 d34 d35 w34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) d35 d36 w35)
    (g36 : Step 0 (⟨0,1,3⟩ : Port) d36 d37 w36)
    (g37 : Step 1 (⟨0,1,0⟩ : Port) d37 d38 w37)
    (bw34 : w34.hi≤1) (bw35 : w35.hi≤1)
    (bw36 : w36.hi≤1) (bw37 : w37.hi≤1) :
    w34=(⟨0,1,0⟩ : Port) ∧ w35=(⟨1,1,0⟩ : Port) ∧
    w36.lo=1 ∧ 6≤w36.delay+w36.hi := by
  have bu34:=n34.1.2.1
  have bv34:=g34.1.2.1
  have highN34:=n34.2.2.2.2.1
  have highN35:=n35.2.2.2.2.1
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  have high36:=g36.2.2.2.2.1
  have high37:=g37.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu34]
    at n34 n35 g34 g35 g36 g37
  have ec35 : c35=9 := by omega
  have ed36 : d36=13 := by omega
  have ed35 : d35=16 := by omega
  have bitU34 : u34.hi=0 ∨ u34.hi=1 := by omega
  have zeroU34 : u34.hi=0 := by
    rcases bitU34 with hz | ho
    · exact hz
    · have ec34 : c34=15 := by omega
      have lv34 : v34.lo=1 := by omega
      have dv34 : v34.delay=5+v34.hi := by omega
      omega
  have ec34 : c34=6 := by omega
  have lv34 : v34.lo=0 := by omega
  have dv34 : v34.delay=6+v34.hi := by omega
  have oneV34 : v34.hi=1 := by omega
  have ed34 : d34=9 := by omega
  have lower37 : 9≤d37 := by omega
  exact ⟨lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
    by omega,by omega⟩

private theorem charged_010_110_impossible
    (w36 x34 x35 x36 : Port) (e34 e35 e36 e37 : Nat)
    (lw36 : w36.lo=1) (cw36 : 6≤w36.delay+w36.hi)
    (h34 : Step 2 (⟨0,1,0⟩ : Port) e34 e35 x34)
    (h35 : Step 3 (⟨1,1,0⟩ : Port) e35 e36 x35)
    (h36 : Step 0 w36 e36 e37 x36)
    (bx35 : x35.hi≤1) (bx36 : x36.hi≤1) : False := by
  have high34:=h34.2.2.2.2.1
  have high35:=h35.2.2.2.2.1
  have high36:=h36.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lw36]
    at h34 h35 h36
  have upper35 : e35≤9 := by omega
  have ee35 : e35=9 := by omega
  have ee36 : e36=0 := by omega
  omega

theorem b_one_mode_two_zero50_no_terminal_cap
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
    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column) : ¬ Joined cs v (fun i => portFamily i.val (E i)) := by
  intro htail
  obtain ⟨_,_,_,lu34,du34,eu35,_,_,_,_⟩ :=
    b_one_mode_two_zero50_terminal_cap_prefix B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero E cs htail
  obtain ⟨_,_,_,_,_,_,_,_,ev35,ev36,ev37,_,_,_,_,_,_,_⟩ :=
    b_one_mode_two_zero50_terminal_cap_contact B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero E cs htail
  have phase34 : ((34 : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((35 : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : ((36 : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((37 : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have n34 : Step 2 (u (at80 j 34)) (c (at80 j 34))
      (c (at80 j 35)) (v (at80 j 34)) := by
    simpa only [phase34] using
      (lowThirtyLinkAt u v c hseventh j (34 : Fin 80) (35 : Fin 80) (by rfl))
  have n35 : Step 3 (⟨0,1,0⟩ : Port) (c (at80 j 35))
      (c (at80 j 36)) (⟨0,1,0⟩ : Port) := by
    simpa only [phase35,eu35,ev35] using
      (lowThirtyLinkAt u v c hseventh j (35 : Fin 80) (36 : Fin 80) (by rfl))
  cases cs with
  | nil =>
      have hp : v=(fun i => portFamily i.val (E i)) := htail
      have hh : (v (at80 j 36)).hi=1 := congrArg Port.hi ev36
      rw [hp] at hh
      change (portFamily (at80 j 36).val (E (at80 j 36))).hi=1 at hh
      have hz := (terminal_boundary E j).1
      omega
  | cons d ds =>
      obtain ⟨w,hw,ht⟩ := htail
      have hwv := terminalPrefixValid E ds w ht
      have g34 : Step 2 (v (at80 j 34)) (d (at80 j 34))
          (d (at80 j 35)) (w (at80 j 34)) := by
        simpa only [phase34] using
          (lowThirtyLinkAt v w d hw j (34 : Fin 80) (35 : Fin 80) (by rfl))
      have g35 : Step 3 (⟨0,1,0⟩ : Port) (d (at80 j 35))
          (d (at80 j 36)) (w (at80 j 35)) := by
        simpa only [phase35,ev35] using
          (lowThirtyLinkAt v w d hw j (35 : Fin 80) (36 : Fin 80) (by rfl))
      have g36 : Step 0 (⟨0,1,3⟩ : Port) (d (at80 j 36))
          (d (at80 j 37)) (w (at80 j 36)) := by
        simpa only [phase36,ev36] using
          (lowThirtyLinkAt v w d hw j (36 : Fin 80) (37 : Fin 80) (by rfl))
      have g37 : Step 1 (⟨0,1,0⟩ : Port) (d (at80 j 37))
          (d (at80 j 38)) (w (at80 j 37)) := by
        simpa only [phase37,ev37] using
          (lowThirtyLinkAt v w d hw j (37 : Fin 80) (38 : Fin 80) (by rfl))
      obtain ⟨ew34,ew35,lw36,cw36⟩ := continued_middle_data
        (u (at80 j 34)) (v (at80 j 34))
        (w (at80 j 34)) (w (at80 j 35)) (w (at80 j 36)) (w (at80 j 37))
        (c (at80 j 34)) (c (at80 j 35)) (c (at80 j 36))
        (d (at80 j 34)) (d (at80 j 35)) (d (at80 j 36))
        (d (at80 j 37)) (d (at80 j 38))
        lu34 du34 n34 n35 g34 g35 g36 g37
        (hwv (at80 j 34)).2.1 (hwv (at80 j 35)).2.1
        (hwv (at80 j 36)).2.1 (hwv (at80 j 37)).2.1
      cases ds with
      | nil =>
          have hp : w=(fun i => portFamily i.val (E i)) := ht
          have hd : (w (at80 j 34)).delay=0 := congrArg Port.delay ew34
          rw [hp] at hd
          change (portFamily (at80 j 34).val (E (at80 j 34))).delay=0 at hd
          have hpos := (terminal_boundary E j).2
          omega
      | cons e es =>
          obtain ⟨k,hk,hkt⟩ := ht
          have hkv := terminalPrefixValid E es k hkt
          have f34 : Step 2 (⟨0,1,0⟩ : Port) (e (at80 j 34))
              (e (at80 j 35)) (k (at80 j 34)) := by
            simpa only [phase34,ew34] using
              (lowThirtyLinkAt w k e hk j (34 : Fin 80) (35 : Fin 80) (by rfl))
          have f35 : Step 3 (⟨1,1,0⟩ : Port) (e (at80 j 35))
              (e (at80 j 36)) (k (at80 j 35)) := by
            simpa only [phase35,ew35] using
              (lowThirtyLinkAt w k e hk j (35 : Fin 80) (36 : Fin 80) (by rfl))
          have f36 : Step 0 (w (at80 j 36)) (e (at80 j 36))
              (e (at80 j 37)) (k (at80 j 36)) := by
            simpa only [phase36] using
              (lowThirtyLinkAt w k e hk j (36 : Fin 80) (37 : Fin 80) (by rfl))
          exact charged_010_110_impossible
            (w (at80 j 36)) (k (at80 j 34)) (k (at80 j 35)) (k (at80 j 36))
            (e (at80 j 34)) (e (at80 j 35)) (e (at80 j 36)) (e (at80 j 37))
            lw36 cw36 f34 f35 f36 (hkv (at80 j 35)).2.1 (hkv (at80 j 36)).2.1

#print axioms b_one_mode_two_zero50_no_terminal_cap
end Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalObstruction
