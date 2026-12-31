import CompactDonorLow30Middle
import CompactDonorBOneRightWindow

/-! Same-chain restrictions joining the low-H30 zero/zero branch to the
actual B1 right window. No remaining high bit is chosen canonically. -/
namespace Rec0Rotation.CompactDonorLow30RightJoin
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30Middle
open Rec0Rotation.CompactDonorBOneRightWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem moving_equations
    (p q : Port) (x y : Nat) (h : Step 0 p x y q) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay≤9 ∧ x≤18 ∧ y≤18 ∧ q.lo≤1 ∧
    x+p.lo=10*q.lo+p.delay ∧
    x+q.hi+q.delay=y+10*p.hi ∧
    10*p.hi≤x+q.hi ∧ x+q.hi≤10*p.hi+9 := by
  rcases h with ⟨hv,hx,hy,hl,hh,he,hb⟩
  have pl := hv.1
  have ph := hv.2.1
  have pd := hv.2.2.1
  change (x+p.lo)%10=p.delay at he
  change (x+q.hi)%10+q.delay=y at hb
  have lowSum := Nat.mod_add_div (x+p.lo) 10
  have highSum := Nat.mod_add_div (x+q.hi) 10
  have highRem : (x+q.hi)%10<10 := Nat.mod_lt _ (by decide)
  rw [hl,he] at lowSum
  rw [hh] at highSum
  clear hv hl hh he
  generalize hrem : (x+q.hi)%10=rem at hb highSum highRem
  clear hrem
  have balance : x+q.hi+q.delay=y+10*p.hi := by omega
  have lower : 10*p.hi≤x+q.hi := by omega
  have upper : x+q.hi≤10*p.hi+9 := by omega
  clear hb highSum highRem
  exact ⟨pl,ph,pd,hx,hy,by omega,by omega,balance,lower,upper⟩

#check @moving_equations

private theorem growing_equations
    (p q : Port) (x y : Nat) (h : Step 2 p x y q) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay≤9 ∧ x≤18 ∧ y≤18 ∧
    q.lo≤1 ∧ q.delay≤9 ∧
    x+p.lo+p.delay=y+10*q.lo ∧
    x+q.hi=10*p.hi+q.delay ∧
    10*q.lo≤x+p.lo ∧ x+p.lo≤10*q.lo+9 := by
  rcases h with ⟨hv,hx,hy,hl,hh,he,hb⟩
  have pl := hv.1
  have ph := hv.2.1
  have pd := hv.2.2.1
  change (x+p.lo)%10+p.delay=y at he
  change q.delay=(x+q.hi)%10 at hb
  have lowSum := Nat.mod_add_div (x+p.lo) 10
  have highSum := Nat.mod_add_div (x+q.hi) 10
  have lowRem : (x+p.lo)%10<10 := Nat.mod_lt _ (by decide)
  have highRem : (x+q.hi)%10<10 := Nat.mod_lt _ (by decide)
  rw [hl] at lowSum
  rw [hh,←hb] at highSum
  rw [←hb] at highRem
  clear hv hl hh hb
  generalize hrem : (x+p.lo)%10=rem at he lowSum lowRem
  clear hrem
  have balance : x+p.lo+p.delay=y+10*q.lo := by omega
  have lower : 10*q.lo≤x+p.lo := by omega
  have upper : x+p.lo≤10*q.lo+9 := by omega
  have lowBound : q.lo≤1 := by omega
  clear he lowSum lowRem
  exact ⟨pl,ph,pd,hx,hy,lowBound,by omega,balance,by omega,lower,upper⟩

#check @growing_equations

private theorem odd_equations
    (phase : Nat) (p q : Port) (x y : Nat)
    (hp : phase=1 ∨ phase=3) (h : Step phase p x y q) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay=0 ∧ x≤18 ∧ y≤18 ∧
    q.lo≤1 ∧ q.delay=0 ∧
    2*x+p.lo+q.hi=y+10*q.lo+10*p.hi ∧
    10*q.lo≤x+p.lo ∧ x+p.lo≤10*q.lo+9 ∧
    10*p.hi≤x+q.hi ∧ x+q.hi≤10*p.hi+9 := by
  rcases hp with rfl | rfl <;> rcases h with ⟨hv,hx,hy,hl,hh,he,hb⟩
  all_goals
    have pl := hv.1
    have ph := hv.2.1
    have pd : p.delay=0 := hv.2.2.2 (by rfl)
    change (x+p.lo)%10+(x+q.hi)%10=y at he
    change q.delay=0 at hb
    have lowSum := Nat.mod_add_div (x+p.lo) 10
    have highSum := Nat.mod_add_div (x+q.hi) 10
    have lowRem : (x+p.lo)%10<10 := Nat.mod_lt _ (by decide)
    have highRem : (x+q.hi)%10<10 := Nat.mod_lt _ (by decide)
    rw [hl] at lowSum
    rw [hh] at highSum
    clear hv hl hh
    generalize lowDef : (x+p.lo)%10=low at he lowSum lowRem
    generalize highDef : (x+q.hi)%10=high at he highSum highRem
    clear lowDef highDef
    have balance : 2*x+p.lo+q.hi=y+10*q.lo+10*p.hi := by omega
    have lowLower : 10*q.lo≤x+p.lo := by omega
    have lowUpper : x+p.lo≤10*q.lo+9 := by omega
    have highLower : 10*p.hi≤x+q.hi := by omega
    have highUpper : x+q.hi≤10*p.hi+9 := by omega
    have lowBound : q.lo≤1 := by omega
    clear he lowSum highSum lowRem highRem
    exact ⟨pl,ph,pd,hx,hy,lowBound,hb,balance,
      lowLower,lowUpper,highLower,highUpper⟩

#check @odd_equations

private theorem third_right_bits
    (c : Nat) (hc : c≤1) (q38 r36 r37 r38 : Port)
    (y37 y38 : Nat)
    (l38 : q38.lo=c) (d38 : q38.delay+c=3+q38.hi)
    (exit36 : r36.delay+r36.hi+2+4*c=y37)
    (g37 : Step 1 (⟨1,c,0⟩ : Port) y37 y38 r37)
    (g38 : Step 2 q38 y38 11 r38)
    (v36 : r36.hi≤1) (vd36 : r36.delay≤9)
    (v37 : r37.hi≤1) (v38 : r38.hi≤1) :
    c+q38.hi≤1 ∧
    r36.delay+r36.hi=1+6*c+5*q38.hi ∧
    r37=(⟨c,1-q38.hi,0⟩ : Port) ∧
    r38.lo=q38.hi ∧ r38.delay+q38.hi=8+r38.hi := by
  have n37:=odd_equations 1 _ _ _ _ (Or.inl rfl) g37
  have n38:=growing_equations _ _ _ _ g38
  clear g37 g38
  change (1 : Nat)≤1 ∧ c≤1 ∧ (0 : Nat)=0 ∧ y37≤18 ∧ y38≤18 ∧
    r37.lo≤1 ∧ r37.delay=0 ∧
    2*y37+1+r37.hi=y38+10*r37.lo+10*c ∧
    10*r37.lo≤y37+1 ∧ y37+1≤10*r37.lo+9 ∧
    10*c≤y37+r37.hi ∧ y37+r37.hi≤10*c+9 at n37
  have bt:=n38.2.1
  have a38 : y38=8+9*q38.hi := by omega
  have a37 : y37=3+10*c+5*q38.hi := by omega
  have e37 : r37=(⟨c,1-q38.hi,0⟩ : Port) :=
    lowThirtyPortEq r37 c (1-q38.hi) 0 (by omega) (by omega) (by omega)
  exact ⟨by omega,by omega,e37,by omega,by omega⟩

#check @third_right_bits

private theorem zero_right_bits_impossible
    (E : Nat) (hE : E≤1) (r36 r38 r40 s36 s37 s38 s39 s40 : Port)
    (w36 w37 w38 w39 w40 w41 : Nat)
    (l36 : r36.lo=1) (d36 : r36.delay+r36.hi=1)
    (l38 : r38.lo=0) (d38 : r38.delay=8+r38.hi)
    (l40 : r40.lo=0) (d40 : r40.delay+r40.hi=1+2*E)
    (f36 : Step 0 r36 w36 w37 s36)
    (f37 : Step 1 (⟨0,1,0⟩ : Port) w37 w38 s37)
    (f38 : Step 2 r38 w38 w39 s38)
    (f39 : Step 3 (⟨1,1,0⟩ : Port) w39 w40 s39)
    (f40 : Step 0 r40 w40 w41 s40)
    (v36 : s36.hi≤1) (vd36 : s36.delay≤9)
    (v37 : s37.hi≤1) (v38 : s38.hi≤1)
    (v39 : s39.hi≤1) (v40 : s40.hi≤1) : False := by
  have n36:=moving_equations _ _ _ _ f36
  have n37:=odd_equations 1 _ _ _ _ (Or.inl rfl) f37
  have n38:=growing_equations _ _ _ _ f38
  have n39:=odd_equations 3 _ _ _ _ (Or.inr rfl) f39
  have n40:=moving_equations _ _ _ _ f40
  clear f36 f37 f38 f39 f40
  change (0 : Nat)≤1 ∧ (1 : Nat)≤1 ∧ (0 : Nat)=0 ∧ w37≤18 ∧ w38≤18 ∧
    s37.lo≤1 ∧ s37.delay=0 ∧
    2*w37+0+s37.hi=w38+10*s37.lo+10*1 ∧
    10*s37.lo≤w37+0 ∧ w37+0≤10*s37.lo+9 ∧
    10*1≤w37+s37.hi ∧ w37+s37.hi≤10*1+9 at n37
  change (1 : Nat)≤1 ∧ (1 : Nat)≤1 ∧ (0 : Nat)=0 ∧ w39≤18 ∧ w40≤18 ∧
    s39.lo≤1 ∧ s39.delay=0 ∧
    2*w39+1+s39.hi=w40+10*s39.lo+10*1 ∧
    10*s39.lo≤w39+1 ∧ w39+1≤10*s39.lo+9 ∧
    10*1≤w39+s39.hi ∧ w39+s39.hi≤10*1+9 at n39
  have b36:=n36.2.1
  have b38:=n38.2.1
  have b40:=n40.2.1
  have a40 : w40=1+2*E+9*r40.hi := by omega
  have a39 : w39=10+E+4*r40.hi := by omega
  have a38 : w38=2+E+4*r40.hi+9*r38.hi := by omega
  have u37 : w37≤10 := by omega
  have a37 : w38≤1 ∨ w38=9 := by omega
  omega

#check @zero_right_bits_impossible

private theorem fourth_middle_bits
    (k c : Nat) (hk : k≤1) (hc : c≤1)
    (r34 r36 s32 s33 s34 s35 s36 : Port)
    (w32 w33 w34 w35 w36 w37 : Nat)
    (l34 : r34.lo=k) (d34 : r34.delay+k=3+2*c+r34.hi)
    (l36 : r36.lo=1) (d36 : r36.delay+r36.hi=6+c)
    (w32eq : w32+4*k=10+c)
    (f32 : Step 0 (⟨0,1-k,c+6*k⟩ : Port) w32 w33 s32)
    (f33 : Step 1 (⟨0,1-k,0⟩ : Port) w33 w34 s33)
    (f34 : Step 2 r34 w34 w35 s34)
    (f35 : Step 3 (⟨0,0,0⟩ : Port) w35 w36 s35)
    (f36 : Step 0 r36 w36 w37 s36)
    (v32 : s32.hi≤1) (vd32 : s32.delay≤9)
    (v33 : s33.hi≤1) (v34 : s34.hi≤1)
    (v35 : s35.hi≤1) (v36 : s36.hi≤1) :
    k+c=1 ∧ r34=(⟨k,k,3+2*c⟩ : Port) ∧
    r36=(⟨1,1,5+c⟩ : Port) ∧
    w32=6+5*c ∧ w33=6+5*c ∧ w34+11*c=13 ∧ w35=7 ∧ w36=14+c ∧
    s32=(⟨c,c,9*c⟩ : Port) ∧ s33=(⟨c,1-c,0⟩ : Port) ∧
    s34.lo=1-c ∧ s34.delay+c=3+s34.hi ∧
    s35=(⟨0,c,0⟩ : Port) ∧ s36.lo=1 := by
  have n32:=moving_equations _ _ _ _ f32
  have n33:=odd_equations 1 _ _ _ _ (Or.inl rfl) f33
  have n34:=growing_equations _ _ _ _ f34
  have n35:=odd_equations 3 _ _ _ _ (Or.inr rfl) f35
  have n36:=moving_equations _ _ _ _ f36
  clear f32 f33 f34 f35 f36
  change (0 : Nat)≤1 ∧ 1-k≤1 ∧ c+6*k≤9 ∧ w32≤18 ∧ w33≤18 ∧ s32.lo≤1 ∧
    w32+0=10*s32.lo+(c+6*k) ∧
    w32+s32.hi+s32.delay=w33+10*(1-k) ∧
    10*(1-k)≤w32+s32.hi ∧ w32+s32.hi≤10*(1-k)+9 at n32
  change (0 : Nat)≤1 ∧ 1-k≤1 ∧ (0 : Nat)=0 ∧ w33≤18 ∧ w34≤18 ∧
    s33.lo≤1 ∧ s33.delay=0 ∧
    2*w33+0+s33.hi=w34+10*s33.lo+10*(1-k) ∧
    10*s33.lo≤w33+0 ∧ w33+0≤10*s33.lo+9 ∧
    10*(1-k)≤w33+s33.hi ∧ w33+s33.hi≤10*(1-k)+9 at n33
  change (0 : Nat)≤1 ∧ (0 : Nat)≤1 ∧ (0 : Nat)=0 ∧ w35≤18 ∧ w36≤18 ∧
    s35.lo≤1 ∧ s35.delay=0 ∧
    2*w35+0+s35.hi=w36+10*s35.lo+10*0 ∧
    10*s35.lo≤w35+0 ∧ w35+0≤10*s35.lo+9 ∧
    10*0≤w35+s35.hi ∧ w35+s35.hi≤10*0+9 at n35
  have b34:=n34.2.1
  have b36:=n36.2.1
  have choices : k+c=1 ∧ r34.hi=k ∧ r36.hi=1 := by
    have bc : c=0 ∨ c=1 := by omega
    have bk : k=0 ∨ k=1 := by omega
    rcases bc with hc0 | hc1
    · rcases bk with hk0 | hk1
      · exfalso
        have a32 : w32=10 := by omega
        have u33 : w33≤10 := by omega
        have alt34 : w34=9 ∨ w34≤1 := by omega
        have a36 : w36=5+9*r36.hi := by omega
        omega
      · have a32 : w32=6 := by omega
        have l33 : 6≤w33 := by omega
        have one36 : r36.hi=1 := by omega
        have a36 : w36=14 := by omega
        have a35 : w35=7 := by omega
        have one34 : r34.hi=1 := by omega
        exact ⟨by omega,by omega,one36⟩
    · rcases bk with hk0 | hk1
      · have a32 : w32=11 := by omega
        have u33 : w33≤11 := by omega
        have one36 : r36.hi=1 := by omega
        have a36 : w36=15 := by omega
        have a35 : w35=7 := by omega
        have zero34 : r34.hi=0 := by omega
        exact ⟨by omega,by omega,one36⟩
      · exfalso
        have a32 : w32=7 := by omega
        have l33 : 7≤w33 := by omega
        have one36 : r36.hi=1 := by omega
        have a35 : w35=7 := by omega
        have a34 : w34=2+9*r34.hi := by omega
        omega
  rcases choices with ⟨hkc,h34,h36⟩
  have a36 : w36=14+c := by omega
  have a35 : w35=7 := by omega
  have a34 : w34+11*c=13 := by omega
  have a33 : w33=6+5*c := by omega
  have er34 : r34=(⟨k,k,3+2*c⟩ : Port) :=
    lowThirtyPortEq r34 k k (3+2*c) l34 h34 (by omega)
  have er36 : r36=(⟨1,1,5+c⟩ : Port) :=
    lowThirtyPortEq r36 1 1 (5+c) l36 h36 (by omega)
  have es32 : s32=(⟨c,c,9*c⟩ : Port) :=
    lowThirtyPortEq s32 c c (9*c) (by omega) (by omega) (by omega)
  have es33 : s33=(⟨c,1-c,0⟩ : Port) :=
    lowThirtyPortEq s33 c (1-c) 0 (by omega) (by omega) (by omega)
  have es35 : s35=(⟨0,c,0⟩ : Port) :=
    lowThirtyPortEq s35 0 c 0 (by omega) (by omega) (by omega)
  exact ⟨hkc,er34,er36,by omega,a33,a34,a35,a36,es32,es33,
    by omega,by omega,es35,by omega⟩

#check @fourth_middle_bits

theorem b_one_zero_zero_fourth_data
    (B : Branches) (p q r s t : Profile) (x y z v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0) (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0) :
    (q (at80 j ⟨34,by omega⟩)).hi+(p (at80 j ⟨38,by omega⟩)).hi=1 ∧
    (q (at80 j ⟨38,by omega⟩)).hi=(q (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨34,by omega⟩)=(⟨(q (at80 j ⟨34,by omega⟩)).hi,(q (at80 j ⟨34,by omega⟩)).hi,3+2*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    r (at80 j ⟨36,by omega⟩)=(⟨1,1,5+(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    z (at80 j ⟨32,by omega⟩)=6+5*(p (at80 j ⟨38,by omega⟩)).hi ∧
    z (at80 j ⟨33,by omega⟩)=6+5*(p (at80 j ⟨38,by omega⟩)).hi ∧
    z (at80 j ⟨34,by omega⟩)+11*(p (at80 j ⟨38,by omega⟩)).hi=13 ∧
    z (at80 j ⟨35,by omega⟩)=7 ∧
    z (at80 j ⟨36,by omega⟩)=14+(p (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨32,by omega⟩)=(⟨(p (at80 j ⟨38,by omega⟩)).hi,(p (at80 j ⟨38,by omega⟩)).hi,9*(p (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    s (at80 j ⟨33,by omega⟩)=(⟨(p (at80 j ⟨38,by omega⟩)).hi,1-(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) ∧
    (s (at80 j ⟨34,by omega⟩)).lo=1-(p (at80 j ⟨38,by omega⟩)).hi ∧
    (s (at80 j ⟨34,by omega⟩)).delay+(p (at80 j ⟨38,by omega⟩)).hi=3+(s (at80 j ⟨34,by omega⟩)).hi ∧
    s (at80 j ⟨35,by omega⟩)=(⟨0,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) ∧
    (s (at80 j ⟨36,by omega⟩)).lo=1 := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  obtain ⟨eq36,hy33,hy34,hy35,hy36,er32,er33,lr34,dr34,er35,lr36,dr36,hz32⟩ :=
    zero_zero_middle B p q r s x y z hfirst hsecond hthird hfourth hs j h30 h34 h36
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB
  have index39 : (⟨39,by omega⟩ : Fin 80)=(39 : Fin 80) := by
    apply Fin.ext
    change (39 : Nat)=(39 : Fin 80).val
    decide +kernel
  have index40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=(40 : Fin 80).val
    decide +kernel
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using hp44ctor
  have right:=b_one_five_links_right_window B p q r s t x y z v
    hfirst hsecond hthird hfourth hfifth j hB hp44 a b c hp
  have hy39 : y (at80 j ⟨39,by omega⟩)=11 := by
    simpa only [index39] using right.coefficient39
  have er39 : r (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [index39] using right.port39
  have lr40 : (r (at80 j ⟨40,by omega⟩)).lo=0 := by
    simpa only [index40] using right.low40
  have dr40 : (r (at80 j ⟨40,by omega⟩)).delay+(r (at80 j ⟨40,by omega⟩)).hi=
      1+2*(q (at80 j 44)).hi := by
    simpa only [index40] using right.delay40
  have qr37 : readProfile j q 37=q (at80 j ⟨37,by omega⟩) :=
    lowThirtyProfileAt j q ⟨37,by omega⟩
  have qr38 : readProfile j q 38=q (at80 j ⟨38,by omega⟩) :=
    lowThirtyProfileAt j q ⟨38,by omega⟩
  have eq37 : q (at80 j ⟨37,by omega⟩)=(⟨1,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) := by
    simpa only [qr37,hc] using hw.odd37
  have lq38 : (q (at80 j ⟨38,by omega⟩)).lo=(p (at80 j ⟨38,by omega⟩)).hi := by
    simpa only [qr38,hc] using hw.low38
  have dq38 : (q (at80 j ⟨38,by omega⟩)).delay+(p (at80 j ⟨38,by omega⟩)).hi=3+(q (at80 j ⟨38,by omega⟩)).hi := by
    have hd:=hw.delay38
    rw [qr38] at hd
    omega
  have bc:=(hsecond (at80 j ⟨38,by omega⟩)).1.2.1
  have bk:=(hthird (at80 j ⟨34,by omega⟩)).1.2.1
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat)%4=0
    decide +kernel
  have hphase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
    change (33 : Nat)%4=1
    decide +kernel
  have hphase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have hphase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have hphase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have hphase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have hphase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have hphase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have hphase40 : ((⟨40,by omega⟩ : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have g37:=lowThirtyLinkAt _ _ _ hthird j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [hphase37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hthird j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [hphase38] at g38
  rw [eq37] at g37
  rw [hy39] at g38
  obtain ⟨ctBound,dr36',er37,lr38,dr38⟩:=third_right_bits
    (c := (p (at80 j ⟨38,by omega⟩)).hi) (hc := bc) (l38 := lq38) (d38 := dq38)
    (exit36 := dr36) (g37 := g37) (g38 := g38)
    (v36 := (hr (at80 j ⟨36,by omega⟩)).2.1) (vd36 := (hr (at80 j ⟨36,by omega⟩)).2.2.1)
    (v37 := (hr (at80 j ⟨37,by omega⟩)).2.1) (v38 := (hr (at80 j ⟨38,by omega⟩)).2.1)
  have f32:=lowThirtyLinkAt _ _ _ hfourth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [hphase32] at f32
  have f33:=lowThirtyLinkAt _ _ _ hfourth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [hphase33] at f33
  have f34:=lowThirtyLinkAt _ _ _ hfourth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [hphase34] at f34
  have f35:=lowThirtyLinkAt _ _ _ hfourth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [hphase35] at f35
  have f36:=lowThirtyLinkAt _ _ _ hfourth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [hphase36] at f36
  have f37:=lowThirtyLinkAt _ _ _ hfourth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [hphase37] at f37
  have f38:=lowThirtyLinkAt _ _ _ hfourth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [hphase38] at f38
  have f39:=lowThirtyLinkAt _ _ _ hfourth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [hphase39] at f39
  have f40:=lowThirtyLinkAt _ _ _ hfourth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [hphase40] at f40
  have ctOne : (p (at80 j ⟨38,by omega⟩)).hi+(q (at80 j ⟨38,by omega⟩)).hi=1 := by
    by_cases hz : (p (at80 j ⟨38,by omega⟩)).hi+(q (at80 j ⟨38,by omega⟩)).hi=0
    · exfalso
      have zc : (p (at80 j ⟨38,by omega⟩)).hi=0 := by omega
      have zt : (q (at80 j ⟨38,by omega⟩)).hi=0 := by omega
      have d36zero : (r (at80 j ⟨36,by omega⟩)).delay+(r (at80 j ⟨36,by omega⟩)).hi=1 := by
        simpa [zc,zt] using dr36'
      have e37zero : r (at80 j ⟨37,by omega⟩)=(⟨0,1,0⟩ : Port) := by
        simpa [zc,zt] using er37
      have l38zero : (r (at80 j ⟨38,by omega⟩)).lo=0 := by
        simpa only [zt] using lr38
      have d38zero : (r (at80 j ⟨38,by omega⟩)).delay=8+(r (at80 j ⟨38,by omega⟩)).hi := by
        simpa only [zt,Nat.add_zero] using dr38
      have ff37:=f37
      have ff39:=f39
      rw [e37zero] at ff37
      rw [er39] at ff39
      exact zero_right_bits_impossible
        (E := (q (at80 j 44)).hi) (hE := right.carry44_bound)
        (l36 := lr36) (d36 := d36zero) (l38 := l38zero) (d38 := d38zero)
        (l40 := lr40) (d40 := dr40)
        (f36 := f36) (f37 := ff37) (f38 := f38) (f39 := ff39) (f40 := f40)
        (v36 := (hs (at80 j ⟨36,by omega⟩)).2.1) (vd36 := (hs (at80 j ⟨36,by omega⟩)).2.2.1)
        (v37 := (hs (at80 j ⟨37,by omega⟩)).2.1) (v38 := (hs (at80 j ⟨38,by omega⟩)).2.1)
        (v39 := (hs (at80 j ⟨39,by omega⟩)).2.1) (v40 := (hs (at80 j ⟨40,by omega⟩)).2.1)
    · omega
  have dr36sum : (r (at80 j ⟨36,by omega⟩)).delay+(r (at80 j ⟨36,by omega⟩)).hi=6+(p (at80 j ⟨38,by omega⟩)).hi := by omega
  rw [er32] at f32
  rw [er33] at f33
  rw [er35] at f35
  obtain ⟨kc,eqr34,eqr36,hz32',hz33,hz34,hz35,hz36,es32,es33,ls34,ds34,es35,ls36⟩ :=
    fourth_middle_bits
      (k := (q (at80 j ⟨34,by omega⟩)).hi) (c := (p (at80 j ⟨38,by omega⟩)).hi) (hk := bk) (hc := bc)
      (l34 := lr34) (d34 := dr34) (l36 := lr36) (d36 := dr36sum)
      (w32eq := hz32) (f32 := f32) (f33 := f33) (f34 := f34)
      (f35 := f35) (f36 := f36)
      (v32 := (hs (at80 j ⟨32,by omega⟩)).2.1) (vd32 := (hs (at80 j ⟨32,by omega⟩)).2.2.1)
      (v33 := (hs (at80 j ⟨33,by omega⟩)).2.1) (v34 := (hs (at80 j ⟨34,by omega⟩)).2.1)
      (v35 := (hs (at80 j ⟨35,by omega⟩)).2.1) (v36 := (hs (at80 j ⟨36,by omega⟩)).2.1)
  exact ⟨kc,by omega,eqr34,eqr36,hz32',hz33,hz34,hz35,hz36,
    es32,es33,ls34,ds34,es35,ls36⟩

#print axioms b_one_zero_zero_fourth_data
end Rec0Rotation.CompactDonorLow30RightJoin
