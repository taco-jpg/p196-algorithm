import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete

/-! Complete actual phase37--45 words in the phase33 head12 branch.
Every scalar carry below is instantiated by the same word's reverse-tail
scan. The prior complete traces and variable terminal13/14 are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEightSixteenPrefix PhaseThirtyEightFortyPrefix
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelvePreimage
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveFortyFiveHeads

abbrev TwelveLateRows (w a k d qd x f y qy : Nat) : Prop :=
  (w=6 ∧ a=11 ∧ k=0 ∧ d=2 ∧ qd=0 ∧ x=10 ∧ f=0 ∧ y=1 ∧ qy=0) ∨
  (w=7 ∧ a=13 ∧ k=0 ∧ d=6 ∧ qd=0 ∧ x=14 ∧ f=1 ∧ y=10 ∧ qy=1) ∨
  (w=8 ∧ a=15 ∧ k=1 ∧ d=11 ∧ qd=1 ∧ x=10 ∧ f=0 ∧ y=1 ∧ qy=0) ∨
  (w=9 ∧ a=17 ∧ k=1 ∧ d=15 ∧ qd=1 ∧ x=14 ∧ f=1 ∧ y=10 ∧ qy=1)

private theorem late_phase44_backwards
    (y g z h v j : Nat)
    (hz : z=y%10+5+(y+g)/10) (hh : h≤1) (hzh : (z+h)/10=0)
    (hv : v=z%10+(z+h)%10) (hv18 : v≤18) (hj : j≤1)
    (h8 : (v+1)%10+4+(v+j)/10=8) :
    z=6 ∧ h=0 ∧ v=12 ∧ (v+j)/10=1 := by
  have hz5 : 5≤z := by omega
  have hzm : z%10=z := Nat.mod_eq_of_lt (by omega)
  have hzhm : (z+h)%10=z+h := Nat.mod_eq_of_lt (by omega)
  have hvlin : v=2*z+h := by rw [hzm,hzhm] at hv; omega
  have hv10 : 10≤v := by omega
  have hvmod : (v+1)%10=v-9 := by omega
  have hvquot : (v+j)/10=1 := by omega
  have hv12 : v=12 := by rw [hvmod,hvquot] at h8; omega
  exact ⟨by omega,by omega,hv12,hvquot⟩

private theorem late_phase41_fortytwo_pairs
    (x f y g : Nat) (hx18 : x≤18) (hf : f≤1)
    (hxf : (x+f)/10=1)
    (hy : y=(x+1)%10+(x+f)%10) (hy18 : y≤18) (hg : g≤1)
    (h6 : 6=y%10+5+(y+g)/10) :
    (x=10 ∧ f=0 ∧ y=1 ∧ (y+g)/10=0) ∨
      (x=14 ∧ f=1 ∧ y=10 ∧ (y+g)/10=1) := by
  have hycases : y=1 ∨ y=10 := by
    by_cases hylt : y<10
    · have hym : y%10=y := Nat.mod_eq_of_lt hylt
      have hyle1 : y≤1 := by rw [hym] at h6; omega
      have hyq : (y+g)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by rw [hym,hyq] at h6; omega)
    · have hyge : 10≤y := by omega
      have hyq : (y+g)/10=1 := by omega
      have hym : y%10=y-10 := by omega
      exact Or.inr (by rw [hym,hyq] at h6; omega)
  have hx9 : 9≤x := by omega
  have hxne9 : x≠9 := by
    intro hx9eq
    have hf1 : f=1 := by omega
    have hy0 : y=0 := by
      simpa only [hx9eq,hf1,Nat.reduceAdd,Nat.reduceMod] using hy
    rcases hycases with hy1|hy10 <;> omega
  have hx10 : 10≤x := by omega
  have hxm : (x+1)%10=x-9 := by omega
  have hxfm : (x+f)%10=x+f-10 := by omega
  have hylin : y=2*x+f-19 := by rw [hxm,hxfm] at hy; omega
  rcases hycases with hy1|hy10
  · exact Or.inl ⟨by omega,by omega,hy1,by omega⟩
  · exact Or.inr ⟨by omega,by omega,hy10,by omega⟩

private theorem late_phase37_forty_rows
    (w c r a k d e x f y qy : Nat)
    (hw6 : 6≤w) (hw9 : w≤9) (hc : c≤1)
    (hr : r=2*w+c) (hr18 : r≤18) (ha : a=r-1) (hk : k≤1)
    (hd : d=2*a+k-20) (he : e≤1)
    (hx : x=(d+1)%10+7+(d+e)/10)
    (hxy : (x=10 ∧ f=0 ∧ y=1 ∧ qy=0) ∨
      (x=14 ∧ f=1 ∧ y=10 ∧ qy=1)) :
    c=0 ∧ TwelveLateRows w a k d ((d+e)/10) x f y qy := by
  have hr12 : 12≤r := by omega
  have ha11 : 11≤a := by omega
  have ha17 : a≤17 := by omega
  have hd2 : 2≤d := by omega
  have hd15 : d≤15 := by omega
  have hresult :
      c=0 ∧ TwelveLateRows w a k d ((d+e)/10) x f y qy := by
    by_cases hdlt : d<10
    · have hdne9 : d≠9 := by
        intro hd9
        rw [hd9] at hx
        simp only [Nat.reduceAdd,Nat.reduceMod] at hx
        rcases hxy with ⟨hx10,_,_,_⟩|⟨hx14,_,_,_⟩ <;> omega
      have hd8 : d≤8 := by omega
      have hdm : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
      have hdq : (d+e)/10=0 := Nat.div_eq_of_lt (by omega)
      have hxlin : x=d+8 := by rw [hdm,hdq] at hx; omega
      rcases hxy with ⟨hx10,hf0,hy1,hqy0⟩|⟨hx14,hf1,hy10,hqy1⟩
      · exact ⟨by omega,Or.inl
          ⟨by omega,by omega,by omega,by omega,hdq,hx10,hf0,hy1,hqy0⟩⟩
      · exact ⟨by omega,Or.inr (Or.inl
          ⟨by omega,by omega,by omega,by omega,hdq,hx14,hf1,hy10,hqy1⟩)⟩
    · have hd10 : 10≤d := by omega
      have hdm : (d+1)%10=d-9 := by omega
      have hdq : (d+e)/10=1 := by omega
      have hxlin : x=d-1 := by rw [hdm,hdq] at hx; omega
      rcases hxy with ⟨hx10,hf0,hy1,hqy0⟩|⟨hx14,hf1,hy10,hqy1⟩
      · exact ⟨by omega,Or.inr (Or.inr (Or.inl
          ⟨by omega,by omega,by omega,by omega,hdq,hx10,hf0,hy1,hqy0⟩))⟩
      · exact ⟨by omega,Or.inr (Or.inr (Or.inr
          ⟨by omega,by omega,by omega,by omega,hdq,hx14,hf1,hy10,hqy1⟩))⟩
  exact hresult

private theorem late_original_port_coupling
    (w a k d qd x f y qy s e : Nat)
    (he : e≤1) (hs : s=5 ∨ s=6) (hw : w=2*s+e-4)
    (hrows : TwelveLateRows w a k d qd x f y qy) :
    k=s-5 ∧ qd=s-5 ∧ f=e ∧ qy=e := by
  rcases hrows with
    ⟨hwrow,_,hk,_,hqd,_,hf,_,hqy⟩|⟨hwrow,_,hk,_,hqd,_,hf,_,hqy⟩|
    ⟨hwrow,_,hk,_,hqd,_,hf,_,hqy⟩|⟨hwrow,_,hk,_,hqd,_,hf,_,hqy⟩
  all_goals
    rcases hs with hs5|hs6 <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem twelve_late_scalar
    (w c r a k d e x f y g z h v j : Nat)
    (hw6 : 6≤w) (hw9 : w≤9) (hc : c≤1)
    (hr : r=2*w+c) (hr18 : r≤18)
    (ha : a=r-1) (hk : k≤1)
    (hd : d=2*a+k-20) (he : e≤1)
    (hx : x=(d+1)%10+7+(d+e)/10) (hx18 : x≤18)
    (hf : f≤1) (hxf : (x+f)/10=1)
    (hy : y=(x+1)%10+(x+f)%10) (hy18 : y≤18)
    (hg : g≤1) (hz : z=y%10+5+(y+g)/10)
    (hh : h≤1) (hzh : (z+h)/10=0)
    (hv : v=z%10+(z+h)%10) (hv18 : v≤18)
    (hj : j≤1) (h8 : (v+1)%10+4+(v+j)/10=8) :
    c=0 ∧ TwelveLateRows w a k d ((d+e)/10) x f y ((y+g)/10) ∧
      z=6 ∧ h=0 ∧ v=12 ∧ (v+j)/10=1 := by
  have hback := late_phase44_backwards y g z h v j hz hh hzh hv hv18 hj h8
  have hmiddle := late_phase41_fortytwo_pairs x f y g hx18 hf hxf hy hy18 hg
    (hback.1.symm.trans hz)
  have hfront := late_phase37_forty_rows w c r a k d e x f y ((y+g)/10)
    hw6 hw9 hc hr hr18 ha hk hd he hx hmiddle
  exact ⟨hfront.1,hfront.2,hback.1,hback.2.1,hback.2.2.1,hback.2.2.2⟩

private theorem tail_reverse_bound (D : List Nat) (hi : Nat)
    (hD : bounded D) (hi1 : hi≤1) : exitCarry D.tail.reverse hi≤1 := by
  apply exit_bound _ hi hi1
  intro x hx
  exact hD x (List.mem_of_mem_tail (List.mem_reverse.mp hx))

private theorem nonempty_of_length (A B : List Nat)
    (hA : A≠[]) (hlen : B.length=A.length) : B≠[] := by
  intro hz
  have hh : A.length=0 := by simpa only [hz,List.length_nil] using hlen.symm
  exact hA (List.length_eq_zero_iff.mp hh)

private theorem terminal_length (D Z : List Nat) (lo hi t p e : Nat)
    (hmap : List.zipWith (·+·) (digits D lo++[t+exitCarry D lo])
      ((p+exitCarry D.reverse hi)::(digits D.reverse hi).reverse)=Z++[e]) :
    D.length=Z.length := by
  have hh := congrArg List.length hmap
  simp [digits_length] at hh
  omega

private theorem terminal_head (D Z : List Nat) (lo hi t p e : Nat)
    (hD : D≠[]) (hZ : Z≠[])
    (hmap : List.zipWith (·+·) (digits D lo++[t+exitCarry D lo])
      ((p+exitCarry D.reverse hi)::(digits D.reverse hi).reverse)=Z++[e]) :
    Z.headD 0=(D.headD 0+lo)%10+
      (p+(D.headD 0+exitCarry D.tail.reverse hi)/10) := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    cases Z with
    | nil => exact False.elim (hZ rfl)
    | cons z S =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hh.symm

private theorem aligned_head (D Z : List Nat) (lo hi : Nat)
    (hD : D≠[]) (hword : Z=N152CarrySeparation.NeutralRunInverse.aligned D lo hi) :
    Z.headD 0=(D.headD 0+lo)%10+
      (D.headD 0+exitCarry D.tail.reverse hi)%10 := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    rw [hword,aligned_cons]
    rfl

private theorem reverse_head (D : List Nat) (hi : Nat) (hD : D≠[]) :
    exitCarry D.reverse hi=(D.headD 0+exitCarry D.tail.reverse hi)/10 := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    simp only [List.headD_cons,List.tail_cons,List.reverse_cons,exit_append,exitCarry]

private theorem bounded_head (D : List Nat) (hD : bounded D) : D.headD 0≤18 := by
  cases D with
  | nil => simp
  | cons a T => exact hD a List.mem_cons_self

private theorem prefix_head (D Z : List Nat) (lo hi t p : Nat)
    (hD : D≠[])
    (hword : Z=List.zipWith (·+·) (digits D lo++[t+exitCarry D lo])
      ((p+exitCarry D.reverse hi)::(digits D.reverse hi).reverse)) :
    Z.headD 0=(D.headD 0+lo)%10+
      (p+(D.headD 0+exitCarry D.tail.reverse hi)/10) := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    rw [hword]
    simp only [digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.tail_cons,List.reverse_cons,exit_append,exitCarry]

/-- Every row uses the actual heads and reverse ports of the same nine
complete words. The terminal8/10/4/16 boundaries are not discarded. -/
theorem complete_twelve_words_four_rows
    (T R L D A B C E Z : List Nat)
    (hT : bounded T) (hR : bounded R) (hL : bounded L)
    (hD : bounded D) (hA : bounded A) (hB : bounded B)
    (hC : bounded C) (hE : bounded E)
    (hw6 : 6≤T.headD 0) (hw9 : T.headD 0≤9)
    (hTr : exitCarry T.reverse 0=0)
    (hm37 : R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
    (hm38 : L=phase8Prefix R 8)
    (hm39 : D=N152CarrySeparation.NeutralRunInverse.aligned L 0 1)
    (hm40 : phase40Prefix D=A++[10]) (hAr : exitCarry A.reverse 1=1)
    (hm41 : B=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hm42 : phase42Prefix B=C++[4]) (hCr : exitCarry C.reverse 0=0)
    (hm43 : E=N152CarrySeparation.NeutralRunInverse.aligned C 0 0)
    (hm44 : phase44Prefix E=Z++[16]) (hZ8 : Z.headD 0=8) :
    exitCarry T.tail.reverse 0=0 ∧
      TwelveLateRows (T.headD 0) (L.headD 0) (exitCarry L.tail.reverse 1)
        (D.headD 0) (exitCarry D.reverse 1) (A.headD 0)
        (exitCarry A.tail.reverse 1) (B.headD 0) (exitCarry B.reverse 0) ∧
      C.headD 0=6 ∧ exitCarry C.tail.reverse 0=0 ∧
      E.headD 0=12 ∧ exitCarry E.reverse 0=1 := by
  have hTne : T≠[] := by intro hz; simp [hz] at hw6
  have hl37 : R.length=T.length := by
    rw [hm37]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hRne := nonempty_of_length T R hTne hl37
  have hl38 : L.length=R.length+1 := by
    rw [hm38]
    simp [phase8Prefix,digits_length]
  have hLne : L≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hl38
    omega
  have hl39 : D.length=L.length := by
    rw [hm39]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hDne := nonempty_of_length L D hLne hl39
  have hl40 := terminal_length D A 1 1 4 7 10 hm40
  have hAne := nonempty_of_length D A hDne hl40.symm
  have hl41 : B.length=A.length := by
    rw [hm41]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hBne := nonempty_of_length A B hAne hl41
  have hl42 := terminal_length B C 0 0 2 5 4 hm42
  have hCne := nonempty_of_length B C hBne hl42.symm
  have hl43 : E.length=C.length := by
    rw [hm43]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hEne := nonempty_of_length C E hCne hl43
  have hZne : Z≠[] := by intro hz; simp [hz] at hZ8
  have hc := tail_reverse_bound T 0 hT (by decide)
  have hrho := tail_reverse_bound R 0 hR (by decide)
  have hk := tail_reverse_bound L 1 hL (by decide)
  have he := tail_reverse_bound D 1 hD (by decide)
  have hf := tail_reverse_bound A 1 hA (by decide)
  have hg := tail_reverse_bound B 0 hB (by decide)
  have hh := tail_reverse_bound C 0 hC (by decide)
  have hj := tail_reverse_bound E 0 hE (by decide)
  have hTrq : (T.headD 0+exitCarry T.tail.reverse 0)/10=0 := by
    simpa only [reverse_head T 0 hTne] using hTr
  have hwm : T.headD 0%10=T.headD 0 := Nat.mod_eq_of_lt (by omega)
  have hwcm : (T.headD 0+exitCarry T.tail.reverse 0)%10=
      T.headD 0+exitCarry T.tail.reverse 0 := Nat.mod_eq_of_lt (by omega)
  have hr0 := aligned_head T R 0 0 hTne hm37
  simp only [Nat.add_zero] at hr0
  have hr : R.headD 0=2*T.headD 0+exitCarry T.tail.reverse 0 := by
    rw [hwm,hwcm] at hr0
    omega
  have hr18 := bounded_head R hR
  have hr12 : 12≤R.headD 0 := by omega
  have hrm : (R.headD 0+1)%10=R.headD 0-9 := by omega
  have hrq : (R.headD 0+exitCarry R.tail.reverse 0)/10=1 := by omega
  have ha0 := prefix_head R L 1 0 8 7 hRne hm38
  have ha : L.headD 0=R.headD 0-1 := by
    rw [hrm,hrq] at ha0
    omega
  have ha11 : 11≤L.headD 0 := by omega
  have ha17 : L.headD 0≤17 := by omega
  have ham : L.headD 0%10=L.headD 0-10 := by omega
  have hakm : (L.headD 0+exitCarry L.tail.reverse 1)%10=
      L.headD 0+exitCarry L.tail.reverse 1-10 := by omega
  have hd0 := aligned_head L D 0 1 hLne hm39
  simp only [Nat.add_zero] at hd0
  have hd : D.headD 0=2*L.headD 0+exitCarry L.tail.reverse 1-20 := by
    rw [ham,hakm] at hd0
    omega
  have hx0 := terminal_head D A 1 1 4 7 10 hDne hAne hm40
  have hx : A.headD 0=(D.headD 0+1)%10+7+
      (D.headD 0+exitCarry D.tail.reverse 1)/10 := by
    simpa only [Nat.add_assoc] using hx0
  have hy := aligned_head A B 1 1 hAne hm41
  have hz0 := terminal_head B C 0 0 2 5 4 hBne hCne hm42
  have hz : C.headD 0=B.headD 0%10+5+
      (B.headD 0+exitCarry B.tail.reverse 0)/10 := by
    simpa only [Nat.add_zero,Nat.add_assoc] using hz0
  have hv0 := aligned_head C E 0 0 hCne hm43
  have hv : E.headD 0=C.headD 0%10+
      (C.headD 0+exitCarry C.tail.reverse 0)%10 := by
    simpa only [Nat.add_zero] using hv0
  have h8raw := terminal_head E Z 1 0 8 4 16 hEne hZne hm44
  have h8 : (E.headD 0+1)%10+4+
      (E.headD 0+exitCarry E.tail.reverse 0)/10=8 := by
    simpa only [hZ8,Nat.add_assoc] using h8raw.symm
  have hxf : (A.headD 0+exitCarry A.tail.reverse 1)/10=1 := by
    simpa only [reverse_head A 1 hAne] using hAr
  have hzh : (C.headD 0+exitCarry C.tail.reverse 0)/10=0 := by
    simpa only [reverse_head C 0 hCne] using hCr
  have hp := twelve_late_scalar
    (T.headD 0) (exitCarry T.tail.reverse 0) (R.headD 0) (L.headD 0)
    (exitCarry L.tail.reverse 1) (D.headD 0) (exitCarry D.tail.reverse 1)
    (A.headD 0) (exitCarry A.tail.reverse 1) (B.headD 0)
    (exitCarry B.tail.reverse 0) (C.headD 0) (exitCarry C.tail.reverse 0)
    (E.headD 0) (exitCarry E.tail.reverse 0)
    hw6 hw9 hc hr hr18 ha hk hd he hx (bounded_head A hA)
    hf hxf hy (bounded_head B hB) hg hz hh hzh hv (bounded_head E hE) hj h8
  simpa only [reverse_head D 1 hDne,reverse_head B 0 hBne,
    reverse_head E 0 hEne] using hp

abbrev TwelveLateTrace (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 37).tail.tail.reverse 0=0 ∧
    TwelveLateRows ((Q 37).tail.headD 0) ((Q 39).headD 0)
      (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
      (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
      (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
      (exitCarry (Q 42).reverse 0) ∧
    (Q 43).headD 0=6 ∧ exitCarry (Q 43).tail.reverse 0=0 ∧
    (Q 44).headD 0=12 ∧ exitCarry (Q 44).reverse 0=1 ∧
    Q 43=6::(Q 43).tail ∧
    Q 44=12::N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0 ∧
    exitCarry (Q 39).tail.reverse 1=(Q 35).tail.headD 0-5 ∧
    exitCarry (Q 40).reverse 1=(Q 35).tail.headD 0-5 ∧
    exitCarry (Q 41).tail.reverse 1=exitCarry (Q 35).tail.tail.reverse 1 ∧
    exitCarry (Q 42).reverse 0=exitCarry (Q 35).tail.tail.reverse 1

/-- The original upstream preimage and all four complete downstream
predicates remain intact. The new rows refer only to the literal Q words. -/
theorem returning_phase33_twelve_heads_through_fortyfive
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h12 : (Q 33).headD 0=12) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
      FortyOneFortyFiveTrace Q ∧ Phase33TwelvePreimageTrace Q ∧
      TwelveLateTrace Q := by
  have hprior := returning_phase41_fortyfive_complete Q h
  have hkeep := hprior
  have hpre := phase31_trace_phase33_twelve_preimage Q hprior.1 h12
  have hpreKeep := hpre
  obtain ⟨T,h33,hT,hTr,hTf,hsource,hfront⟩ := hpre
  obtain ⟨b,K,u,L0,s,J,V,hTb,hK,hKne,hL0word,hL0,h34,h35,hJ,hJne,
    hsourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,hVr,
    hVnine,hcut34,hcut36,hJK,hVJ⟩ := hsource
  have hs : s=5 ∨ s=6 := by
    rcases hsourceRows with ⟨_,_,_,hs,_⟩|⟨_,_,_,hs,_⟩|⟨_,_,_,hs,_⟩
    · exact Or.inl hs
    · exact Or.inr hs
    · exact Or.inr hs
  have hJrBound := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  obtain ⟨V0,R,L,h37old,hV0,hV0ne,hV0f,hV0r,hRword,hR,h38,hLword,hL,
    h39,hLf,hLr,h40word,h40,hterminalRest⟩ := hprior.2.1
  have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2
  subst V0
  obtain ⟨_,h41,hm40,_,hr41,h40rest⟩ := hprior.2.2.1
  obtain ⟨hedges,U,h42,h43,h44,h45,hf41,hm41,hm42,hf43,hr43,hm43,
    hm44,hm45,h45word,hU,hUne,hUr,h45r,h46word⟩ := hprior.2.2.2
  have h45head : (Q 45).headD 0=8 := by
    simp only [h45word,List.headD_cons]
  have hp := complete_twelve_words_four_rows V R L (Q 40) (Q 41) (Q 42)
    (Q 43) (Q 44) (Q 45) hV hR hL h40 h41 h42 h43 h44
    hVlo hVhi hVr hRword hLword h40word hm40 hr41 hm41 hm42 hr43
    hm43 hm44 h45head
  have hcoupled :
      exitCarry L.tail.reverse 1=s-5 ∧ exitCarry (Q 40).reverse 1=s-5 ∧
      exitCarry (Q 41).tail.reverse 1=exitCarry J.reverse 1 ∧
      exitCarry (Q 42).reverse 0=exitCarry J.reverse 1 := by
    exact late_original_port_coupling
      (V.headD 0) (L.headD 0) (exitCarry L.tail.reverse 1)
      ((Q 40).headD 0) (exitCarry (Q 40).reverse 1)
      ((Q 41).headD 0) (exitCarry (Q 41).tail.reverse 1)
      ((Q 42).headD 0) (exitCarry (Q 42).reverse 0) s (exitCarry J.reverse 1)
      hJrBound hs hVhead hp.2.1
  have h43six : (Q 43).headD 0=6 := hp.2.2.1
  have h43tail : exitCarry (Q 43).tail.reverse 0=0 := hp.2.2.2.1
  have h44twelve : (Q 44).headD 0=12 := hp.2.2.2.2.1
  have h44r : exitCarry (Q 44).reverse 0=1 := hp.2.2.2.2.2
  have h43word : Q 43=6::(Q 43).tail := by
    cases hword : Q 43 with
    | nil =>
      have hbad : (0:Nat)=6 := by
        simpa only [hword,List.headD_nil] using h43six
      omega
    | cons a S =>
      have ha : a=6 := by simpa only [hword,List.headD_cons] using h43six
      simp only [List.tail_cons,ha]
  have h44factor :
      N152CarrySeparation.NeutralRunInverse.aligned (6::(Q 43).tail) 0 0=
        12::N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0 := by
    simpa only [h43tail,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 6 (Q 43).tail 0 0
  have h44word :
      Q 44=12::N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail 0 0 :=
    hm43.trans ((congrArg (fun X => N152CarrySeparation.NeutralRunInverse.aligned X 0 0)
      h43word).trans h44factor)
  have hnew : TwelveLateTrace Q := by
    refine ⟨?_,?_,h43six,h43tail,h44twelve,h44r,h43word,h44word,?_,?_,?_,?_⟩
    · simpa only [h37,List.tail_cons] using hp.1
    · simpa only [h37,List.tail_cons,h39] using hp.2.1
    · simpa only [h39,h35,List.tail_cons,List.headD_cons] using hcoupled.1
    · simpa only [h35,List.tail_cons,List.headD_cons] using hcoupled.2.1
    · simpa only [h35,List.tail_cons] using hcoupled.2.2.1
    · simpa only [h35,List.tail_cons] using hcoupled.2.2.2
  exact ⟨hkeep.1,hkeep.2.1,hkeep.2.2.1,hkeep.2.2.2,hpreKeep,hnew⟩

/-- A compact actual-word outlet for further use with the original
phase36 terminal4 suffix; no new J or S witness is selected here. -/
theorem returning_phase33_twelve_phase37_following_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h12 : (Q 33).headD 0=12) :
    exitCarry (Q 37).tail.tail.reverse 0=0 := by
  exact (returning_phase33_twelve_heads_through_fortyfive Q h h12).2.2.2.2.2.1

#print axioms complete_twelve_words_four_rows
#print axioms returning_phase33_twelve_heads_through_fortyfive
#print axioms returning_phase33_twelve_phase37_following_reverse_zero
end PhaseThirtyThreeTwelveFortyFiveHeads
end UniformCapLeftTailDynamics
