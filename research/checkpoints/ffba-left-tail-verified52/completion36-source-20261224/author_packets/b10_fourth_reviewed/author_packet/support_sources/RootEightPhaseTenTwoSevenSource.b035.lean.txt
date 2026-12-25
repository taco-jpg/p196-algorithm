import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
import Lean.PrivateName

/-! Complete source recovery for the remaining phase13 prefix2,7.
The same words, terminal parameter and exact quotient carries are retained. -/
namespace UniformCapLeftTailDynamics.PhaseTenTwoSevenSource
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "ffba_two7_first10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.first10))

private theorem first10 (r : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::A) z).headD 0=
      r%10+(6+(r+exitCarry A.reverse ((z+1)/10))/10) := by
  exact ffba_two7_first10 r A z

macro "ffba_two7_second10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.second10))

private theorem second10 (r a : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::a::A) z).tail.headD 0=
      (a+r/10)%10+(r+exitCarry (a::A).reverse ((z+1)/10))%10 := by
  exact ffba_two7_second10 r a A z

macro "ffba_two7_phase10_nine_second" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.phase10_nine_second))

private theorem phase10_nine_second
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hh : (phase10Prefix R z).headD 0=9) :
    (phase10Prefix R z).tail.headD 0≤13 ∧
      ((phase10Prefix R z).tail.headD 0=13 →
        (phase10Prefix R z).tail.tail≠[] ∧
        (phase10Prefix R z).tail.tail.headD 0≤9) := by
  exact ffba_two7_phase10_nine_second R z hz hR hh

macro "ffba_two7_first12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.first12))

private theorem first12 (u : Nat) (A : List Nat) :
    (phase12Prefix (u::A)).headD 0=
      u%10+(2+(u+exitCarry A.reverse 0)/10) := by
  exact ffba_two7_first12 u A

macro "ffba_two7_second12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.second12))

private theorem second12 (u r : Nat) (D : List Nat) :
    (phase12Prefix (u::r::D)).tail.headD 0=
      (r+u/10)%10+(u+exitCarry (r::D).reverse 0)%10 := by
  exact ffba_two7_second12 u r D

theorem phase10_two_seven_predecessor
    (R S U V : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hS : bounded S) (hU : bounded U)
    (hSform : S=phase10Prefix R z)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hVform : V=phase12Prefix U)
    (hSr : exitCarry S.reverse 1=1)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=7) :
    ∃ T, bounded T ∧ S=9::13::T ∧ exitCarry T.reverse 1=0 ∧
      T≠[] ∧ T.headD 0≤9 ∧
      U=0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
  have hUa : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 1) := by
    simpa only [hUform] using hU
  have hvh : (phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 1)).headD 0=2 := by
    simpa only [hVform,hUform] using hhead
  obtain ⟨A,hA,hcases⟩ := phase12_head_two_or_six_predecessor
    S hS hSr hUa (Or.inl hvh)
  rcases hcases with ⟨hS9,hAr⟩|⟨hS11,hAr⟩|⟨hS16,hAr⟩
  · have hs9 : (phase10Prefix R z).headD 0=9 := by
      simp only [←hSform,hS9,List.headD_cons]
    have hlimit := phase10_nine_second R z hz hR hs9
    rw [←hSform] at hlimit
    cases A with
    | nil =>
      rw [hVform,hUform,hS9] at hsecond
      simp [N152CarrySeparation.NeutralRunInverse.aligned,
        phase12Prefix,digits,exitCarry] at hsecond
    | cons a T =>
      have ha : a≤18 := hA a List.mem_cons_self
      have ha13bound : a≤13 := by
        simpa only [hS9,List.tail_cons,List.headD_cons] using hlimit.1
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      let c := exitCarry T.reverse 1
      have hc : c≤1 := exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
      have hin : (a+c)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hAr
      let r := (a+1)%10+(a+c)%10
      let D := N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 1
      have hUword : U=0::r::D := by
        simp only [hUform,hS9,aligned_cons,hAr,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv,r,c,D]
      have hr : r≤18 := hU r (by rw [hUword]; simp)
      have hD : bounded D := by
        intro x hx
        apply hU x
        rw [hUword]
        exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem r hx)
      let e := exitCarry D.reverse 0
      have he : e≤1 := exit_bound D.reverse 0 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      let q := exitCarry (r::D).reverse 0
      have hqform : q=(r+e)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry,e]
      have hq : q≤1 := by omega
      have h7 : r%10+q%10=7 := by
        simpa only [hVform,hUword,second12,Nat.reduceDiv,
          Nat.add_zero,Nat.zero_add,q] using hsecond
      have hqm : q%10=q := Nat.mod_eq_of_lt (by omega)
      rw [hqm] at h7
      have hrdef : r=(a+1)%10+(a+c)%10 := rfl
      have ha13 : a=13 := by
        have ha9 : 9≤a := by omega
        by_cases h9 : a=9
        · have hc1 : c=1 := by omega
          have hr0 : r=0 := by
            simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using hrdef
          have hh := h7
          simp only [hr0,Nat.zero_mod,Nat.zero_add] at hh
          omega
        · have ha10 : 10≤a := by omega
          have ham : (a+1)%10=a+1-10 := by omega
          have hacm : (a+c)%10=a+c-10 := by omega
          rw [ham,hacm] at hrdef
          have hr8 : r≤8 := by omega
          have hdiv0 : (r+e)/10=0 := Nat.div_eq_of_lt (by omega)
          have hq0 : q=0 := hqform.trans hdiv0
          have hrm : r%10=r := Nat.mod_eq_of_lt (by omega)
          have hh := h7
          rw [hrm,hq0] at hh
          omega
      have hc0 : c=0 := by omega
      have hSfull : S=9::13::T := by simpa only [ha13] using hS9
      have hs13 : S.tail.headD 0=13 := by
        simp only [hSfull,List.tail_cons,List.headD_cons]
      have htail := hlimit.2 hs13
      have hTne : T≠[] := by
        simpa only [hSfull,List.tail_cons] using htail.1
      have hThead : T.headD 0≤9 := by
        simpa only [hSfull,List.tail_cons] using htail.2
      have hTzero : exitCarry T.reverse 1=0 := hc0
      have hA1 : exitCarry (13::T).reverse 1=1 := by
        simpa only [ha13] using hAr
      have hUfull : U=0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
        simp only [hUform,hSfull,aligned_cons,hA1,hTzero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      exact ⟨T,hT,hSfull,hTzero,hTne,hThead,hUfull⟩

  · let D := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hUword : U=4::D := by
      simp only [hUform,hS11,aligned_cons,hAr,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,D]
    have hD : bounded D := by
      intro x hx
      exact hU x (by rw [hUword]; exact List.mem_cons_of_mem 4 hx)
    have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hh := hhead
    rw [hVform,hUword,first12] at hh
    simp only [Nat.reduceMod] at hh
    omega
  · let D := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hUword : U=13::D := by
      simp only [hUform,hS16,aligned_cons,hAr,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,D]
    have hD : bounded D := by
      intro x hx
      exact hU x (by rw [hUword]; exact List.mem_cons_of_mem 13 hx)
    have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hh := hhead
    rw [hVform,hUword,first12] at hh
    simp only [Nat.reduceMod] at hh
    omega


def zeroShift (A : List Nat) (z : Nat) : List Nat :=
  List.zipWith (·+·)
    (digits A 0++[(z+exitCarry A 0)%10])
    (0::(digits A.reverse ((z+1)/10)).reverse)

private theorem phase10_three_nine_image
    (A : List Nat) (z : Nat)
    (hc : exitCarry A.reverse ((z+1)/10)=1) :
    phase10Prefix (3::9::A) z=9::13::zeroShift A z := by
  have hq : exitCarry (9::A).reverse ((z+1)/10)=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hc,
      Nat.reduceAdd,Nat.reduceDiv]
  have hzero : exitCarry (3::9::A).reverse ((z+1)/10)=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hc,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (3::9::A).reverse ((z+1)/10)).reverse=
      4::0::(digits A.reverse ((z+1)/10)).reverse := by
    have hqappend : exitCarry (A.reverse++[9]) ((z+1)/10)=1 := by
      simpa only [List.reverse_cons] using hq
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      hqappend,hc,Nat.reduceAdd,Nat.reduceMod]
  simp only [phase10Prefix,hhi,hzero,digits,exitCarry,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
    List.cons_append,List.zipWith_cons_cons,zeroShift]

/-- The complete head9/second13 image has a unique first two source
coefficients. Its residual word is retained, including the actual z end. -/
theorem phase10_nine_thirteen_source
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R)
    (hh : (phase10Prefix R z).headD 0=9)
    (hs : (phase10Prefix R z).tail.headD 0=13) :
    ∃ A, bounded A ∧ R=3::9::A ∧
      exitCarry A.reverse ((z+1)/10)=1 ∧
      phase10Prefix R z=9::13::zeroShift A z := by
  have hk : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  cases R with
  | nil =>
    rcases hz with rfl|rfl <;>
      simp [phase10Prefix,digits,exitCarry] at hh
  | cons r C =>
    have hr : r≤18 := hR r List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hR x (List.mem_cons_of_mem r hx)
    have hcC : exitCarry C.reverse ((z+1)/10)≤1 :=
      exit_bound C.reverse ((z+1)/10) hk
        (fun x hx => hC x (List.mem_reverse.mp hx))
    rw [first10] at hh
    have hrc : r=3 ∨ r=12 := by
      by_cases hlow : r<10
      · have hrmod : r%10=r := Nat.mod_eq_of_lt hlow
        have hquot0 : 0≤(r+exitCarry C.reverse ((z+1)/10))/10 := Nat.zero_le _
        have hr3 : r≤3 := by omega
        have hdiv0 : (r+exitCarry C.reverse ((z+1)/10))/10=0 :=
          Nat.div_eq_of_lt (by omega)
        left
        rw [hrmod,hdiv0] at hh
        omega
      · have hhigh : 10≤r := by omega
        have hdiv1 : (r+exitCarry C.reverse ((z+1)/10))/10=1 := by omega
        have hrmod : r%10=r-10 := by omega
        right
        rw [hrmod,hdiv1] at hh
        omega
    cases C with
    | nil =>
      rcases hrc with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp [phase10Prefix,digits,exitCarry] at hs
    | cons b A =>
      have hb : b≤18 := hC b List.mem_cons_self
      have hA : bounded A := by
        intro x hx
        exact hC x (List.mem_cons_of_mem b hx)
      let c := exitCarry A.reverse ((z+1)/10)
      have hc : c≤1 := exit_bound A.reverse ((z+1)/10) hk
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hq : (b+c)/10≤1 := by omega
      have hqform : exitCarry (b::A).reverse ((z+1)/10)=(b+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      rcases hrc with rfl|rfl
      · have hm : (3+(b+c)/10)%10=3+(b+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        have hsecond : b%10+3+(b+c)/10=13 := by
          simp only [second10,hqform,Nat.reduceDiv,Nat.add_zero,hm] at hs
          omega
        have hrem := Nat.mod_lt b (by decide : 0<10)
        have hb9 : b=9 := by
          have hquot0 : 0≤(b+c)/10 := Nat.zero_le _
          have hquot1 : (b+c)/10≤1 := by omega
          have hbdiv0 : 0≤b/10 := Nat.zero_le _
          have hbdiv1 : b/10≤1 := by omega
          have hbmod9 : b%10=9 := by omega
          omega
        have hc1 : c=1 := by omega
        subst b
        exact ⟨A,hA,rfl,hc1,phase10_three_nine_image A z hc1⟩
      · have hm : (12+(b+c)/10)%10=2+(b+c)/10 := by omega
        have hsecond : (b+1)%10+2+(b+c)/10=13 := by
          simp only [second10,hqform,Nat.reduceDiv,hm] at hs
          omega
        have hrem := Nat.mod_lt (b+1) (by decide : 0<10)
        omega

/-- The remaining two-seven branch retains both complete predecessor
words and their actual opposite-direction carry exits. -/
theorem phase10_two_seven_complete_source
    (R S U V : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hS : bounded S) (hU : bounded U)
    (hSform : S=phase10Prefix R z)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hVform : V=phase12Prefix U)
    (hSr : exitCarry S.reverse 1=1)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=7) :
    ∃ A T, bounded A ∧ R=3::9::A ∧
      exitCarry A.reverse ((z+1)/10)=1 ∧
      bounded T ∧ T≠[] ∧ T.headD 0≤9 ∧
      exitCarry T.reverse 1=0 ∧ T=zeroShift A z ∧
      S=9::13::T ∧
      U=0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
  obtain ⟨T,hT,hSfull,hTr,hTne,hThead,hUfull⟩ :=
    phase10_two_seven_predecessor R S U V z hz hR hS hU
      hSform hUform hVform hSr hhead hsecond
  have hh : (phase10Prefix R z).headD 0=9 := by
    simp only [←hSform,hSfull,List.headD_cons]
  have hs : (phase10Prefix R z).tail.headD 0=13 := by
    simp only [←hSform,hSfull,List.tail_cons,List.headD_cons]
  obtain ⟨A,hA,hRfull,hAr,hfront⟩ :=
    phase10_nine_thirteen_source R z hz hR hh hs
  have hwords : 9::13::T=9::13::zeroShift A z :=
    hSfull.symm.trans (hSform.trans hfront)
  have hTimage : T=zeroShift A z := by
    have ht := congrArg (fun L : List Nat => L.tail.tail) hwords
    simpa only [List.tail_cons] using ht
  exact ⟨A,T,hA,hRfull,hAr,hT,hTne,hThead,hTr,hTimage,hSfull,hUfull⟩

#print axioms phase10_two_seven_predecessor
#print axioms phase10_nine_thirteen_source
#print axioms phase10_two_seven_complete_source
end UniformCapLeftTailDynamics.PhaseTenTwoSevenSource
