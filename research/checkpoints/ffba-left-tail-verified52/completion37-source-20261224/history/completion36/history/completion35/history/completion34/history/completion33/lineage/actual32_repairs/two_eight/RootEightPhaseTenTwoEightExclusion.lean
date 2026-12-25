import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEnds

/-! The phase13 head2/second8 branch is incompatible with its actual
reverse tail guard when the same word comes from the phase10 map.
The phase10 terminal parameter and every empty/singleton case remain. -/
namespace UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem tail_bound (L : List Nat) (hL : bounded L) :
    bounded L.tail := by
  cases L with
  | nil => exact hL
  | cons a T =>
    intro x hx
    exact hL x (List.mem_cons_of_mem a hx)

private theorem head_eight_reverse_zero
    (L : List Nat) (hL : bounded L) (hh : L.headD 0=8) :
    exitCarry L.reverse 0=0 := by
  cases L with
  | nil => simp at hh
  | cons a T =>
    have ha : a=8 := by simpa only [List.headD_cons] using hh
    subst a
    have hT : bounded T := by
      intro x hx
      exact hL x (List.mem_cons_of_mem 8 hx)
    have hc : exitCarry T.reverse 0≤1 :=
      exit_bound T.reverse 0 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hz : (8+exitCarry T.reverse 0)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry] using hz

private theorem first10 (r : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::A) z).headD 0=
      r%10+(6+(r+exitCarry A.reverse ((z+1)/10))/10) := by
  simp only [phase10Prefix,digits,List.cons_append,List.zipWith_cons_cons,
    List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero]

private theorem second10 (r a : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::a::A) z).tail.headD 0=
      (a+r/10)%10+(r+exitCarry (a::A).reverse ((z+1)/10))%10 := by
  have hhi : (digits (r::a::A).reverse ((z+1)/10)).reverse=
      (r+exitCarry (a::A).reverse ((z+1)/10))%10::
        (digits (a::A).reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase10Prefix,hhi,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem three_nine_tail (A : List Nat) (z : Nat)
    (hc : exitCarry A.reverse ((z+1)/10)=1) :
    (phase10Prefix (3::9::A) z).tail.tail≠[] ∧
      (phase10Prefix (3::9::A) z).tail.tail.headD 0≤9 := by
  let F := List.zipWith (·+·)
    (digits A 0++[(z+exitCarry A 0)%10])
    (0::(digits A.reverse ((z+1)/10)).reverse)
  have hq : exitCarry (9::A).reverse ((z+1)/10)=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hc,
      Nat.reduceAdd,Nat.reduceDiv]
  have hzero : exitCarry (3::9::A).reverse ((z+1)/10)=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hc,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (3::9::A).reverse ((z+1)/10)).reverse=
      4::0::(digits A.reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      exit_append,exitCarry,hq,hc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hfront : phase10Prefix (3::9::A) z=9::13::F := by
    simp only [phase10Prefix,hhi,hzero,digits,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,F]
  have hFne : F≠[] := by
    cases A with
    | nil => simp [F,digits,exitCarry]
    | cons a T => simp [F,digits]
  have hFhead : F.headD 0≤9 := by
    cases A with
    | nil =>
      have hm := Nat.mod_lt z (by decide : 0<10)
      simpa only [F,digits,exitCarry,List.nil_append,
        List.reverse_nil,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.add_zero] using (show z%10≤9 by omega)
    | cons a T =>
      have hm := Nat.mod_lt a (by decide : 0<10)
      simpa only [F,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero] using (show a%10≤9 by omega)
  simpa only [hfront,List.tail_cons] using And.intro hFne hFhead

private theorem phase10_nine_second
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hh : (phase10Prefix R z).headD 0=9) :
    (phase10Prefix R z).tail.headD 0≤13 ∧
      ((phase10Prefix R z).tail.headD 0=13 →
        (phase10Prefix R z).tail.tail≠[] ∧
        (phase10Prefix R z).tail.tail.headD 0≤9) := by
  have hk : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  cases R with
  | nil =>
    rcases hz with rfl|rfl <;>
      simp [phase10Prefix,digits,exitCarry] at hh
  | cons r B =>
    have hr : r≤18 := hR r List.mem_cons_self
    have hB : bounded B := by
      intro x hx
      exact hR x (List.mem_cons_of_mem r hx)
    have hb : exitCarry B.reverse ((z+1)/10)≤1 :=
      exit_bound B.reverse ((z+1)/10) hk
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hfirst := hh
    rw [first10] at hfirst
    have hrCases : r=3 ∨ r=12 := by
      by_cases hrlt : r<10
      · have hm : r%10=r := Nat.mod_eq_of_lt hrlt
        rw [hm] at hfirst
        have hr3 : r≤3 := by omega
        have hq0 : (r+exitCarry B.reverse ((z+1)/10))/10=0 :=
          Nat.div_eq_of_lt (by omega)
        rw [hq0] at hfirst
        exact Or.inl (by omega)
      · have hm : r%10=r-10 := by omega
        have hq1 : (r+exitCarry B.reverse ((z+1)/10))/10=1 := by omega
        rw [hm,hq1] at hfirst
        exact Or.inr (by omega)
    cases B with
    | nil =>
      rcases hrCases with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp [phase10Prefix,digits,exitCarry]
    | cons a A =>
      have ha : a≤18 := hB a List.mem_cons_self
      have hA : bounded A := by
        intro x hx
        exact hB x (List.mem_cons_of_mem a hx)
      let c := exitCarry A.reverse ((z+1)/10)
      have hc : c≤1 := exit_bound A.reverse ((z+1)/10) hk
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hq : (a+c)/10≤1 := by omega
      have hqform : exitCarry (a::A).reverse ((z+1)/10)=(a+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      rcases hrCases with rfl|rfl
      · have hm : (3+(a+c)/10)%10=3+(a+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        have hs : (phase10Prefix (3::a::A) z).tail.headD 0=
            a%10+3+(a+c)/10 := by
          simp only [second10,hqform,Nat.reduceDiv,Nat.add_zero,hm]
          omega
        have hrem := Nat.mod_lt a (by decide : 0<10)
        refine ⟨by omega,?_⟩
        intro h13
        rw [hs] at h13
        have ha9 : a=9 := by
          have hmod9 : a%10=9 := by omega
          by_cases halt : a<10
          · simpa only [Nat.mod_eq_of_lt halt] using hmod9
          · have ham : a%10=a-10 := by omega
            rw [ham] at hmod9
            omega
        have hc1 : c=1 := by
          rw [ha9] at h13
          simp only [Nat.reduceMod,Nat.reduceAdd] at h13
          omega
        subst a
        exact three_nine_tail A z hc1
      · have hm : (12+(a+c)/10)%10=2+(a+c)/10 := by omega
        have hs : (phase10Prefix (12::a::A) z).tail.headD 0=
            (a+1)%10+2+(a+c)/10 := by
          simp only [second10,hqform,Nat.reduceDiv,hm]
          omega
        have hrem := Nat.mod_lt (a+1) (by decide : 0<10)
        exact ⟨by omega,by intro h13; omega⟩

private theorem first12 (u : Nat) (A : List Nat) :
    (phase12Prefix (u::A)).headD 0=
      u%10+(2+(u+exitCarry A.reverse 0)/10) := by
  simp only [phase12Prefix,digits,List.cons_append,
    List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
    exit_append,exitCarry,Nat.add_zero]

private theorem second12 (u r : Nat) (D : List Nat) :
    (phase12Prefix (u::r::D)).tail.headD 0=
      (r+u/10)%10+(u+exitCarry (r::D).reverse 0)%10 := by
  have hhi : (digits (u::r::D).reverse 0).reverse=
      (u+exitCarry (r::D).reverse 0)%10::
        (digits (r::D).reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
  simp only [phase12Prefix,hhi,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem third12 (u r w : Nat) (D : List Nat) :
    (phase12Prefix (u::r::w::D)).tail.tail.headD 0=
      (w+(r+u/10)/10)%10+(r+exitCarry (w::D).reverse 0)%10 := by
  have hhi : (digits (u::r::w::D).reverse 0).reverse=
      (u+exitCarry (r::w::D).reverse 0)%10::
        (r+exitCarry (w::D).reverse 0)%10::
          (digits (w::D).reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
  simp only [phase12Prefix,hhi,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem second_eight_controls (a c r e q : Nat)
    (ha : a≤13) (hc : c≤1) (hr : r≤18) (he : e≤1) (hqbit : q≤1)
    (hin : (a+c)/10=1)
    (hrform : r=(a+1)%10+(a+c)%10)
    (hqform : q=(r+e)/10) (hout : r%10+q=8) :
    a=13 ∧ c=1 := by
  have has : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  have hcs : c=0 ∨ c=1 := by omega
  have hes : e=0 ∨ e=1 := by omega
  rcases has with rfl|rfl|rfl|rfl|rfl <;>
    rcases hcs with rfl|rfl <;>
    first
    | exact ⟨rfl,rfl⟩
    | rcases hes with rfl|rfl <;>
        simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;> omega

/-- The SAME phase10/11/12 words cannot have the head2/second8 output
and its actual reverse-drop2 inlet0 outlet1 at once. -/
theorem phase10_twelve_two_eight_rejected
    (R S U V : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hS : bounded S) (hU : bounded U) (hV : bounded V)
    (hSform : S=phase10Prefix R z)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hVform : V=phase12Prefix U)
    (hSr : exitCarry S.reverse 1=1)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=8)
    (hguard : exitCarry V.tail.tail.reverse 0=1) : False := by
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
      have h8 : r%10+q%10=8 := by
        simpa only [hVform,hUword,second12,Nat.reduceDiv,
          Nat.add_zero,Nat.zero_add,q] using hsecond
      have hqm : q%10=q := Nat.mod_eq_of_lt (by omega)
      rw [hqm] at h8
      have hrdef : r=(a+1)%10+(a+c)%10 := rfl
      obtain ⟨ha13,hc1⟩ := second_eight_controls a c r e q
        ha13bound hc hr he hq hin hrdef hqform h8
      have hs13 : S.tail.headD 0=13 := by
        simp only [hS9,List.tail_cons,List.headD_cons,ha13]
      have htdata := hlimit.2 hs13
      have hTne : T≠[] := by
        simpa only [hS9,List.tail_cons] using htdata.1
      have hThead : T.headD 0≤9 := by
        simpa only [hS9,List.tail_cons] using htdata.2
      cases T with
      | nil => exact hTne rfl
      | cons t Y =>
        have hY : bounded Y := by
          intro x hx
          exact hT x (List.mem_cons_of_mem t hx)
        let d := exitCarry Y.reverse 1
        have hd : d≤1 := exit_bound Y.reverse 1 (by decide)
          (fun x hx => hY x (List.mem_reverse.mp hx))
        have hout : (t+d)/10=1 := by
          simpa only [c,List.reverse_cons,exit_append,exitCarry,d] using hc1
        have ht : t≤9 := by simpa only [List.headD_cons] using hThead
        have ht9 : t=9 := by omega
        have hd1 : d=1 := by omega
        have hY1 : exitCarry Y.reverse 1=1 := hd1
        have hT1 : exitCarry (9::Y).reverse 1=1 := by
          simpa only [c,ht9] using hc1
        have hA1 : exitCarry (13::9::Y).reverse 1=1 := by
          simpa only [ha13,ht9] using hAr
        let W := N152CarrySeparation.NeutralRunInverse.aligned Y 1 1
        have hUfull : U=0::8::0::W := by
          simp only [hUform,hS9,ha13,ht9,aligned_cons,hA1,hT1,hY1,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,W]
        have hW : bounded W := by
          intro x hx
          apply hU x
          rw [hUfull]
          exact List.mem_cons_of_mem 0
            (List.mem_cons_of_mem 8 (List.mem_cons_of_mem 0 hx))
        have hw : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
        have hzero : exitCarry (0::W).reverse 0=0 := by
          have hz : exitCarry W.reverse 0/10=0 :=
            Nat.div_eq_of_lt (by omega)
          simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add] using hz
        have hv8 : V.tail.tail.headD 0=8 := by
          simp only [hVform,hUfull,third12,hzero,Nat.reduceDiv,
            Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
        have hx0 := head_eight_reverse_zero V.tail.tail
          (tail_bound V.tail (tail_bound V hV)) hv8
        omega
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

#print axioms phase10_twelve_two_eight_rejected
end UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion
