import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwoThirdPhysical

/-! The remaining phase13 head2/second4 branch retains its complete
phase11 prefix and four actual third-cell states. The phase10 terminal,
the empty prefix, and the same phase15 witness are preserved. -/
namespace UniformCapLeftTailDynamics.PhaseTenTwoFourPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

private theorem phase10_nine_second_bound
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hh : (phase10Prefix R z).headD 0=9) :
    (phase10Prefix R z).tail.headD 0≤13 := by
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
      by_cases hlow : r<10
      · have hrmod : r%10=r := Nat.mod_eq_of_lt hlow
        have hquot0 : 0≤(r+exitCarry B.reverse ((z+1)/10))/10 := Nat.zero_le _
        have hr3 : r≤3 := by omega
        have hdiv0 : (r+exitCarry B.reverse ((z+1)/10))/10=0 :=
          Nat.div_eq_of_lt (by omega)
        left
        rw [hrmod,hdiv0] at hfirst
        omega
      · have hhigh : 10≤r := by omega
        have hdiv1 : (r+exitCarry B.reverse ((z+1)/10))/10=1 := by omega
        have hrmod : r%10=r-10 := by omega
        right
        rw [hrmod,hdiv1] at hfirst
        omega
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
        omega
      · have hm : (12+(a+c)/10)%10=2+(a+c)/10 := by omega
        have hs : (phase10Prefix (12::a::A) z).tail.headD 0=
            (a+1)%10+2+(a+c)/10 := by
          simp only [second10,hqform,Nat.reduceDiv,hm]
          omega
        have hrem := Nat.mod_lt (a+1) (by decide : 0<10)
        omega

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

private theorem second_four_controls (a c r e q : Nat)
    (ha : a≤13) (hc : c≤1) (hr : r≤18) (he : e≤1) (hqbit : q≤1)
    (hin : (a+c)/10=1)
    (hrform : r=(a+1)%10+(a+c)%10)
    (hqform : q=(r+e)/10) (hout : r%10+q=4) :
    a=11 ∧ c=1 := by
  have ha9 : 9≤a := by omega
  by_cases heq9 : a=9
  · have hc1 : c=1 := by omega
    have hr0 : r=0 := by
      simpa only [heq9,hc1,Nat.reduceAdd,Nat.reduceMod] using hrform
    have hq0 : q=0 := by omega
    omega
  · have ha10 : 10≤a := by omega
    have hm1 : (a+1)%10+10=a+1 := by omega
    have hm2 : (a+c)%10+10=a+c := by omega
    have hlinear : r+19=2*a+c := by omega
    have hr8 : r≤8 := by omega
    have hq0 : q=0 := by omega
    have hmr : r%10=r := Nat.mod_eq_of_lt (by omega)
    rw [hmr,hq0] at hout
    omega

/-- The complete earlier map fixes the phase11 prefix9,11 and a
lower bound on the actual third output. The empty residual word is kept
as its explicit third-cell6 boundary. -/
theorem phase10_twelve_two_four_predecessor
    (R S U V : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hS : bounded S) (hU : bounded U) (hV : bounded V)
    (hSform : S=phase10Prefix R z)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hVform : V=phase12Prefix U)
    (hSr : exitCarry S.reverse 1=1)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=4) :
    ∃ T, bounded T ∧ S=9::11::T ∧ exitCarry T.reverse 1=1 ∧
      U=0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 ∧
      4≤V.tail.tail.headD 0 ∧ (T=[] → V.tail.tail.headD 0=6) := by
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
    have hlimit := phase10_nine_second_bound R z hz hR hs9
    rw [←hSform] at hlimit
    cases A with
    | nil =>
      rw [hVform,hUform,hS9] at hsecond
      simp [N152CarrySeparation.NeutralRunInverse.aligned,
        phase12Prefix,digits,exitCarry] at hsecond
    | cons a T =>
      have ha13 : a≤13 := by
        simpa only [hS9,List.tail_cons,List.headD_cons] using hlimit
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
      have h4 : r%10+q%10=4 := by
        simpa only [hVform,hUword,second12,Nat.reduceDiv,
          Nat.add_zero,Nat.zero_add,q] using hsecond
      have hqm : q%10=q := Nat.mod_eq_of_lt (by omega)
      rw [hqm] at h4
      have hrdef : r=(a+1)%10+(a+c)%10 := rfl
      obtain ⟨ha11,hc1⟩ := second_four_controls a c r e q
        ha13 hc hr he hq hin hrdef hqform h4
      have hST : S=9::11::T := by simpa only [ha11] using hS9
      have hT1 : exitCarry T.reverse 1=1 := hc1
      let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
      have hUfull : U=0::4::W := by
        simp only [hUform,hST,aligned_cons,hT1,List.reverse_cons,
          exit_append,exitCarry,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,W]
      have hW : bounded W := by
        intro x hx
        apply hU x
        rw [hUfull]
        exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hx)
      have hthird : 4≤V.tail.tail.headD 0 := by
        cases hWcase : W with
        | nil =>
          simp [hVform,hUfull,hWcase,phase12Prefix,digits,exitCarry]
        | cons w K =>
          have hword : bounded (w::K) := by
            simpa only [hWcase] using hW
          have he0 : exitCarry (w::K).reverse 0≤1 :=
            exit_bound (w::K).reverse 0 (by decide)
              (fun x hx => hword x (List.mem_reverse.mp hx))
          have hmod : (4+exitCarry (w::K).reverse 0)%10=
              4+exitCarry (w::K).reverse 0 :=
            Nat.mod_eq_of_lt (by omega)
          have hthirdform : V.tail.tail.headD 0=
              w%10+4+exitCarry (w::K).reverse 0 := by
            rw [hVform,hUfull,hWcase,third12]
            simp only [Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hmod]
            omega
          omega
      refine ⟨T,hT,hST,hT1,hUfull,hthird,?_⟩
      intro hnil
      have hWnil : W=[] := by
        simp [W,hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits]
      simp [hVform,hUfull,hWnil,phase12Prefix,digits,exitCarry]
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

#print axioms phase10_twelve_two_four_predecessor
end UniformCapLeftTailDynamics.PhaseTenTwoFourPrefix

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadTwelveSecond PhaseFourteenHeadTwoThird
open PhaseFifteenTwelveOneSecond PhaseTenTwoFourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev HeadTwoFourThirdState (x c r q b : Nat) : Prop :=
  (x=5 ∧ c=0 ∧ r=10 ∧ q=1 ∧ b=9) ∨
  (x=5 ∧ c=1 ∧ r=11 ∧ q=1 ∧ b=10) ∨
  (x=7 ∧ c=1 ∧ r=15 ∧ q=1 ∧ b=14) ∨
  (x=8 ∧ c=0 ∧ r=16 ∧ q=1 ∧ b=15)

private theorem retain_four (v x c r q b : Nat)
    (hv : v=4) (hx : 4≤x) (h : HeadTwoThirdState v x c r q b) :
    HeadTwoFourThirdState x c r q b := by
  rcases h with ⟨_,hs⟩|⟨hv8,_,_,_⟩
  · rcases hs with h0|h1|h30|h31|h50|h51|h7|h8
    · rcases h0 with ⟨h0,_,_,_,_⟩
      omega
    · rcases h1 with ⟨h1,_,_,_,_⟩
      omega
    · rcases h30 with ⟨h3,_,_,_,_⟩
      omega
    · rcases h31 with ⟨h3,_,_,_,_⟩
      omega
    · exact Or.inl h50
    · exact Or.inr (Or.inl h51)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact Or.inr (Or.inr (Or.inr h8))
  · omega

/-- Keep the original phase15 witness and every prior paired state.
The phase11 residual is nonempty, and exactly four necessary third-cell
rows survive in the head2/second4 branch. No realization is asserted. -/
theorem returning_phase10_twelve_one_head_two_four_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hhead13 : (Q 13).headD 0=2) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseFifteenHeadTwelveSecond Q V ∧
      PhaseFifteenHeadTwoThirdTrace Q B ∧
      (Q 13).tail.headD 0=4 ∧
      ∃ T, bounded T ∧ T≠[] ∧ exitCarry T.reverse 1=1 ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) := by
  obtain ⟨_,hearly,hsecond4⟩ := returning_phase10_head_twelve_two_second_four
    Q h R z hz hrow10 V B hrow13 hrow14 htrace hB12 hhead13
  obtain ⟨_,_,hthird⟩ := returning_phase15_twelve_one_head_two_third
    Q h V B hrow13 hrow14 htrace hB12 hearly hlater hhead13
  obtain ⟨hR,h11,hS,hSf,hSr,h12,hU,h13,hV,hVf,hVr,h14,hends,hSne,hSEnds⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  let S := phase10Prefix R z
  let U := N152CarrySeparation.NeutralRunInverse.aligned S 1 1
  have hVform : V=phase12Prefix U := hrow13.symm.trans h13
  have hVbound : bounded V := by
    simpa only [hVform,U,S] using hV
  have hvhead : V.headD 0=2 := by
    simpa only [hrow13] using hhead13
  have hvsecond : V.tail.headD 0=4 := by
    simpa only [hrow13] using hsecond4
  obtain ⟨T,hT,hST,hT1,hUT,hmin,hboundary⟩ :=
    phase10_twelve_two_four_predecessor R S U V z hz
      hR hS hU hVbound rfl rfl hVform hSr hvhead hvsecond
  have hminQ : 4≤(Q 13).tail.tail.headD 0 := by
    simpa only [hrow13] using hmin
  have hstates := retain_four
    ((Q 13).tail.headD 0) ((Q 13).tail.tail.headD 0)
    (exitCarry (Q 13).tail.tail.tail.reverse 0)
    ((Q 14).tail.tail.headD 0) (exitCarry (Q 14).tail.tail.reverse 0)
    (B.tail.headD 0) hsecond4 hminQ hthird
  have hTne : T≠[] := by
    intro hnil
    have hx6 : (Q 13).tail.tail.headD 0=6 := by
      simpa only [hrow13] using hboundary hnil
    rcases hstates with ⟨hx,_,_,_,_⟩|⟨hx,_,_,_,_⟩|
      ⟨hx,_,_,_,_⟩|⟨hx,_,_,_,_⟩ <;> omega
  change phase10Prefix R z=9::11::T at hST
  change N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1=
    0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 at hUT
  have hrow11 : Q 11=(9::11::T)++[10] := by
    simpa only [hST] using h11
  have hrow12 : Q 12=
      (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] := by
    simpa only [hUT] using h12
  exact ⟨htrace,hlater,hearly,hthird,hsecond4,T,hT,hTne,hT1,
    hrow11,hrow12,hstates⟩

#print axioms returning_phase10_twelve_one_head_two_four_prefix
end UniformCapLeftTailDynamics
