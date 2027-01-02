import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater

/-! The surviving phase33 head12 keeps the same phase34--37 words.
Actual reverse outlets and both terminal10/4 equations force three source rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyTwoPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveSources

def phase34AfterFive (R : List Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[4+exitCarry R 0])
    ((5+exitCarry R.reverse 1)::(digits R.reverse 1).reverse)

def phase36AfterFourteen (M : List Nat) : List Nat :=
  List.zipWith (·+·) (digits M 1++[2+exitCarry M 1])
    (((14+exitCarry M.reverse 0)%10)::(digits M.reverse 0).reverse)

abbrev SourceRows (b c u s q : Nat) : Prop :=
  (b=9 ∧ c=1 ∧ u=0 ∧ s=5 ∧ q=0) ∨
  (b=10 ∧ c=0 ∧ u=1 ∧ s=6 ∧ q=0) ∨
  (b=14 ∧ c=1 ∧ u=10 ∧ s=6 ∧ q=1)

private theorem phase34_five_factor (R : List Nat) (hR : bounded R) :
    phase34Prefix (5::R)=7::phase34AfterFive R := by
  have hq : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hdiv : (5+exitCarry R.reverse 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hmod : (5+exitCarry R.reverse 1)%10=5+exitCarry R.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hr : exitCarry (5::R).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 5 R 1
  unfold phase34Prefix
  rw [hr,hhi]
  simp only [digits,exitCarry,hmod,phase34AfterFive,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    List.cons_append,List.zipWith_cons_cons]

private theorem phase36_fourteen_factor (M : List Nat) (hM : bounded M) :
    phase18Prefix (14::M)=8::phase36AfterFourteen M := by
  have hq : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hdiv : (14+exitCarry M.reverse 0)/10=1 := by omega
  have hr : exitCarry (14::M).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 14 M 0
  unfold phase18Prefix
  rw [hr,hhi]
  simp only [digits,exitCarry,phase36AfterFourteen,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    List.cons_append,List.zipWith_cons_cons]

private theorem scalar_twelve_sources
    (b c u r q s : Nat) (hb : b≤18) (hc : c≤1) (hr : r≤1)
    (hbc : (b+c)/10=1)
    (hu : u=(b+1)%10+(b+c)%10) (hu18 : u≤18)
    (hq : q=(u+r)/10) (hs : s=u%10+5+q)
    (hs56 : s=5 ∨ s=6) : SourceRows b c u s q := by
  have hb9 : 9≤b := by omega
  by_cases h9 : b=9
  · have hc1 : c=1 := by omega
    have hu0 : u=0 := by
      simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using hu
    have hq0 : q=0 := by omega
    have hs5 : s=5 := by
      rw [hu0,hq0] at hs
      simpa only [Nat.reduceMod,Nat.reduceAdd] using hs
    exact Or.inl ⟨h9,hc1,hu0,hs5,hq0⟩
  · have hb10 : 10≤b := by omega
    have hm0 : (b+1)%10=b-9 := by omega
    have hm1 : (b+c)%10=b+c-10 := by omega
    have hlin : u=2*b+c-19 := by
      rw [hm0,hm1] at hu
      omega
    have hu1 : 1≤u := by omega
    by_cases hsmall : u<10
    · have hm : u%10=u := Nat.mod_eq_of_lt hsmall
      rw [hm] at hs
      have huEq : u=1 := by rcases hs56 with hs5|hs6 <;> omega
      have hbEq : b=10 := by omega
      have hcEq : c=0 := by omega
      have hqEq : q=0 := by omega
      have hsEq : s=6 := by omega
      exact Or.inr (Or.inl ⟨hbEq,hcEq,huEq,hsEq,hqEq⟩)
    · have hm : u%10=u-10 := by omega
      have hqEq : q=1 := by omega
      rw [hm,hqEq] at hs
      have huEq : u=10 := by rcases hs56 with hs5|hs6 <;> omega
      have hbEq : b=14 := by omega
      have hcEq : c=1 := by omega
      have hsEq : s=6 := by omega
      exact Or.inr (Or.inr ⟨hbEq,hcEq,huEq,hsEq,hqEq⟩)

abbrev TwelveSuffixSources (T D E U Z : List Nat) : Prop :=
  ∃ b K u L s J V,
    T=b::K ∧ bounded K ∧ K≠[] ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned K ((b+1)/10) 1 ∧
    bounded L ∧ D=5::u::L ∧ E=7::s::J ∧ bounded J ∧ J≠[] ∧
    SourceRows b (exitCarry K.reverse 1) u s (exitCarry (u::L).reverse 1) ∧
    exitCarry K 1=1 ∧ exitCarry J 0=1 ∧
    U=14::(2*s+exitCarry J.reverse 1)::
      N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    Z=8::V ∧ bounded V ∧ V≠[] ∧ V.tail≠[] ∧
    V.headD 0=2*s+exitCarry J.reverse 1-4 ∧
    6≤V.headD 0 ∧ V.headD 0≤9 ∧ exitCarry V.reverse 0=0 ∧
    (V.headD 0=9 → exitCarry V.tail.reverse 0=0) ∧
    phase34AfterFive (u::L)=(s::J)++[10] ∧
    phase36AfterFourteen
      (N152CarrySeparation.NeutralRunInverse.aligned (s::J) 0 1)=V++[4] ∧
    J.length=K.length ∧ V.tail.length=J.length

/-- Both complete maps use the actual suffixes. The phase36 reverse-zero
outlet restricts the phase35 second cell to5/6 and leaves exactly three sources. -/
theorem phase34_thirty_six_twelve_sources
    (T D E U Z : List Nat)
    (hT : bounded T) (hD : bounded D) (hE : bounded E)
    (hU : bounded U) (hZ : bounded Z)
    (hTr : exitCarry T.reverse 1=1) (hTf : exitCarry T 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned (12::T) 0 1)
    (hmap34 : phase34Prefix D=E++[10])
    (hE7 : E.headD 0=7) (hEr : exitCarry E.tail.reverse 1=0)
    (hEf : exitCarry E 0=1)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
    (hmap36 : phase18Prefix U=Z++[4])
    (hZ8 : Z.headD 0=8) (hZr : exitCarry Z.tail.reverse 0=0) :
    TwelveSuffixSources T D E U Z := by
  cases T with
  | nil =>
    have hDsingle : D=[5] := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
        using hDword
    have hsingle : phase34Prefix [5]=[7,10] := rfl
    have hcut : [7]++[10]=E++[10] := by
      simpa only [hDsingle,hsingle] using hmap34
    have hEonly : E=[7] := (List.append_cancel_right hcut).symm
    have hbad : (1:Nat)=0 := by
      simpa only [hEonly,List.tail_cons,List.reverse_nil,exitCarry] using hEr
    omega
  | cons b K =>
    have hb : b≤18 := hT b List.mem_cons_self
    have hK : bounded K := by
      intro x hx
      exact hT x (List.mem_cons_of_mem b hx)
    let c := exitCarry K.reverse 1
    have hc : c≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hbc : (b+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hTr
    have hb9 : 9≤b := by omega
    have hbdiv : (b+1)/10=1 := by omega
    let u := (b+1)%10+(b+c)%10
    let L := N152CarrySeparation.NeutralRunInverse.aligned K ((b+1)/10) 1
    have hDform : D=5::u::L := by
      rw [hDword,aligned_cons,aligned_cons]
      simp only [hTr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,u,c,L]
    have hR : bounded (u::L) := by
      intro x hx
      apply hD x
      rw [hDform]
      exact List.mem_cons_of_mem 5 hx
    have hL : bounded L := by
      intro x hx
      exact hR x (List.mem_cons_of_mem u hx)
    have hu18 : u≤18 := hR u List.mem_cons_self
    let r := exitCarry L.reverse 1
    have hr : r≤1 := exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    let q := exitCarry (u::L).reverse 1
    have hq : q=(u+r)/10 := by
      simp only [q,r,List.reverse_cons,exit_append,exitCarry]
    have hcut34 : 7::phase34AfterFive (u::L)=E++[10] := by
      rw [hDform] at hmap34
      exact (phase34_five_factor (u::L) hR).symm.trans hmap34
    cases E with
    | nil =>
      have hbad : (0:Nat)=7 := by simpa only [List.headD_nil] using hE7
      omega
    | cons a S =>
      have ha : a=7 := by simpa only [List.headD_cons] using hE7
      subst a
      have hS : bounded S := by
        intro x hx
        exact hE x (List.mem_cons_of_mem 7 hx)
      have hSr : exitCarry S.reverse 1=0 := by
        simpa only [List.tail_cons] using hEr
      cases S with
      | nil =>
        have hbad : (1:Nat)=0 := by
          simpa only [List.reverse_nil,exitCarry] using hSr
        omega
      | cons s J =>
        have hJ : bounded J := by
          intro x hx
          exact hS x (List.mem_cons_of_mem s hx)
        let e := exitCarry J.reverse 1
        have he : e≤1 := exit_bound J.reverse 1 (by decide)
          (fun x hx => hJ x (List.mem_reverse.mp hx))
        have hsq : (s+e)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,e] using hSr
        have hs10 : s<10 := by omega
        have hse10 : s+e<10 := by omega
        have hsmod : s%10=s := Nat.mod_eq_of_lt hs10
        have hsemod : (s+exitCarry J.reverse 1)%10=s+e := by
          exact Nat.mod_eq_of_lt hse10
        have hsdiv : s/10=0 := Nat.div_eq_of_lt hs10
        have hfull34 : phase34AfterFive (u::L)=(s::J)++[10] := by
          have hh := congrArg List.tail hcut34
          simpa only [List.cons_append,List.tail_cons] using hh
        have hsform : s=u%10+5+q := by
          have hh := congrArg (fun X : List Nat => X.headD 0) hfull34
          have hhead : u%10+(5+q)=s := by
            simpa only [phase34AfterFive,digits,Nat.add_zero,q,
              List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh
          omega
        have hs5 : 5≤s := by omega
        let M := N152CarrySeparation.NeutralRunInverse.aligned (s::J) 0 1
        let G := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
        let w := 2*s+e
        have hUform : U=14::M := by
          have htop :
              N152CarrySeparation.NeutralRunInverse.aligned (7::s::J) 0 1=14::M := by
            rw [aligned_cons]
            simp only [hSr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,M]
          exact hUword.trans htop
        have hM : bounded M := by
          intro x hx
          apply hU x
          rw [hUform]
          exact List.mem_cons_of_mem 14 hx
        have hheadM : s%10+(s+exitCarry J.reverse 1)%10=w := by
          rw [hsmod,hsemod]
          dsimp only [w]
          omega
        have hMword : M=w::G := by
          dsimp only [M]
          rw [aligned_cons]
          simp only [Nat.add_zero,hheadM,hsdiv,G]
        have hG : bounded G := by
          intro x hx
          apply hM x
          rw [hMword]
          exact List.mem_cons_of_mem w hx
        have hGq : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun x hx => hG x (List.mem_reverse.mp hx))
        have hw10 : 10≤w := by dsimp only [w]; omega
        have hw18 : w≤18 := by dsimp only [w]; omega
        have hMdiv : (w+exitCarry G.reverse 0)/10=1 := by omega
        have hMr : exitCarry M.reverse 0=1 := by
          rw [hMword]
          simpa only [List.reverse_cons,exit_append,exitCarry] using hMdiv
        have hcut36 : 8::phase36AfterFourteen M=Z++[4] := by
          rw [hUform] at hmap36
          exact (phase36_fourteen_factor M hM).symm.trans hmap36

        cases Z with
        | nil =>
          have hbad : (0:Nat)=8 := by simpa only [List.headD_nil] using hZ8
          omega
        | cons a V =>
          have ha : a=8 := by simpa only [List.headD_cons] using hZ8
          subst a
          have hV : bounded V := by
            intro x hx
            exact hZ x (List.mem_cons_of_mem 8 hx)
          have hVr : exitCarry V.reverse 0=0 := by
            simpa only [List.tail_cons] using hZr
          have hfull36 : phase36AfterFourteen M=V++[4] := by
            have hh := congrArg List.tail hcut36
            simpa only [List.cons_append,List.tail_cons] using hh
          have h36len : (phase36AfterFourteen M).length=M.length+1 := by
            simp [phase36AfterFourteen,digits_length]
          have hMlen : M.length=J.length+1 := by
            simp [M,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
          cases V with
          | nil =>
            have hh := congrArg List.length hfull36
            simp only [List.nil_append,List.length_cons,List.length_nil] at hh
            omega
          | cons v N =>
            have hN : bounded N := by
              intro x hx
              exact hV x (List.mem_cons_of_mem v hx)
            have hVquot : (v+exitCarry N.reverse 0)/10=0 := by
              simpa only [List.reverse_cons,exit_append,exitCarry] using hVr
            have hv9 : v≤9 := by omega
            have hhead36 : (phase36AfterFourteen M).headD 0=(w+1)%10+5 := by
              unfold phase36AfterFourteen
              rw [hMr]
              simp only [hMword,digits,Nat.reduceAdd,Nat.reduceMod,
                List.cons_append,List.zipWith_cons_cons,List.headD_cons]
            have hvform : v=(w+1)%10+5 := by
              have hh := congrArg (fun X : List Nat => X.headD 0) hfull36
              simpa only [hhead36,List.cons_append,List.headD_cons] using hh.symm
            have hwmod : (w+1)%10=w-9 := by omega
            have hvexact : v=w-4 := by rw [hwmod] at hvform; omega
            have hw13 : w≤13 := by omega
            have hs56 : s=5 ∨ s=6 := by
              dsimp only [w] at hw13
              omega
            have hv6 : 6≤v := by omega
            have hrows := scalar_twelve_sources b c u r q s hb hc hr
              hbc rfl hu18 hq hsform hs56
            have hKf : exitCarry K 1=1 := by
              simpa only [exitCarry,hbdiv] using hTf
            have hJf : exitCarry J 0=1 := by
              simpa only [exitCarry,Nat.add_zero,Nat.reduceDiv,hsdiv] using hEf
            have hJne : J≠[] := by
              intro hnil
              have hbad : (0:Nat)=1 := by simpa only [hnil,exitCarry] using hJf
              omega
            have h34len : (phase34AfterFive (u::L)).length=L.length+2 := by
              simp [phase34AfterFive,digits_length,Nat.add_assoc]
            have hLlen : L.length=K.length := by
              simp [L,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
            have hJK : J.length=K.length := by
              have hh := congrArg List.length hfull34
              simp only [List.length_append,List.length_cons,List.length_nil] at hh
              omega
            have hKne : K≠[] := by
              intro hnil
              have hzero : J.length=0 := by
                simpa only [hnil,List.length_nil] using hJK
              exact hJne (List.length_eq_zero_iff.mp hzero)
            have hNJ : N.length=J.length := by
              have hh := congrArg List.length hfull36
              simp only [List.length_append,List.length_cons,List.length_nil] at hh
              omega
            have hNne : N≠[] := by
              intro hnil
              have hzero : J.length=0 := by
                simpa only [hnil,List.length_nil] using hNJ.symm
              exact hJne (List.length_eq_zero_iff.mp hzero)
            have h9carry : v=9 → exitCarry N.reverse 0=0 := by
              intro hv
              omega
            have hUfull : U=14::w::G := by rw [hUform,hMword]
            exact ⟨b,K,u,L,s,J,v::N,rfl,hK,hKne,rfl,hL,hDform,rfl,hJ,hJne,
              hrows,hKf,hJf,hUfull,rfl,hV,by simp,hNne,hvexact,hv6,hv9,hVr,
              h9carry,hfull34,hfull36,hJK,hNJ⟩

abbrev Phase33TwelveSourceTrace (Q : Nat → List Nat) : Prop :=
  ∃ T, Q 33=12::T ∧ bounded T ∧ exitCarry T.reverse 1=1 ∧
    exitCarry T 1=1 ∧ TwelveSuffixSources T (Q 34) (Q 35) (Q 36) (Q 37)

theorem phase31_trace_phase33_twelve_sources
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (h12 : (Q 33).headD 0=12) : Phase33TwelveSourceTrace Q := by
  have hheads := (phase31_thirty_eight_head_states Q htrace).1
  have hports : exitCarry (Q 33).tail.reverse 1=1 ∧
      (Q 35).headD 0=7 ∧ exitCarry (Q 35).tail.reverse 1=0 := by
    rw [h12] at hheads
    simpa [PhaseThirtyThreeHeadState] using hheads
  obtain ⟨_,_,_,_,_,_,h33,hrow34,hc33,_,h34,hm34,h35,hrow36,hc35,_,
    h36,hm36,h37,_,_,_,hh37,hr37⟩ := htrace
  cases hQ33 : Q 33 with
  | nil =>
    have hz : (0:Nat)=12 := by simpa only [hQ33,List.headD_nil] using h12
    omega
  | cons a T =>
    have ha : a=12 := by simpa only [hQ33,List.headD_cons] using h12
    subst a
    have hT : bounded T := by
      intro x hx
      apply h33 x
      rw [hQ33]
      exact List.mem_cons_of_mem 12 hx
    have hTr : exitCarry T.reverse 1=1 := by
      simpa only [hQ33,List.tail_cons] using hports.1
    have hTf : exitCarry T 1=1 := by
      simpa only [hQ33,exitCarry,Nat.add_zero,Nat.reduceDiv] using hc33
    have hDword : Q 34=N152CarrySeparation.NeutralRunInverse.aligned (12::T) 0 1 := by
      simpa only [hQ33] using hrow34
    exact ⟨T,hQ33,hT,hTr,hTf,
      phase34_thirty_six_twelve_sources T (Q 34) (Q 35) (Q 36) (Q 37)
        hT h34 h35 h36 h37 hTr hTf hDword hm34 hports.2.1 hports.2.2
        hc35 hrow36 hm36 hh37 hr37⟩

theorem returning_phase33_twelve_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h12 : (Q 33).headD 0=12) :
    PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelveSourceTrace Q := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  exact ⟨htrace,phase31_trace_phase33_twelve_sources Q htrace h12⟩

#print axioms phase34_thirty_six_twelve_sources
#print axioms phase31_trace_phase33_twelve_sources
#print axioms returning_phase33_twelve_sources
end PhaseThirtyThreeTwelveSources
end UniformCapLeftTailDynamics
