import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenSuffix

/-! The same phase33 reverse carry removes three of the five actual
phase29 suffix rows. The phase32 terminal16 and every suffix stay present. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentySevenNineNineSecond
open PhaseTwentyThreeSeventeenLate PhaseTwentyThreeSeventeenCarryRows
open PhaseTwentyThreeSeventeenSuffix PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyThreeSeventeenTwoHead

def phase32AfterSecond (K : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits K 0++[8+exitCarry K 0])
    (((u+exitCarry K.reverse 0)%10)::(digits K.reverse 0).reverse)

private theorem two_head_cell_cases
    (n r : Nat) (hr : r≤1)
    (hn : n=9 ∨ n=10 ∨ n=11) (hout : (n+r)/10=1) :
    (n=9 ∧ r=1 ∧ n%10+(n+r)%10=9) ∨
      n%10+(n+r)%10≤3 := by
  rcases hn with rfl|rfl|rfl
  · have hr1 : r=1 := by omega
    left
    refine ⟨rfl,hr1,?_⟩
    simp only [hr1,Nat.reduceAdd,Nat.reduceMod]
  · right
    have hm : (10+r)%10=r := by omega
    simp only [hm,Nat.reduceMod,Nat.zero_add]
    omega
  · right
    have hm : (11+r)%10=1+r := by omega
    simp only [hm,Nat.reduceMod]
    omega

/-- The phase33 reverse inlet1/outlet1 is evaluated on the same whole A.
Its second cell is selected only after both short-word cases are excluded. -/
theorem phase32_two_head_forces_second_nine
    (S U A : List Nat) (n : Nat)
    (hS : bounded S) (hU : bounded U) (hA : bounded A)
    (hn : n=9 ∨ n=10 ∨ n=11)
    (hrN : exitCarry (n::S).reverse 0=1)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned (2::n::S) 0 0)
    (hmap : phase32Prefix U=A++[16])
    (hrA : exitCarry A.reverse 1=1) :
    n=9 ∧ exitCarry S.reverse 0=1 ∧
      ∃ K T, K=N152CarrySeparation.NeutralRunInverse.aligned S 0 0 ∧
        bounded K ∧ bounded T ∧ U=5::9::K ∧
        A=9::(14+exitCarry K.reverse 0)::T ∧
        phase32AfterSecond K 9=T++[16] ∧
        exitCarry K.reverse 0≤1 := by
  let r := exitCarry S.reverse 0
  have hr : r≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hout : (n+r)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hrN
  let u := n%10+(n+r)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned S (n/10) 0
  have hcases : (n=9 ∧ r=1 ∧ u=9) ∨ u≤3 :=
    two_head_cell_cases n r hr hn hout
  have hu : u≤9 := by rcases hcases with ⟨_,_,hu9⟩|hu3 <;> omega
  have hUform : U=5::u::K := by
    rw [hUword,aligned_cons,aligned_cons]
    simp only [hrN,r,u,K,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hK : bounded K := by
    intro x hx
    apply hU x
    rw [hUform]
    exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem u hx)
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have htail : exitCarry (u::K).reverse 0=(u+q)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,q]
  have he : (u+q)/10≤1 := by omega
  have hUr : exitCarry (5::u::K).reverse 0=0 := by
    have hz : (5+(u+q)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [List.reverse_cons,exit_append]
    change (5+exitCarry (u::K).reverse 0)/10=0
    rw [htail]
    exact hz
  have hud : u/10=0 := Nat.div_eq_of_lt (by omega)
  have hum : u%10=u := Nat.mod_eq_of_lt (by omega)
  have hpad : (5+(u+q)/10)%10=5+(u+q)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (5::u::K) 1=6::u::digits K 0 := by
    change 6::(u%10)::digits K (u/10)=6::u::digits K 0
    rw [hum,hud]
  have helo : exitCarry (5::u::K) 1=exitCarry K 0 := by
    change exitCarry K (u/10)=exitCarry K 0
    rw [hud]
  have hhi : (digits (5::u::K).reverse 0).reverse=
      (5+(u+q)/10)::((u+q)%10)::(digits K.reverse 0).reverse := by
    have h5 := ffba_twelve_nine_nine_reverse_digits_cons 5 (u::K) 0
    have hu' := ffba_twelve_nine_nine_reverse_digits_cons u K 0
    rw [hu',htail,hpad] at h5
    simpa only [q] using h5
  let w := u+5+(u+q)/10
  let R := phase32AfterSecond K u
  have hf : phase32Prefix (5::u::K)=9::w::R := by
    simp only [phase32Prefix,hlo,helo,hhi,hUr,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.add_assoc,
      w,R,phase32AfterSecond,q]
  have hcut : 9::w::R=A++[16] := by
    rw [hUform] at hmap
    exact hf.symm.trans hmap
  have hlen := congrArg (fun L : List Nat => L.length) hcut
  have hRlen : R.length=K.length+1 := by
    simp [R,phase32AfterSecond,digits_length]
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons a A1 =>
    cases A1 with
    | nil =>
      simp only [List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    | cons b T =>
      have heq : 9=a ∧ w=b ∧ R=T++[16] := by
        simpa only [List.cons_append,List.cons.injEq] using hcut
      have ha : a=9 := heq.1.symm
      have hb : b=w := heq.2.1.symm
      have hAform : a::b::T=9::w::T := by rw [ha,hb]
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
      have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
      have hw18 : w≤18 := by
        rw [←hb]
        exact hA b (List.mem_cons_of_mem a List.mem_cons_self)
      have hinner : (w+exitCarry T.reverse 1)/10≤1 := by omega
      have hwhole : (9+(w+exitCarry T.reverse 1)/10)/10=1 := by
        rw [hAform] at hrA
        simpa only [List.reverse_cons,exit_append,exitCarry] using hrA
      have hw9 : 9≤w := by omega
      have hfull : n=9 ∧ r=1 ∧ u=9 := by
        rcases hcases with hs|hu3
        · exact hs
        · have hdiv : (u+q)/10=0 := Nat.div_eq_of_lt (by omega)
          have hw8 : w≤8 := by
            dsimp only [w]
            rw [hdiv]
            omega
          omega
      have hq9 : (9+q)/10=q := by omega
      have hw : w=14+q := by
        simp only [w,hfull.2.2,hq9,Nat.reduceAdd]
      have hKword : K=N152CarrySeparation.NeutralRunInverse.aligned S 0 0 := by
        simp only [K,hfull.1,Nat.reduceDiv]
      have hUfinal : U=5::9::K := by
        simpa only [hfull.2.2] using hUform
      have hAfinal : a::b::T=9::(14+exitCarry K.reverse 0)::T := by
        simpa only [hw,q] using hAform
      have hrest : phase32AfterSecond K 9=T++[16] := by
        simpa only [R,hfull.2.2] using heq.2.2
      exact ⟨hfull.1,hfull.2.1,K,T,hKword,hK,hT,hUfinal,hAfinal,hrest,hq⟩

abbrev Phase31TwoHeadRefinement (Q : Nat → List Nat) : Prop :=
  (exitCarry (Q 23).tail.tail.reverse 1=1 ∧
    exitCarry (Q 29).tail.tail.reverse 1=0) →
  ∃ (b m : Nat) (Y L S K T : List Nat),
    Q 29=10::5::b::Y ∧
    bounded Y ∧ Y≠[] ∧ bounded L ∧ bounded S ∧ bounded K ∧ bounded T ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 ∧
    S=phase30AfterThird L m ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned S 0 0 ∧
    Q 30=0::11::m::L ∧ Q 31=2::9::S ∧ Q 32=5::9::K ∧
    Q 33=9::(14+exitCarry K.reverse 0)::T ∧
    phase32AfterSecond K 9=T++[16] ∧
    exitCarry S.reverse 0=1 ∧ S.length=Y.length+1 ∧ exitCarry K.reverse 0≤1 ∧
    (m+1)/10=(m+exitCarry L.reverse 0)/10 ∧
    ((b=3 ∧ exitCarry Y.reverse 1=1 ∧ m=7) ∨
      (b=8 ∧ exitCarry Y.reverse 1=0 ∧ m=16))

private theorem same_trace_two_head_refinement
    (Q : Nat → List Nat)
    (h31 : PhaseThirtyOneThirtyEightTrace Q)
    (hsuffix : Phase31SecondTailTrace Q) :
    Phase31TwoHeadRefinement Q := by
  intro hguard
  obtain ⟨v,V,M,N,h29,hV,hMword,hM,h30,hNword,hN,h31word,
      htail,hlen,hne,hstate,hbranch⟩ := hsuffix
  have hcV : exitCarry V.reverse 1=0 := by
    simpa only [h29,List.tail_cons] using hguard.2
  obtain ⟨hv5,hhead31,hhead33,hrN,hsuf,_⟩ := hbranch ⟨hguard.1,hcV⟩
  obtain ⟨b,m,n,Y,L,S,hVword,hMform,hNform,hY,hL,hS,
      hLword,hSword,hrows,hquot⟩ := hsuf
  have hn : n=9 ∨ n=10 ∨ n=11 := by
    rcases hrows with ⟨_,_,_,hn,_⟩|⟨_,_,_,hn⟩|⟨_,_,_,hn,_⟩|
      ⟨_,_,_,hn⟩|⟨_,_,_,hn⟩
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr hn)
  have hQ31 : Q 31=2::n::S := by
    have hh := h31word
    rw [hv5,hcV] at hh
    simpa only [hNform,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] using hh
  have hreverse : exitCarry (n::S).reverse 0=1 := by
    simpa only [hNform] using hrN
  obtain ⟨_,_,_,hrow32,h32,hm32,h33,_,_,hr33,_⟩ := h31
  have hUactual : Q 32=N152CarrySeparation.NeutralRunInverse.aligned
      (2::n::S) 0 0 := by
    simpa only [hQ31] using hrow32
  obtain ⟨hn9,hrS,K,T,hKword,hK,hT,hQ32,hQ33,hmap,hKbit⟩ :=
    phase32_two_head_forces_second_nine S (Q 32) (Q 33) n
      hS h32 h33 hn hreverse hUactual hm32 hr33
  have htworows :
      (b=3 ∧ exitCarry Y.reverse 1=1 ∧ m=7) ∨
      (b=8 ∧ exitCarry Y.reverse 1=0 ∧ m=16) := by
    rcases hrows with ⟨hb,he,hm,_,_⟩|⟨_,_,_,hn10⟩|⟨hb,he,hm,_,_⟩|
      ⟨_,_,_,hn10⟩|⟨_,_,_,hn11⟩
    · exact Or.inl ⟨hb,he,hm⟩
    · omega
    · exact Or.inr ⟨hb,he,hm⟩
    · omega
    · omega
  have hYne : Y≠[] := by
    intro hy
    have he1 : exitCarry Y.reverse 1=1 := by
      simp only [hy,List.reverse_nil,exitCarry]
    rcases htworows with ⟨_,_,hm7⟩|⟨_,he0,_⟩
    · have hLnil : L=[] := by
        simpa [hy,N152CarrySeparation.NeutralRunInverse.aligned,digits] using hLword
      have hSsingle : S=[9] := by
        simpa [phase30AfterThird,hLnil,hm7,digits,exitCarry] using hSword
      have hz : exitCarry S.reverse 0=0 := by
        simp [hSsingle,exitCarry]
      omega
    · omega
  have hSlen : S.length=Y.length+1 := by
    simp [hSword,phase30AfterThird,hLword,
      N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hQ29 : Q 29=10::5::b::Y := by
    simpa only [hv5,hVword] using h29
  have hQ30 : Q 30=0::11::m::L := by
    simpa only [hv5,hcV,hMform,Nat.reduceMul,Nat.reduceAdd] using h30
  have hQ31final : Q 31=2::9::S := by
    simpa only [hn9] using hQ31
  exact ⟨b,m,Y,L,S,K,T,hQ29,hY,hYne,hL,hS,hK,hT,hLword,hSword,
    hKword,hQ30,hQ31final,hQ32,hQ33,hmap,hrS,hSlen,hKbit,hquot,htworows⟩

/-- Preserve the complete original-B conclusion and every phase29--33 word.
The extra implication uses the actual phase33 reverse carry of that same Q. -/
theorem returning_nine_nine_seventeen_two_head
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hBword : B=12::9::9::17::J) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      B=12::9::9::17::J ∧ (Q 23).tail.headD 0=3 ∧
      ∃ s R, Q 21=7::14::15::s::R ∧ bounded R ∧ 9≤s ∧
        exitCarry (s::R).reverse 1=1 ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        ((Q 29).tail.headD 0≠4 ∧ (Q 29).tail.headD 0≠9 ∧
          MiddleSupport ((Q 27).tail.headD 0)
            (exitCarry (Q 27).tail.tail.reverse 1) ∧
          LatePorts ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
            ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1)) ∧
        SeventeenLateCells Q ∧
        CorrelatedLateCells Q ∧
        PhaseThirtyOneThirtyEightTrace Q ∧
        PhaseTwentyNineTenInteriorTrace Q ∧
        Phase31SecondTailTrace Q
        ∧ Phase31TwoHeadRefinement Q := by
  obtain ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
      h27,hports,hcells,hcor,h31,hinterior,hsuffix⟩ :=
    PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix
      Q h P hrow12 V B J htrace hlater hBword
  have hrefinement := same_trace_two_head_refinement Q h31 hsuffix
  exact ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
    h27,hports,hcells,hcor,h31,hinterior,hsuffix,hrefinement⟩

#print axioms phase32_two_head_forces_second_nine
#print axioms returning_nine_nine_seventeen_two_head
end PhaseTwentyThreeSeventeenTwoHead
end UniformCapLeftTailDynamics
