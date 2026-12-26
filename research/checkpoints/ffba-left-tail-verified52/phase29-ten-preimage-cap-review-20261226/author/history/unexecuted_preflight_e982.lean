import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneTenPreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenSuffix

/-! Join the same phase29/30/31 words to the phase31/32/33 preimage.
Every following bit is an actual suffix scan. Both residual tails stay whole. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyOneTenPreimage PhaseThirtyThreeTenFollowing
open PhaseTwentyThreeSeventeenSuffix PhaseTwentyThreeSeventeenCarryRows
open PhaseTwentyThreeSeventeenLate PhaseTwentySevenNineNineSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyNineTenPreimage

abbrev EarlierTenRows (s w h m n r : Nat) : Prop :=
  (s=0 ∧ w=11 ∧ h=1 ∧ m=3 ∧ n=6 ∧ r=0) ∨
  (s=0 ∧ w=16 ∧ h=0 ∧ m=12 ∧ n=6 ∧ r=0) ∨
  (s=1 ∧ w=12 ∧ h=0 ∧ m=4 ∧ n=11 ∧ r=1) ∨
  (s=1 ∧ w=16 ∧ h=1 ∧ m=13 ∧ n=11 ∧ r=1)

private theorem actual_earlier_scalar
    (s w h m d n r u q : Nat)
    (hs : s≤1) (hw : w≤18) (hh : h≤1) (hd : d≤1)
    (hport : (w+h)/10=1)
    (hm : m=w%10+(w+h)%10)
    (hn : n=(m+1)%10+2+4*s+(m+d)/10)
    (hrows : TenPreimageRows s n r u q) :
    EarlierTenRows s w h m n r ∧
      (m+1)/10=(m+d)/10 := by
  have hw9 : 9≤w := by omega
  have hwm : 10≤w ∧ m=2*w+h-20 ∧ m≤17 := by
    by_cases hw_eq : w=9
    · have hh1 : h=1 := by omega
      have hm9 : m=9 := by
        simpa only [hw_eq,hh1,Nat.reduceAdd,Nat.reduceMod] using hm
      have hdiv : (m+d)/10≤1 := by omega
      have hn' : n=2+4*s+(m+d)/10 := by
        simpa only [hm9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hn
      rcases hrows with hleft|hright <;> omega
    · have hw10 : 10≤w := by omega
      have hwmod : w%10=w-10 := by omega
      have hwhmod : (w+h)%10=w+h-10 := by omega
      rw [hwmod,hwhmod] at hm
      exact ⟨hw10,by omega,by omega⟩
  have hm9 : m≠9 := by
    intro heq
    have hdiv : (m+d)/10≤1 := by omega
    have hn' : n=2+4*s+(m+d)/10 := by
      simpa only [heq,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hn
    rcases hrows with hleft|hright <;> omega
  have hscases : s=0 ∨ s=1 := by omega
  by_cases hsmall : m≤8
  · have hdiv : (m+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hlow : (m+1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod,hdiv] at hn
    have hline : n=m+3+4*s := by omega
    refine ⟨?_,by rw [hlow,hdiv]⟩
    rcases hscases with hs0|hs1
    · rcases hrows with hleft|hright
      · omega
      · have hmr : m=3 ∧ n=6 ∧ r=0 := by omega
        have hwh : w=11 ∧ h=1 := by omega
        exact Or.inl ⟨hs0,hwh.1,hwh.2,hmr.1,hmr.2.1,hmr.2.2⟩
    · rcases hrows with hleft|hright
      · have hmr : m=4 ∧ n=11 ∧ r=1 := by omega
        have hwh : w=12 ∧ h=0 := by omega
        exact Or.inr (Or.inr (Or.inl
          ⟨hs1,hwh.1,hwh.2,hmr.1,hmr.2.1,hmr.2.2⟩))
      · omega
  · have hm10 : 10≤m := by omega
    have hdiv : (m+d)/10=1 := by omega
    have hlow : (m+1)/10=1 := by omega
    have hmod : (m+1)%10=m-9 := by omega
    rw [hmod,hdiv] at hn
    have hline : n=m-6+4*s := by omega
    refine ⟨?_,by rw [hlow,hdiv]⟩
    rcases hscases with hs0|hs1
    · rcases hrows with hleft|hright
      · omega
      · have hmr : m=12 ∧ n=6 ∧ r=0 := by omega
        have hwh : w=16 ∧ h=0 := by omega
        exact Or.inr (Or.inl ⟨hs0,hwh.1,hwh.2,hmr.1,hmr.2.1,hmr.2.2⟩)
    · rcases hrows with hleft|hright
      · have hmr : m=13 ∧ n=11 ∧ r=1 := by omega
        have hwh : w=16 ∧ h=1 := by omega
        exact Or.inr (Or.inr (Or.inr
          ⟨hs1,hwh.1,hwh.2,hmr.1,hmr.2.1,hmr.2.2⟩))
      · omega

abbrev EarlierTenWords (V M N : List Nat) (s : Nat) : Prop :=
  ∃ w Y m L n T,
    V=w::Y ∧ bounded Y ∧
    M=m::L ∧ bounded L ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 1 1 ∧
    N=n::T ∧ bounded T ∧
    T=phase30AfterThird L m ∧
    EarlierTenRows s w (exitCarry Y.reverse 1) m n (exitCarry T.reverse 0) ∧
    (m+1)/10=(m+exitCarry L.reverse 0)/10

/-- Peel the actual common V/M/N words. A singleton residual is retained;
the terminal coefficient2 in phase30AfterThird is never discarded. -/
theorem phase30_ten_preimage_words
    (V M N : List Nat) (s u q : Nat)
    (hV : bounded V) (hM : bounded M) (hN : bounded N) (hs : s≤1)
    (hVport : exitCarry V.reverse 1=1)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned V 0 1)
    (hNword : N=phase30AfterSecond M (12+4*s))
    (hrows : TenPreimageRows s (N.headD 0) (exitCarry N.tail.reverse 0) u q) :
    EarlierTenWords V M N s := by
  cases V with
  | nil =>
    have hMnil : M=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
        List.reverse_nil,digits,List.zipWith_nil_left] using hMword
    have hNnil : N=[5+4*s] := by
      rw [hNword,hMnil]
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> rfl
    have hhead : N.headD 0=5+4*s := by simp only [hNnil,List.headD_cons]
    rcases hrows with hleft|hright <;> omega
  | cons w Y =>
    have hw : w≤18 := hV w List.mem_cons_self
    have hY : bounded Y := by
      intro x hx
      exact hV x (List.mem_cons_of_mem w hx)
    let h := exitCarry Y.reverse 1
    have hh : h≤1 := exit_bound Y.reverse 1 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hport : (w+h)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,h] using hVport
    let m := w%10+(w+h)%10
    let L := N152CarrySeparation.NeutralRunInverse.aligned Y (w/10) 1
    have hMform : M=m::L := by
      rw [hMword,aligned_cons]
      simp only [Nat.add_zero,m,h,L]
    have hm18 : m≤18 := by
      apply hM m
      rw [hMform]
      exact List.mem_cons_self
    have hL : bounded L := by
      intro x hx
      apply hM x
      rw [hMform]
      exact List.mem_cons_of_mem m hx
    let d := exitCarry L.reverse 0
    have hd : d≤1 := exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hMq : exitCarry (m::L).reverse 0=(m+d)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,d]
    have hMq1 : (m+d)/10≤1 := by omega
    have hpad : (12+4*s+(m+d)/10)%10=2+4*s+(m+d)/10 := by omega
    let n := (m+1)%10+2+4*s+(m+d)/10
    let T := phase30AfterThird L m
    have hNform : N=n::T := by
      have hhi := ffba_twelve_nine_nine_reverse_digits_cons m L 0
      rw [hNword,hMform]
      unfold phase30AfterSecond
      rw [hMq,hpad,hhi]
      simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
        Nat.add_zero,Nat.add_assoc,n,T,phase30AfterThird,d]
    have hT : bounded T := by
      intro x hx
      apply hN x
      rw [hNform]
      exact List.mem_cons_of_mem n hx
    have hactual : TenPreimageRows s n (exitCarry T.reverse 0) u q := by
      simpa only [hNform,List.headD_cons,List.tail_cons] using hrows
    have hscalar := actual_earlier_scalar s w h m d n
      (exitCarry T.reverse 0) u q hs hw hh hd hport rfl rfl hactual
    have hwdiv : w/10=1 := by
      rcases hscalar.1 with h0|h1|h2|h3 <;> omega
    have hLone : L=N152CarrySeparation.NeutralRunInverse.aligned Y 1 1 := by
      change N152CarrySeparation.NeutralRunInverse.aligned Y (w/10) 1=_
      rw [hwdiv]
    exact ⟨w,Y,m,L,n,T,rfl,hY,hMform,hL,hLone,hNform,hT,rfl,
      hscalar.1,hscalar.2⟩


abbrev EarlierTenTrace (Q : Nat → List Nat) : Prop :=
  ∃ s w Y m L n T,
    s=exitCarry (Q 31).tail.reverse 0 ∧ s≤1 ∧
    Q 29=10::(5+2*s)::w::Y ∧ bounded Y ∧
    exitCarry (w::Y).reverse 1=1 ∧
    Q 30=0::(12+4*s)::m::L ∧ bounded L ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 1 1 ∧
    Q 31=(3+4*s)::n::T ∧ bounded T ∧
    T=phase30AfterThird L m ∧
    EarlierTenRows s w (exitCarry Y.reverse 1) m n (exitCarry T.reverse 0) ∧
    n=6+5*s ∧ exitCarry T.reverse 0=s ∧
    (m+1)/10=(m+exitCarry L.reverse 0)/10

/-- The two suppliers refer to the same Q31 tail. Their actual carries
are joined before any scalar source row is selected. -/
theorem phase31_ten_suffix_earlier_trace
    (Q : Nat → List Nat)
    (hsuffix : Phase31SecondTailTrace Q)
    (hcor : CorrelatedLateCells Q)
    (hpre : TenTracePreimage Q) :
    EarlierTenTrace Q := by
  obtain ⟨v,V,M,N,hQ29,hV,hMword,hM,hQ30,hNword,hN,hQ31,htail,
      hlen,hNne,hstate,hunused⟩ := hsuffix
  obtain ⟨s,n,T,u,K,S,hsactual,hs,hAword,hT,hTne,hKdef,hK,hUword,
      hc31,hQ33,hS,hSne,hSr,hcut,hlength,hrows⟩ := hpre
  have hfour : SeventeenCarryRows (exitCarry (Q 23).tail.tail.reverse 1)
      (exitCarry (Q 27).tail.tail.reverse 1) v
      (exitCarry V.reverse 1) (3+4*s) := by
    simpa only [hQ29,hAword,List.tail_cons,List.headD_cons] using hcor.1
  have hvs : v=5+2*s ∧ exitCarry V.reverse 1=1 := by
    rcases hfour with h0|h1|h2|h3 <;> constructor <;> omega
  have hscale : 2*v+1+exitCarry V.reverse 1=12+4*s := by omega
  have hNsame : N=n::T := by
    simpa only [hAword,List.tail_cons] using htail.symm
  have hNscaled : N=phase30AfterSecond M (12+4*s) := by
    simpa only [hscale] using hNword
  have hrowsN : TenPreimageRows s (N.headD 0)
      (exitCarry N.tail.reverse 0) u (exitCarry (u::K).reverse 0) := by
    simpa only [hNsame,List.headD_cons,List.tail_cons] using hrows
  obtain ⟨w,Y,m,L,n',T',hVword,hY,hMform,hL,hLdef,hNform,
      hTb,hres,hrow,hports⟩ :=
    phase30_ten_preimage_words V M N s u (exitCarry (u::K).reverse 0)
      hV hM hN hs hvs.2 hMword hNscaled hrowsN
  have h29 : Q 29=10::(5+2*s)::w::Y := by
    rw [hQ29,hvs.1,hVword]
  have hVport : exitCarry (w::Y).reverse 1=1 := by
    simpa only [hVword] using hvs.2
  have h30 : Q 30=0::(12+4*s)::m::L := by
    rw [hQ30,hscale,hMform]
  have hhead : 2*v+1+exitCarry V.reverse 1-9=3+4*s := by omega
  have h31 : Q 31=(3+4*s)::n'::T' := by
    rw [hQ31,hhead,hNform]
  have hnr : n'=6+5*s ∧ exitCarry T'.reverse 0=s := by
    rcases hrow with h0|h1|h2|h3 <;> constructor <;> omega
  exact ⟨s,w,Y,m,L,n',T',hsactual,hs,h29,hY,hVport,h30,hL,hLdef,
    h31,hTb,hres,hrow,hnr.1,hnr.2,hports⟩

/-- Retain the complete accepted B17 suffix theorem as a literal prefix.
Only the explicit same-Q head10 branch is refined by the new preimage. -/
theorem returning_nine_nine_seventeen_ten_preimage
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hBword : B=12::9::9::17::J)
    (h10 : (Q 33).headD 0=10) :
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
        Phase31SecondTailTrace Q ∧
        TenFollowingTrace Q ∧ (Q 33).tail.headD 0=9 ∧
        TenTracePreimage Q ∧ EarlierTenTrace Q := by
  obtain ⟨hold,hlaterOld,h23,hword,hthree,a,R,hQ21,hR,ha,hcarry,
      h27,hports,hcells,hcor,h31trace,hinterior,hsuffix⟩ :=
    PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix
      Q h P hrow12 V B J htrace hlater hBword
  have hpre := phase31_trace_phase33_ten_preimage Q h31trace h10
  have hearlier := phase31_ten_suffix_earlier_trace Q hsuffix hcor hpre.2.2
  exact ⟨hold,hlaterOld,h23,hword,hthree,a,R,hQ21,hR,ha,hcarry,
    h27,hports,hcells,hcor,h31trace,hinterior,hsuffix,
    hpre.1,hpre.2.1,hpre.2.2,hearlier⟩

#print axioms phase30_ten_preimage_words
#print axioms phase31_ten_suffix_earlier_trace
#print axioms returning_nine_nine_seventeen_ten_preimage
end PhaseTwentyNineTenPreimage
end UniformCapLeftTailDynamics
