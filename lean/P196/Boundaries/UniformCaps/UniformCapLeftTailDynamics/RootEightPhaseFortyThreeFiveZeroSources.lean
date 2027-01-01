import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts

/-! The actual phase43 head5/following-zero arm retains the complete
phase44 terminal16. The established U-head4 following port excludes
the next source coefficient9 without changing either whole word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyOneFortyFiveComplete PhaseFortySixFiftyComplete
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortyThreeSixSources
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFiveZeroSources

def fiveResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[8+exitCarry N 1])
    (exitCarry N.reverse 0::(digits N.reverse 0).reverse)

private theorem phase44_ten_factor
    (N : List Nat) (hN : bounded N) :
    phase44AfterTwelve (10::N)=4::fiveResidual N := by
  have hr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (by simpa [bounded] using hN)
  have hq : (10+exitCarry N.reverse 0)/10=1 := by omega
  have hm : (10+exitCarry N.reverse 0)%10=exitCarry N.reverse 0 := by omega
  have hrev : exitCarry (10::N).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hhi : (digits (10::N).reverse 0).reverse=
      exitCarry N.reverse 0::(digits N.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,hm]
  simp only [phase44AfterTwelve,fiveResidual,hrev,hhi,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem terminal_sixteen_head_upper
    (W : List Nat) (hWr : exitCarry W.reverse 1=0) :
    (W++[16]).headD 0≤9 := by
  cases W with
  | nil =>
    change (1:Nat)=0 at hWr
    omega
  | cons w R =>
    have hq : (w+exitCarry R.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    change w≤9
    omega

private theorem five_residual_head_upper
    (N W : List Nat) (hN : bounded N)
    (hWr : exitCarry W.reverse 1=0)
    (hmap : fiveResidual N=W++[16]) :
    N.headD 0≤17 := by
  cases N with
  | nil => decide
  | cons n P =>
    have hn18 : n≤18 := hN n (List.mem_cons_self)
    by_cases hn17 : n≤17
    · simpa only [List.headD_cons] using hn17
    · have hn : n=18 := by omega
      subst n
      have hP : bounded P := by
        intro x hx
        exact hN x (List.mem_cons_of_mem 18 hx)
      have hr : exitCarry P.reverse 0≤1 := exit_bound P.reverse 0 (by decide)
        (by simpa [bounded] using hP)
      have hq : (18+exitCarry P.reverse 0)/10=1 := by omega
      have hNr : exitCarry (18::P).reverse 0=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hq
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      have he : 10=(W++[16]).headD 0 := by
        simpa only [fiveResidual,hNr,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh
      have hb := terminal_sixteen_head_upper W hWr
      omega

private theorem aligned_zero_source_upper
    (L : List Nat) (hL : bounded L)
    (hLr : exitCarry L.reverse 0=0)
    (hN17 : (N152CarrySeparation.NeutralRunInverse.aligned L 0 0).headD 0≤17) :
    L.headD 0≤8 := by
  cases L with
  | nil => decide
  | cons l R =>
    have hq : (l+exitCarry R.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
    have hl9 : l≤9 := by omega
    by_cases hl8 : l≤8
    · simpa only [List.headD_cons] using hl8
    · have hl : l=9 := by omega
      have hRr : exitCarry R.reverse 0=0 := by omega
      subst l
      have hn : (N152CarrySeparation.NeutralRunInverse.aligned (9::R) 0 0).headD 0=18 := by
        simp only [aligned_cons,List.headD_cons,hRr,
          Nat.reduceAdd,Nat.reduceMod]
      omega

abbrev FiveZeroSources (L U : List Nat) : Prop :=
  ∃ N W : List Nat,
    N=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧
    bounded N ∧ N≠[] ∧ N.headD 0≤17 ∧
    bounded L ∧ L.headD 0≤8 ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=0 ∧
    U=4::W ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
    fiveResidual N=W++[16]

theorem phase44_five_zero_sources
    (L U : List Nat) (hL : bounded L)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0))
    (hLr : exitCarry L.reverse 0=0) (hLf : exitCarry L 0=0)
    (hU : bounded U) (hUne : U≠[]) (hUf : exitCarry U 0=1)
    (hport : U.headD 0=4 → exitCarry U.tail.reverse 1=0)
    (hmap : phase44AfterTwelve
      (N152CarrySeparation.NeutralRunInverse.aligned (5::L) 0 0)=U++[16]) :
    FiveZeroSources L U := by
  let N := N152CarrySeparation.NeutralRunInverse.aligned L 0 0
  have h5word :
      N152CarrySeparation.NeutralRunInverse.aligned (5::L) 0 0=10::N := by
    simpa only [N,hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 5 L 0 0
  have hmap10 : phase44AfterTwelve (10::N)=U++[16] := by
    simpa only [h5word] using hmap
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u W =>
    have hcat : 4::fiveResidual N=u::(W++[16]) := by
      simpa only [List.cons_append] using
        (phase44_ten_factor N hN).symm.trans hmap10
    have hu4 : u=4 := (List.cons.inj hcat).1.symm
    have hfull : fiveResidual N=W++[16] := (List.cons.inj hcat).2
    have hWr : exitCarry W.reverse 1=0 := by
      have hu : (u::W).headD 0=4 := by simpa only [List.headD_cons] using hu4
      simpa only [List.tail_cons] using hport hu
    have hW : bounded W := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    have hWf : exitCarry W 0=1 := by
      simpa only [exitCarry,hu4,Nat.reduceAdd,Nat.reduceDiv] using hUf
    have hWne : W≠[] := by
      intro hnil
      rw [hnil] at hWr
      change (1:Nat)=0 at hWr
      omega
    have hlength : N.length+1=W.length+1 := by
      simpa [fiveResidual,digits_length] using congrArg List.length hfull
    have hNne : N≠[] := by
      intro hnil
      rw [hnil] at hlength
      have hWlen : W.length=0 := by
        simp only [List.length_nil] at hlength
        omega
      exact hWne (List.length_eq_zero_iff.mp hWlen)
    have hN17 := five_residual_head_upper N W hN hWr hfull
    have hL8 := aligned_zero_source_upper L hL hLr hN17
    exact ⟨N,W,rfl,hN,hNne,hN17,hL,hL8,hLf,hLr,
      (by simp only [hu4]),hW,hWne,hWf,hWr,hfull⟩

abbrev FortyThreeFiveZeroTrace (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.headD 0=5 →
    exitCarry (Q 43).tail.tail.reverse 0=0 →
    ∃ U : List Nat,
      Q 45=8::U ∧ bounded U ∧ U≠[] ∧
      exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
      FiveZeroSources (Q 43).tail.tail U

/-- Preserve all established phase47 and phase43 source predicates.
The zero is the actual following reverse inlet0 outlet, not an
independently assigned pad. Both full suppliers identify the same U. -/
theorem returning_phase43_five_zero_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeFiveZeroTrace Q := by
  have hprior := returning_phase47_following_ports Q h
  have hkeep := hprior.1
  have hsrc := returning_phase33_twelve_phase43_sources Q h hkeep.1
  have hsources := hsrc.2.2.2.2.2.2
  have hsourcesKeep := hsources
  obtain ⟨hKf,U,h45,hU,hUne,hUr,hS⟩ := hsources
  obtain ⟨h47a,h47b,h47c,U1,h45p,hU1,hUne1,hUr1,hUf,
    h46p,h47p,hU0,hU3,hU4,hU5,hU7⟩ := hprior.2.2
  have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2
  subst U1
  obtain ⟨h33,h31,h37,h40,h4145,h4650,hinner,hpre,hterm,hlate,hcouple⟩ := hkeep
  obtain ⟨h37tail,hrows,h43head,hKr,h44head,h44r,h43word,h44word,
    hc1,hc2,hc3,hc4⟩ := hlate
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42word,h42map,
    h43f,h43r,h44aligned,h44map,h45map,h45word0,
    hU0b,hU0ne,hU0r,h45r,h46word⟩ := h4145
  have hnew : FortyThreeFiveZeroTrace Q := by
    intro hK5 hnext0
    obtain ⟨k,L,hK,hL,hk7,hc,hc3,hc4,hNal,hUfirst,hmap⟩ := hS
    have hk5 : k=5 := by
      simpa only [hK,List.headD_cons] using hK5
    subst k
    have hLr : exitCarry L.reverse 0=0 := by
      simpa only [hK,List.tail_cons] using hnext0
    have hLf : exitCarry L 0=0 := by
      simpa only [hK,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
    have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 0) := by
      intro x hx
      apply hb44 x
      rw [h44word]
      apply List.mem_cons_of_mem 12
      rw [hNal]
      exact List.mem_cons_of_mem _ hx
    have hfull : phase44AfterTwelve
        (N152CarrySeparation.NeutralRunInverse.aligned (5::L) 0 0)=U++[16] := by
      simpa only [hK] using hmap
    have hzero := phase44_five_zero_sources L U
      hL hN hLr hLf hU hUne hUf hU4 hfull
    refine ⟨U,h45,hU,hUne,hUr,hUf,?_⟩
    simpa only [hK,List.tail_cons] using hzero
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩

#print axioms phase44_five_zero_sources
#print axioms returning_phase43_five_zero_sources
end PhaseFortyThreeFiveZeroSources
end UniformCapLeftTailDynamics
