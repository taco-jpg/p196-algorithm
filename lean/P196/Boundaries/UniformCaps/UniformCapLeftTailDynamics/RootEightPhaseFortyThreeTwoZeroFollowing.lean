import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoUniformFiltered
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFive

/-! Use the actual phase42 terminal4 residual to settle the remaining
K2 L-head0 following carry. The complete original K2 producer remains.
The general reversal identity is reused from its existing source. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSources PhaseFortyThreeTwoOpeningRefinement
open PhaseFortyThreeTwoSevenOpening PhaseFortyThreeTwoUniformFiltered
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoZeroFollowing

macro "ffba_two_zero_reverse_nine_residual" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFive
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroHeadFive.reverse_nine_residual))

private theorem phase42_nine_zero_factor
    (D : List Nat) (hD0 : exitCarry D.reverse 0=0) :
    phase42AfterTen (9::D)=
      0::List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
        (9::(digits D.reverse 0).reverse) := by
  have hrev : exitCarry (9::D).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hD0,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::D).reverse 0).reverse=
      9::(digits D.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      hD0,Nat.reduceAdd,Nat.reduceMod]
  simp only [phase42AfterTen,hhi,hrev,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]

/-- The terminal4 is literal. After reversal it resets inlet1 to0,
so the resulting port belongs to R.reverse at inlet0. No nonempty
hypothesis on D or R is added. -/
theorem phase42_nine_zero_following
    (D R : List Nat) (hD : bounded D) (hR : bounded R)
    (hmap : phase42AfterTen (9::D)=(0::R)++[4]) :
    phase42AfterTen (9::D)=(0::R)++[4] ∧
      exitCarry D.reverse 0=0 ∧ exitCarry R.reverse 0=1 := by
  have hh := congrArg (fun A : List Nat => A.headD 0) hmap
  have hrev : exitCarry (9::D).reverse 0=0 := by
    simpa only [phase42AfterTen,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceMod,
      Nat.zero_add] using hh
  have hD0 : exitCarry D.reverse 0=0 := by
    have hquot : (9+exitCarry D.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrev
    omega
  let F := List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    (9::(digits D.reverse 0).reverse)
  have hcat : 0::F=0::(R++[4]) := by
    simpa only [F,List.cons_append] using
      (phase42_nine_zero_factor D hD0).symm.trans hmap
  have hF : F=R++[4] := (List.cons.inj hcat).2
  have hshift :
      ShiftedNinePrefix.word D.reverse (2+exitCarry D 1)=(R++[4]).reverse :=
    (ffba_two_zero_reverse_nine_residual D (2+exitCarry D 1)).symm.trans
      (congrArg List.reverse hF)
  have htarget : bounded (ShiftedNinePrefix.word D.reverse
      (2+exitCarry D 1)) := by
    intro x hx
    rw [hshift] at hx
    have hm : x∈R++[4] := List.mem_reverse.mp hx
    rcases List.mem_append.mp hm with hxR|hx4
    · exact hR x hxR
    · have heq : x=4 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx4
      rcases heq with rfl
      decide
  have hreset := ShiftedNinePrefix.source_zero_target_one
    D.reverse (2+exitCarry D 1)
    (fun x hx => hD x (List.mem_reverse.mp hx)) hD0 htarget
  have hR0 : exitCarry R.reverse 0=1 := by
    simpa only [hshift,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,
      exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hreset
  exact ⟨hmap,hD0,hR0⟩

/-- In the original complete early table, L.head0 selects N.head9.
The saved predicate retains both full terminal10 and terminal4 maps. -/
theorem early_two_zero_following
    (B C N L : List Nat) (hN : bounded N) (hL : bounded L)
    (hsrc : EarlyTwoSources B C N L) (hzero : L.headD 0=0) :
    EarlyTwoSources B C N L ∧ exitCarry L.tail.reverse 0=1 := by
  have _ := hN
  have hsave := hsrc
  obtain ⟨h40,h42,hBne,hCne,hNne,hLne,hBC,hNL,hClo,hChi,
    hLfour,hLr,a,P,n,D,hCword,hNword,hP,hD,hCexit,hn,hDword,
    hNr,hrows⟩ := hsrc
  have hn9 : n=9 := by
    rcases hrows with hr|hr|hr|hr|hr|hr <;> omega
  cases L with
  | nil => exact False.elim (hLne rfl)
  | cons l R =>
    have hl0 : l=0 := hzero
    rcases hl0 with rfl
    have hR : bounded R := by
      intro x hx
      exact hL x (List.mem_cons_of_mem 0 hx)
    have hmap : phase42AfterTen (9::D)=(0::R)++[4] := by
      simpa only [hNword,hn9] using h42
    have hraw := phase42_nine_zero_following D R hD hR hmap
    exact ⟨hsave,hraw.2.2⟩

abbrev TwoZeroFollowingTrace (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.tail.headD 0+
      exitCarry (Q 43).tail.tail.tail.reverse 0=1 ∧
    (Q 45).tail.tail.headD 0=(Q 43).tail.tail.headD 0+5 ∧
    ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=6)

/-- Preserve the whole original K2 result. The actual L head is0 or1;
its following reverse0 outlet is respectively1 or0. The SAME W head
is therefore5 or6, and the previous W-head4 row is eliminated. -/
theorem returning_phase43_two_zero_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoUniformFilteredTrace Q ∧ TwoZeroFollowingTrace Q := by
  have hprior := returning_phase43_two_uniform_filtered Q h hsix hp hk2
  obtain ⟨hopen,hlater,h47r,hWrows,hW6,hLone,hOne,hEarlySmall⟩ := hprior.1
  have hports := hopen.2.2.2.2.2.2.1
  have hZero : (Q 43).tail.tail.headD 0=0 →
      exitCarry (Q 43).tail.tail.tail.reverse 0=1 := by
    intro hz
    have hactual := hopen.2.2.2.2.2.1
    obtain ⟨A,B,C,N,L,U,h39,h40,h41,h42,h43,hA,hB,hC,hN,hL,
      hAr,hCr,hCf,hBA,hNC,hm40,hm42,hEarly,h44,h45,h46,h47,
      hFollow⟩ := hactual
    have hL0 : L.headD 0=0 := by
      simpa only [h43,List.tail_cons] using hz
    have hraw := early_two_zero_following B C N L hN hL hEarly hL0
    simpa only [h43,List.tail_cons] using hraw.2
  have hsum : (Q 43).tail.tail.headD 0+
      exitCarry (Q 43).tail.tail.tail.reverse 0=1 := by
    clear hprior hopen hlater h47r hWrows hW6 hEarlySmall hports h hsix hp hk2
    by_cases hz : (Q 43).tail.tail.headD 0=0
    · have ht := hZero hz
      omega
    · have ho : (Q 43).tail.tail.headD 0=1 := by omega
      have ht := hOne ho
      omega
  have hformula : (Q 45).tail.tail.headD 0=
      2*(Q 43).tail.tail.headD 0+
        exitCarry (Q 43).tail.tail.tail.reverse 0+4 := hports.2.2.1
  have hW : (Q 45).tail.tail.headD 0=(Q 43).tail.tail.headD 0+5 := by
    clear hprior hopen hlater h47r hWrows hW6 hEarlySmall hports h hsix hp hk2
      hLone hOne hZero
    omega
  have hheads : (Q 45).tail.tail.headD 0=5 ∨
      (Q 45).tail.tail.headD 0=6 := by
    clear hprior hopen hlater h47r hWrows hW6 hEarlySmall hports h hsix hp hk2
      hOne hZero hsum hformula
    omega
  exact ⟨hprior,hsum,hW,hheads⟩

/-- The original terminal2 and second9 hypotheses and complete
continuation remain; no extra phase49 or L-head hypothesis is required. -/
theorem returning_phase12_two_second9_two_zero_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧
      TwoUniformFilteredTrace Q ∧ TwoZeroFollowingTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hnew := returning_phase43_two_zero_following Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2
  exact ⟨ht,hnew⟩

#print axioms phase42_nine_zero_following
#print axioms early_two_zero_following
#print axioms returning_phase43_two_zero_following
#print axioms returning_phase12_two_second9_two_zero_following
end PhaseFortyThreeTwoZeroFollowing
end UniformCapLeftTailDynamics
