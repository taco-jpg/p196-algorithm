import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! The actual K5/following-zero phase49 head4 arm is incompatible with
the complete phase44 terminal16. The forced leading neutral9 exposes an
exact shifted-nine word after reversing the entire remaining equation.
The accepted width-free carry theorem forces the SAME W-tail reverse1
outlet to be one, contradicting the accepted head4 outlet zero. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeFiveZeroSources PhaseFortyThreeFiveZeroRefinement
open PhaseFortyThreeFiveZeroHeadFour PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFiveZeroHeadFive

private theorem zero_residual_head
    (n r : Nat) (hn : n≤17) (he : (n+1)%10+r=0) :
    n=9 ∧ r=0 := by
  omega

private theorem reverse_nine_residual (D : List Nat) (p : Nat) :
    (List.zipWith (·+·) (digits D 1++[p])
      (9::(digits D.reverse 0).reverse)).reverse =
      ShiftedNinePrefix.word D.reverse p := by
  have hlen : (digits D 1++[p]).length =
      (9::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  unfold ShiftedNinePrefix.word
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

private theorem nine_residual_factor
    (D : List Nat) (hD0 : exitCarry D.reverse 0=0) :
    fiveResidual (9::D)=
      0::List.zipWith (·+·) (digits D 1++[8+exitCarry D 1])
        (9::(digits D.reverse 0).reverse) := by
  have hrev : exitCarry (9::D).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hD0,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::D).reverse 0).reverse=
      9::(digits D.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      hD0,Nat.reduceAdd,Nat.reduceMod]
  simp only [fiveResidual,hhi,hrev,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

/-- A zero target head determines the actual source head and reverse0
outlet. The complete terminal16 then forces reverse1 outlet one on the
literal target tail. The remaining source and target tails may be empty;
the accepted shifted-nine theorem handles those boundaries unchanged. -/
theorem five_residual_zero_head_reverse_one
    (N W : List Nat) (hN : bounded N) (hNne : N≠[])
    (hN17 : N.headD 0≤17) (hW : bounded W) (hWne : W≠[])
    (hW0 : W.headD 0=0) (hmap : fiveResidual N=W++[16]) :
    N.headD 0=9 ∧ exitCarry N.reverse 0=0 ∧
      exitCarry W.tail.reverse 1=1 := by
  cases N with
  | nil => exact False.elim (hNne rfl)
  | cons n D =>
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w R =>
      have hw0 : w=0 := hW0
      rcases hw0 with rfl
      have hn17 : n≤17 := hN17
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      have he : (n+1)%10+exitCarry (n::D).reverse 0=0 := by
        simpa only [fiveResidual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using hh
      have hrow := zero_residual_head n (exitCarry (n::D).reverse 0) hn17 he
      have hn9 : n=9 := hrow.1
      have hNr : exitCarry (n::D).reverse 0=0 := hrow.2
      rcases hn9 with rfl
      have hD0 : exitCarry D.reverse 0=0 := by
        have hq : (9+exitCarry D.reverse 0)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
        omega
      have hD : bounded D := by
        intro x hx
        exact hN x (List.mem_cons_of_mem 9 hx)
      have hR : bounded R := by
        intro x hx
        exact hW x (List.mem_cons_of_mem 0 hx)
      let F := List.zipWith (·+·) (digits D 1++[8+exitCarry D 1])
        (9::(digits D.reverse 0).reverse)
      have hcat : 0::F=0::(R++[16]) := by
        simpa only [F,List.cons_append] using
          (nine_residual_factor D hD0).symm.trans hmap
      have hF : F=R++[16] := (List.cons.inj hcat).2
      have hshift :
          ShiftedNinePrefix.word D.reverse (8+exitCarry D 1)=(R++[16]).reverse :=
        (reverse_nine_residual D (8+exitCarry D 1)).symm.trans
          (congrArg List.reverse hF)
      have htarget : ∀ x∈ShiftedNinePrefix.word D.reverse
          (8+exitCarry D 1), x≤18 := by
        intro x hx
        rw [hshift] at hx
        have hm : x∈R++[16] := List.mem_reverse.mp hx
        rcases List.mem_append.mp hm with hxR|hx16
        · exact hR x hxR
        · have heq : x=16 := by
            simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx16
          rcases heq with rfl
          decide
      have hreset := ShiftedNinePrefix.source_zero_target_one
        D.reverse (8+exitCarry D 1)
        (fun x hx => hD x (List.mem_reverse.mp hx)) hD0 htarget
      have hR1 : exitCarry R.reverse 1=1 := by
        simpa only [hshift,List.reverse_append,List.reverse_cons,
          List.reverse_nil,List.nil_append,List.singleton_append,
          exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hreset
      exact ⟨rfl,hNr,hR1⟩

/-- The accepted source predicate retains the actual forward0 outlet one
of W and the entire W++[16] map. Its own W is identified by U=4::W
before the incompatible following reverse1 outlet is applied. -/
theorem five_zero_head_four_impossible
    (L U W : List Nat) (hsrc : FiveZeroSources L U)
    (hUword : U=4::W) (hW0 : W.headD 0=0)
    (hWtail0 : exitCarry W.tail.reverse 1=0) : False := by
  obtain ⟨N,W0,hNword,hN,hNne,hN17,hL,hL8,hLf,hLr,
    hU0,hW,hWne,hWf,hWr,hmap⟩ := hsrc
  have hsame : W0=W := (List.cons.inj (hU0.symm.trans hUword)).2
  have hWzero : W0.headD 0=0 := by
    rw [hsame]
    exact hW0
  have hforced := five_residual_zero_head_reverse_one
    N W0 hN hNne hN17 hW hWne hWzero hmap
  have hWtail1 : exitCarry W.tail.reverse 1=1 := by
    simpa only [hsame] using hforced.2.2
  exact (by decide : (0:Nat)≠1) (hWtail0.symm.trans hWtail1)

abbrev FiveZeroHeadFiveTrace (Q : Nat → List Nat) : Prop :=
  FiveZeroHeadFourTrace Q ∧
    ((Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0 →
      FiveZeroRefinedWords Q ∧ (Q 49).headD 0=5)

/-- The entire accepted head4 producer is preserved. The contradiction
uses its literal Q45 double tail, the very same U and the original
complete phase44 map; the surviving phase49 head is exactly five. -/
theorem returning_phase39_five_six_phase49_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FiveZeroHeadFiveTrace Q := by
  have hprior := returning_phase39_five_six_phase49_four_following_zero
    Q h hsix hp
  refine ⟨hprior,?_⟩
  intro hk5 hnext0
  have hwords := hprior.1.2.2.2.2.2.2 hk5 hnext0
  have hwordsSaved := hwords
  obtain ⟨B,C,N,U,W,hCeq,hNword,hB,hC,hN,hCr,h40,h41,h42,h43,
    hm40,hm42,hrows,hL3,hL8,h45,hFive,hUword,hW,hWne,hWf,hWr,
    h44,h46,h47,h48,hmap48,hA15,hZrows,h49port⟩ := hwords
  have hWactual : (Q 45).tail.tail=W := by
    simp only [h45,hUword,List.tail_cons]
  have hnot4 : (Q 49).headD 0≠4 := by
    intro h494
    have hzero := hprior.2 hk5 hnext0 h494
    have hhead : W.headD 0=0 := by
      simpa only [hWactual] using hzero.2.1
    have htail : exitCarry W.tail.reverse 1=0 := by
      simpa only [hWactual] using hzero.2.2.1
    exact five_zero_head_four_impossible (Q 43).tail.tail U W
      hFive hUword hhead htail
  exact ⟨hwordsSaved,Or.resolve_left hZrows hnot4⟩

/-- The original phase12 terminal2 and phase33 second9 premises remain
explicit, and the complete second9 continuation is returned unchanged.
This excludes only phase49 head4 in the actual K5/following-zero arm. -/
theorem returning_phase12_two_second9_five_zero_head_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FiveZeroHeadFiveTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase39_five_six_phase49_five Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1⟩

#print axioms five_residual_zero_head_reverse_one
#print axioms five_zero_head_four_impossible
#print axioms returning_phase39_five_six_phase49_five
#print axioms returning_phase12_two_second9_five_zero_head_five
end PhaseFortyThreeFiveZeroHeadFive
end UniformCapLeftTailDynamics
