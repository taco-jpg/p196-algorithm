import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion

/-! The literal phase48 prefix11,9 forces a phase49 head4 with
following reverse inlet0 outlet0. The accepted head4 guard requires
the same outlet to be1. Every complete terminal4 word is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete PhaseThirtyThreeTwelveCoupledTrace
open PhaseFiftyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyEightElevenNineExclusion

def elevenNineResidual (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    (((9+exitCarry N.reverse 0)%10)::(digits N.reverse 0).reverse)

/-- The residual has the true forward inlet1 and reverse inlet0.
Its terminal coefficient2 and actual forward outlet remain literal. -/
theorem phase48_eleven_nine_factor
    (N : List Nat) (hN : bounded N) :
    phase48Prefix (11::9::N)=
      4::(1+exitCarry (9::N).reverse 0)::elevenNineResidual N := by
  have h9N : bounded (9::N) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hN x hx
  have hc : exitCarry (9::N).reverse 0≤1 :=
    exit_bound (9::N).reverse 0 (by decide)
      (fun x hx => h9N x (List.mem_reverse.mp hx))
  have hq : (11+exitCarry (9::N).reverse 0)/10=1 := by omega
  have hm : (11+exitCarry (9::N).reverse 0)%10=
      1+exitCarry (9::N).reverse 0 := by omega
  have hrev : exitCarry (11::9::N).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hd11 : digits (11::9::N).reverse 0=
      digits (9::N).reverse 0++[1+exitCarry (9::N).reverse 0] := by
    rw [List.reverse_cons,digits_append]
    change digits (9::N).reverse 0++[(11+exitCarry (9::N).reverse 0)%10]=
      digits (9::N).reverse 0++[1+exitCarry (9::N).reverse 0]
    rw [hm]
  have hhi11 : (digits (11::9::N).reverse 0).reverse=
      (1+exitCarry (9::N).reverse 0)::(digits (9::N).reverse 0).reverse := by
    rw [hd11]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
  have hhi9 : (digits (9::N).reverse 0).reverse=
      ((9+exitCarry N.reverse 0)%10)::(digits N.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase48Prefix,elevenNineResidual,hrev,hhi11,hhi9,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.zero_add,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

/-- The full terminal4 equation rules out an empty or singleton A.
For every longer A, its actual bounded tail gives the forced zero port. -/
theorem phase48_eleven_nine_following_zero
    (N A : List Nat) (hN : bounded N) (hA : bounded A)
    (hmap : phase48Prefix (11::9::N)=A++[4]) :
    A.headD 0=4 ∧ exitCarry A.tail.reverse 0=0 := by
  have h9N : bounded (9::N) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hN x hx
  have hc : exitCarry (9::N).reverse 0≤1 :=
    exit_bound (9::N).reverse 0 (by decide)
      (fun x hx => h9N x (List.mem_reverse.mp hx))
  have hfull :
      4::(1+exitCarry (9::N).reverse 0)::elevenNineResidual N=A++[4] :=
    (phase48_eleven_nine_factor N hN).symm.trans hmap
  cases A with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
    have hbad : 1+exitCarry (9::N).reverse 0=0 := by
      simpa only [List.nil_append,List.tail_cons,List.headD_cons,
        List.headD_nil] using hh
    exact False.elim (by omega)
  | cons a V =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hfull
    have ha : a=4 := by
      simpa only [List.cons_append,List.headD_cons] using hh.symm
    subst a
    cases V with
    | nil =>
      have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
      have hbad : 1+exitCarry (9::N).reverse 0=4 := by
        simpa only [List.cons_append,List.nil_append,List.tail_cons,
          List.headD_cons] using hh
      exact False.elim (by omega)
    | cons b T =>
      have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
      have hb : b=1+exitCarry (9::N).reverse 0 := by
        simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 4 (List.mem_cons_of_mem b hx))
      have hr : exitCarry T.reverse 0≤1 :=
        exit_bound T.reverse 0 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
      have hq : (b+exitCarry T.reverse 0)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      have htail : exitCarry (b::T).reverse 0=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hq
      exact ⟨rfl,by simpa only [List.tail_cons] using htail⟩

/-- The complete accepted Head12 and phase50 guard traces remain.
The contradiction uses the literal Q48 word and the same Q49 tail. -/
theorem returning_phase48_eleven_nine_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      ((Q 48).headD 0=11 → (Q 48).tail.headD 0≠9) := by
  have hprior := returning_phase50_head_exclusions Q h
  have hkeep := hprior.1
  have hhead := hprior.2
  have htrace := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges,U,h45word,hU,hUne,hUr,h45r,h46word,
    hb46,hb47,hb48,hb49,hb50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := htrace
  refine ⟨hkeep,hhead,?_⟩
  intro h11 h9
  have hwhole : Q 48=11::9::(Q 48).tail.tail := by
    cases hcase : Q 48 with
    | nil =>
      have hz : (0:Nat)=11 := by
        simpa only [hcase,List.headD_nil] using h11
      exact False.elim ((by decide : (0:Nat)≠11) hz)
    | cons a V =>
      have ha : a=11 := by
        simpa only [hcase,List.headD_cons] using h11
      have hVhead : V.headD 0=9 := by
        simpa only [hcase,List.tail_cons] using h9
      cases V with
      | nil =>
        have hz : (0:Nat)=9 := hVhead
        exact False.elim ((by decide : (0:Nat)≠9) hz)
      | cons b N =>
        have hb : b=9 := by
          simpa only [List.headD_cons] using hVhead
        subst a
        subst b
        rfl
  have hN : bounded (Q 48).tail.tail := by
    intro x hx
    apply hb48 x
    rw [hwhole]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 9 hx)
  have hmap : phase48Prefix (11::9::(Q 48).tail.tail)=Q 49++[4] :=
    (congrArg phase48Prefix hwhole).symm.trans h48map
  have hnew := phase48_eleven_nine_following_zero
    (Q 48).tail.tail (Q 49) hN hb49 hmap
  have hone : exitCarry (Q 49).tail.reverse 0=1 :=
    hhead.2.2.2.2.2.1 hnew.1
  exact (by decide : (0:Nat)≠1) (hnew.2.symm.trans hone)

#print axioms phase48_eleven_nine_factor
#print axioms phase48_eleven_nine_following_zero
#print axioms returning_phase48_eleven_nine_exclusion
end PhaseFortyEightElevenNineExclusion
end UniformCapLeftTailDynamics
