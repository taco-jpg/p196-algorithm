import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoOpeningRefinement
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoLaterHeads

/-! Refine the SAME K2 source when the actual phase49 head is seven.
Both complete parent traces remain. The phase46 residual fixes the
five possible actual W-head/following-carry pairs; the original
terminal16 equation then restricts the same early L head. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSources PhaseFortyThreeTwoOpeningRefinement
open PhaseFortyThreeTwoLaterHeads PhaseFortyThreeSixLaterHeads
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortyThreeSixSources
open PhaseThirtyNineFiveSixSources PhaseFiftyHeadExclusion
open PhaseFortySevenFollowingPorts PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoSevenOpening

abbrev TwoSevenFollowingRows (w q k : Nat) : Prop :=
  (w=4 ∧ q=1) ∨
  (w=5 ∧ q=0) ∨
  (w=5 ∧ q=1) ∨
  (w=6 ∧ q=0) ∨
  (w=6 ∧ q=1 ∧ k=0)

private theorem seven_reset_scalar
    (w q n u r z k : Nat)
    (hw4 : 4≤w) (hq : q≤1) (hu : u≤1)
    (hWreset : (w+q)/10=0)
    (hn : n=w%10+(w+q)%10)
    (hr : r=(n+u)/10)
    (hz : z=(n+1)%10+4+r)
    (hZreset : (z+k)/10=0) :
    w≤6 ∧ TwoSevenFollowingRows w q k := by
  have hwq9 : w+q≤9 := by omega
  have hw9 : w≤9 := by omega
  have hwm : w%10=w := Nat.mod_eq_of_lt (by omega)
  have hwqm : (w+q)%10=w+q := Nat.mod_eq_of_lt (by omega)
  have hnlinear : n=2*w+q := by
    rw [hwm,hwqm] at hn
    omega
  have hn18 : n≤18 := by omega
  have hz9 : z≤9 := by omega
  have hw6 : w≤6 := by
    by_cases hsmall : w≤6
    · exact hsmall
    · have hn14 : 14≤n := by omega
      have hnr : (n+u)/10=1 := by omega
      have hnm : (n+1)%10=n-9 := by omega
      rw [hnr] at hr
      rw [hnm] at hz
      omega
  have hfour : w=4 → q=1 := by
    intro hw
    by_cases hq1 : q=1
    · exact hq1
    · have hq0 : q=0 := by omega
      have hn8 : n=8 := by omega
      have hz13 : z=13+r := by
        simpa only [hn8,Nat.reduceAdd,Nat.reduceMod] using hz
      omega
  have hsix : w=6 → q=1 → k=0 := by
    intro hw hq1
    have hn13 : n=13 := by omega
    have hdiv : (13+u)/10=1 := by omega
    have hr1 : r=1 := by
      simpa only [hn13,hdiv] using hr
    have hzexact : z=9 := by
      simpa only [hn13,hr1,Nat.reduceAdd,Nat.reduceMod] using hz
    omega
  have hwcases : w=4 ∨ w=5 ∨ w=6 := by omega
  have hqcases : q=0 ∨ q=1 := by omega
  refine ⟨hw6,?_⟩
  rcases hwcases with h4|h5|h6
  · exact Or.inl ⟨h4,hfour h4⟩
  · rcases hqcases with h0|h1
    · exact Or.inr (Or.inl ⟨h5,h0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h5,h1⟩))
  · rcases hqcases with h0|h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h6,h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6,h1,hsix h6 h1⟩)))

/-- The complete accepted phase46 residual is retained. Every scalar
carry is the actual exit of the selected suffix. Empty W/N and an
empty output suffix are rejected only by the original source record. -/
theorem phase46_seven_low_suffix_opening
    (W V A : List Nat)
    (hW : bounded W) (hWne : W≠[])
    (hWr : exitCarry W.reverse 1=0)
    (hw4 : 4≤W.headD 0)
    (h46 : SixPhase46Sources W V A 1 0)
    (hAr : exitCarry A.tail.reverse 1=0) :
    SixPhase46Sources W V A 1 0 ∧
      W.headD 0≤6 ∧
      TwoSevenFollowingRows (W.headD 0)
        (exitCarry W.tail.reverse 1)
        (exitCarry A.tail.tail.reverse 1) := by
  have h46keep := h46
  obtain ⟨N,Z,hNword,hN,hNne,hVword,hAword,hZword,hZ,
    hZtwo,hZlen,hZf⟩ := h46
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons w P =>
    cases N with
    | nil => exact False.elim (hNne rfl)
    | cons n D =>
      cases Z with
      | nil =>
        have hbad : 2≤(0:Nat) := hZtwo
        exact False.elim (by omega)
      | cons z R =>
        have hP : bounded P := by
          intro x hx
          exact hW x (List.mem_cons_of_mem w hx)
        have hD : bounded D := by
          intro x hx
          exact hN x (List.mem_cons_of_mem n hx)
        let q := exitCarry P.reverse 1
        let u := exitCarry D.reverse 1
        let r := exitCarry (n::D).reverse 1
        let k := exitCarry R.reverse 1
        have hq : q≤1 := exit_bound P.reverse 1 (by decide)
          (fun x hx => hP x (List.mem_reverse.mp hx))
        have hu : u≤1 := exit_bound D.reverse 1 (by decide)
          (fun x hx => hD x (List.mem_reverse.mp hx))
        have hWreset : (w+q)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,q] using hWr
        have hn : n=w%10+(w+q)%10 := by
          have hh := congrArg (fun X : List Nat => X.headD 0)
            (hNword.trans (aligned_cons w P 0 1))
          simpa only [List.headD_cons,Nat.add_zero,q] using hh
        have hr : r=(n+u)/10 := by
          simp only [r,u,List.reverse_cons,exit_append,exitCarry]
        have hz : z=(n+1)%10+4+r := by
          have hh := congrArg (fun X : List Nat => X.headD 0) hZword
          simpa only [sixPhase46Residual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.reduceMul,
            Nat.reduceAdd,Nat.zero_add,Nat.add_zero,Nat.add_assoc,r] using hh
        have hAtail : A.tail=z::R := by
          simpa only [List.tail_cons] using congrArg List.tail hAword
        have hZreset : (z+k)/10=0 := by
          have hZr : exitCarry (z::R).reverse 1=0 := by
            simpa only [hAtail] using hAr
          simpa only [List.reverse_cons,exit_append,exitCarry,k] using hZr
        have hs := seven_reset_scalar w q n u r z k
          hw4 hq hu hWreset hn hr hz hZreset
        refine ⟨h46keep,hs.1,?_⟩
        simpa only [hAtail,List.headD_cons,List.tail_cons,q,k] using hs.2

private theorem opening_linear_bounds
    (l t w : Nat) (hw : w=2*l+t+4) :
    4≤w ∧ (w≤6 → l≤1 ∧ (l=1 → t=0)) := by
  omega

private theorem later_seven_reverse_zero
    (r a b z k : Nat) (hrows : TwoLaterRows r a b z k) (hz : z=7) :
    r=0 := by
  rcases hrows with hrow|hrow|hrow
  · exact hrow.1
  · exact hrow.1
  · have hz8 : z=8 := hrow.2.2.2.1
    exact False.elim ((by decide : (7:Nat)≠8) (hz.symm.trans hz8))

abbrev EarlyTwoSevenRows (a d n r l : Nat) : Prop :=
  (a=9 ∧ d=1 ∧ n=9 ∧ r=0 ∧ l=0) ∨
  (a=9 ∧ d=1 ∧ n=9 ∧ r=1 ∧ l=1) ∨
  (a=10 ∧ d=0 ∧ n=0 ∧ r=0 ∧ l=1)

private theorem early_rows_with_head_one
    (a d n r l : Nat) (hrows : EarlyTwoRows a d n r l) (hl : l≤1) :
    EarlyTwoSevenRows a d n r l := by
  rcases hrows with hrow|hrow|hrow|hrow|hrow|hrow
  · exact Or.inl hrow
  · exact Or.inr (Or.inl hrow)
  · exact Or.inr (Or.inr hrow)
  · have hl2 : l=2 := hrow.2.2.2.2
    omega
  · have hl3 : l=3 := hrow.2.2.2.2
    omega
  · have hl4 : l=4 := hrow.2.2.2.2
    omega

/-- This is literally the complete eight-field result of the later
parent, given a name without removing any original predicate. -/
abbrev TwoLaterCompleteTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ TwoActualTrace Q ∧
    TwoLaterActualTrace Q ∧
    TwoLaterRows (exitCarry (Q 47).tail.reverse 1)
      ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
      (exitCarry (Q 49).tail.reverse 0)

abbrev TwoSevenOpeningTrace (Q : Nat → List Nat) : Prop :=
  TwoOpeningRefinedTrace Q ∧ TwoLaterCompleteTrace Q ∧
    exitCarry (Q 47).tail.reverse 1=0 ∧
    TwoSevenFollowingRows ((Q 45).tail.tail.headD 0)
      (exitCarry (Q 45).tail.tail.tail.reverse 1)
      (exitCarry (Q 47).tail.tail.reverse 1) ∧
    (Q 45).tail.tail.headD 0≤6 ∧
    (Q 43).tail.tail.headD 0≤1 ∧
    ((Q 43).tail.tail.headD 0=1 →
      exitCarry (Q 43).tail.tail.tail.reverse 0=0) ∧
    EarlyTwoSevenRows ((Q 41).tail.tail.headD 0)
      (exitCarry (Q 41).tail.tail.tail.reverse 1)
      ((Q 42).tail.tail.headD 0)
      (exitCarry (Q 42).tail.tail.reverse 0)
      ((Q 43).tail.tail.headD 0)

/-- Conditional on the actual phase49 head7, preserve both complete
parent traces, their terminal10/4/16/14 maps, and the SAME W/L witnesses.
Only the early C10/d1/L2 row is newly removed from the opening parent. -/
theorem returning_phase43_two_phase49_seven_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2)
    (h49 : (Q 49).headD 0=7) :
    TwoSevenOpeningTrace Q := by
  have hopen := returning_phase43_two_opening_refined Q h hsix hp hk2
  have hlater : TwoLaterCompleteTrace Q :=
    returning_phase43_two_later_heads Q h hsix hp hk2
  have hports := hopen.2.2.2.2.2.2.1
  have hrows := hlater.2.2.2.2.2.2.2
  have h47r : exitCarry (Q 47).tail.reverse 1=0 :=
    later_seven_reverse_zero (exitCarry (Q 47).tail.reverse 1)
      ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
      (exitCarry (Q 49).tail.reverse 0) hrows h49
  have hLateActual := hlater.2.2.2.2.2.2.1
  obtain ⟨L,U,W,V,h43,hFollowing,hUword,h45,hW,hWne,hWf,hWr,
    hVword,hV,h46word,h47word,h46,h48,hActualRows⟩ := hLateActual
  have hportsLU : TwoOpeningPorts (2::L) U := by
    simpa only [h43,h45,List.tail_cons] using hports
  have hWformula :
      W.headD 0=2*L.headD 0+exitCarry L.tail.reverse 0+4 := by
    simpa only [hUword,List.tail_cons] using hportsLU.2.2.1
  have hlinear := opening_linear_bounds (L.headD 0)
    (exitCarry L.tail.reverse 0) (W.headD 0) hWformula
  have hraw := phase46_seven_low_suffix_opening W V (Q 47)
    hW hWne hWr hlinear.1 h46 h47r
  have hW6 : W.headD 0≤6 := hraw.2.1
  have hLbounds := hlinear.2 hW6
  have hWrows :
      TwoSevenFollowingRows ((Q 45).tail.tail.headD 0)
        (exitCarry (Q 45).tail.tail.tail.reverse 1)
        (exitCarry (Q 47).tail.tail.reverse 1) := by
    simpa only [h45,hUword,List.tail_cons] using hraw.2.2
  have hWphysical : (Q 45).tail.tail.headD 0≤6 := by
    simpa only [h45,hUword,List.tail_cons] using hW6
  have hLphysical : (Q 43).tail.tail.headD 0≤1 := by
    simpa only [h43,List.tail_cons] using hLbounds.1
  have hLport : (Q 43).tail.tail.headD 0=1 →
      exitCarry (Q 43).tail.tail.tail.reverse 0=0 := by
    simpa only [h43,List.tail_cons] using hLbounds.2
  have hEarlyActual := hopen.2.2.2.2.2.1
  obtain ⟨A0,B0,C0,N0,L0,U0,h39old,h40old,h41old,h42old,h43old,
    hA0,hB0,hC0,hN0,hL0,hAr0,hCr0,hCf0,hBword0,hNword0,
    hm40,hm42,hEarly,h44old,h45old,h46old,h47old,hFollowOld⟩ := hEarlyActual
  have hL0one : L0.headD 0≤1 := by
    simpa only [h43old,List.tail_cons] using hLphysical
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,P,n,D,hCword,hNword,
    hP,hD,hCexit,hn,hDword,hr,hEarlyRows⟩ := hEarly
  have hEarlySmall := early_rows_with_head_one a (exitCarry P.reverse 1)
    n (exitCarry N0.reverse 0) (L0.headD 0) hEarlyRows hL0one
  have hEarlyPhysical :
      EarlyTwoSevenRows ((Q 41).tail.tail.headD 0)
        (exitCarry (Q 41).tail.tail.tail.reverse 1)
        ((Q 42).tail.tail.headD 0)
        (exitCarry (Q 42).tail.tail.reverse 0)
        ((Q 43).tail.tail.headD 0) := by
    simpa only [h41old,h42old,h43old,hCword,hNword,
      List.tail_cons,List.headD_cons] using hEarlySmall
  exact ⟨hopen,hlater,h47r,hWrows,hWphysical,hLphysical,hLport,hEarlyPhysical⟩

/-- The original phase12 terminal2 premise and the full second9
continuation remain explicit. This refines only its actual K2/head7 arm. -/
theorem returning_phase12_two_second9_two_phase49_seven_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2)
    (h49 : (Q 49).headD 0=7) :
    SecondNineContinuationTrace Q ∧ TwoSevenOpeningTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase43_two_phase49_seven_opening Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2 h49⟩

#print axioms phase46_seven_low_suffix_opening
#print axioms returning_phase43_two_phase49_seven_opening
#print axioms returning_phase12_two_second9_two_phase49_seven_opening
end PhaseFortyThreeTwoSevenOpening
end UniformCapLeftTailDynamics
