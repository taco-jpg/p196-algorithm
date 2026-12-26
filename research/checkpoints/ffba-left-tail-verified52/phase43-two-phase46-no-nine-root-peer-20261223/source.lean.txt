import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoPhaseFortySix
import Lean.PrivateName

/-! The actual phase46 neutral9 row is incompatible with the following
reverse-one outlet. The existing literal14/6 bridge is reused without
a new induction. Every previous physical predicate and full terminal
equation remains present; this is not a whole K2 exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSources PhaseFortyThreeSixLaterHeads
open PhaseFortyThreeTwoLaterHeads PhaseFortyThreeTwoSevenOpening
open PhaseFortyThreeTwoUniformFiltered PhaseFortyThreeTwoLateZero
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoTrailingSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeTwoZeroCarryHeads PhaseFortyThreeTwoPhaseFortyEightPullback
open PhaseFortyThreeTwoPhaseFortySix PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoPhaseFortySixNoNine

macro "ffba_two_phase46_shifted_nine_fourteen_bridge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeFiveFollowing.shifted_nine_fourteen_bridge))

private theorem phase46_nine_zero_factor
    (D : List Nat) (hD0 : exitCarry D.reverse 1=0) :
    phase46TenResidual (9::D)=
      0::List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
        (9::(digits D.reverse 1).reverse) := by
  have hrev : exitCarry (9::D).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hD0,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::D).reverse 1).reverse =
      9::(digits D.reverse 1).reverse := by
    simpa only [hD0,Nat.add_zero,Nat.reduceMod] using
      (ffba_twelve_nine_nine_reverse_digits_cons 9 D 1)
  simp only [phase46TenResidual,hhi,hrev,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,
    Nat.reduceDiv,Nat.zero_add]

/-- The complete residual forces the genuine following reverse-one
outlet. D and R may be empty in the statement; no extra width premise
or omitted terminal cell is introduced. -/
theorem phase46_nine_zero_following
    (D R : List Nat) (hD : bounded D) (hR : bounded R)
    (hD0 : exitCarry D.reverse 1=0)
    (hmap : phase46TenResidual (9::D)=0::R) :
    phase46TenResidual (9::D)=0::R ∧ exitCarry R.reverse 1=1 := by
  let F := List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    (9::(digits D.reverse 1).reverse)
  have hcat : 0::F=0::R := by
    simpa only [F] using (phase46_nine_zero_factor D hD0).symm.trans hmap
  have hF : F=R := (List.cons.inj hcat).2
  have hbridge : ShiftedNinePrefix.word (14::D.reverse) 6=10::R.reverse := by
    have hstep := ffba_two_phase46_shifted_nine_fourteen_bridge D hD
    change ShiftedNinePrefix.word (14::D.reverse) 6=10::F.reverse at hstep
    rw [hF] at hstep
    exact hstep
  have hsource : bounded (14::D.reverse) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx14|hxD
    · rcases hx14 with rfl
      decide
    · exact hD x (List.mem_reverse.mp hxD)
  have hsource0 : exitCarry (14::D.reverse) 0=0 := by
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hD0
  have htarget : bounded (ShiftedNinePrefix.word (14::D.reverse) 6) := by
    intro x hx
    rw [hbridge] at hx
    rcases List.mem_cons.mp hx with hx10|hxR
    · rcases hx10 with rfl
      decide
    · exact hR x (List.mem_reverse.mp hxR)
  have hone := ShiftedNinePrefix.source_zero_target_one
    (14::D.reverse) 6 hsource hsource0 htarget
  have hR1 : exitCarry R.reverse 1=1 := by
    simpa only [hbridge,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hone
  exact ⟨hmap,hR1⟩

/-- The surviving actual phase44/46 correlation. The sixth entry is
the actual following reverse-one outlet of the same P. -/
abbrev Phase46SurvivingRows (h rho a r p c : Nat) : Prop :=
  (h=10 ∧ rho=0 ∧ a=0 ∧ r=0 ∧ p=1 ∧ c=1) ∨
  (h=12 ∧ rho=1 ∧ a=5 ∧ r=0 ∧ p=6 ∧ c=0) ∨
  (h=17 ∧ rho=0 ∧ a=14 ∧ r=1 ∧ p=6 ∧ c=0)

private theorem phase46_surviving_row_join
    (h rho a r p c n u t q : Nat)
    (h44 : Phase44EarlierRows h rho a r p)
    (h46 : Phase46FirstRows p c n u t q) (hp4 : p≠4) :
    Phase46SurvivingRows h rho a r p c := by
  unfold Phase44EarlierRows at h44
  unfold Phase46FirstRows at h46
  unfold Phase46SurvivingRows
  omega

/-- Literal physical suffixes, with the original complete trace returned
separately. In particular the Q46 terminal14 is not removed. -/
abbrev TwoPhase46SurvivingPorts (Q : Nat → List Nat) : Prop :=
  (Q 47).tail.tail.headD 0=4 ∧
    exitCarry (Q 47).tail.tail.tail.reverse 1=1 ∧
    (Q 45).tail.tail.tail.headD 0≠4 ∧
    ((Q 45).tail.tail.tail.headD 0=1 ∨ (Q 45).tail.tail.tail.headD 0=6) ∧
    Phase46SurvivingRows ((Q 43).tail.tail.tail.headD 0)
      (exitCarry (Q 43).tail.tail.tail.tail.reverse 0)
      ((Q 44).tail.tail.tail.headD 0)
      (exitCarry (Q 44).tail.tail.tail.reverse 0)
      ((Q 45).tail.tail.tail.headD 0)
      (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)

/-- Consume the same retained witnesses once. Only the P4/O9/T0 row
is removed, and the whole input trace is returned unchanged. -/
theorem two_phase46_surviving_sources
    (Q : Nat → List Nat) (h46 : TwoPhase46EarlierTrace Q) :
    TwoPhase46EarlierTrace Q ∧ TwoPhase46SurvivingPorts Q := by
  have hkeep := h46
  obtain ⟨H,A,P,O,T,h43,h44,h45,hQ46,h47,
    hH,hHne,hA,hAne,hP,hPne,hO,hOne,hT,hTne,hHr,
    hPf,hPr,hTf,hTr,hAword,hres44,hOword,hTword,
    hAlen,hOlen,hTlen,h44rows,h46rows,hTports⟩ := h46
  have hPnot4 : P.headD 0≠4 := by
    intro hp4
    have hO9 : O.headD 0=9 := by
      rcases h46rows with hh|hh|hh <;> omega
    have hC0 : exitCarry O.tail.reverse 1=0 := by
      rcases h46rows with hh|hh|hh <;> omega
    have hT0 : T.headD 0=0 := by
      rcases h46rows with hh|hh|hh <;> omega
    have hR0 : exitCarry T.tail.reverse 1=0 := by
      rcases hTports with hh|hh <;> omega
    obtain ⟨o,D,hOcons⟩ := List.exists_cons_of_ne_nil hOne
    obtain ⟨t,R,hTcons⟩ := List.exists_cons_of_ne_nil hTne
    have ho9 : o=9 := by simpa only [hOcons,List.headD_cons] using hO9
    have ht0 : t=0 := by simpa only [hTcons,List.headD_cons] using hT0
    have hOshape : O=9::D := by simpa only [ho9] using hOcons
    have hTshape : T=0::R := by simpa only [ht0] using hTcons
    have hD : bounded D := by
      intro x hx
      apply hO x
      rw [hOshape]
      exact List.mem_cons_of_mem 9 hx
    have hR : bounded R := by
      intro x hx
      apply hT x
      rw [hTshape]
      exact List.mem_cons_of_mem 0 hx
    have hD0 : exitCarry D.reverse 1=0 := by
      simpa only [hOshape,List.tail_cons] using hC0
    have hmap : phase46TenResidual (9::D)=0::R := by
      simpa only [hOshape,hTshape] using hTword.symm
    have hraw := phase46_nine_zero_following D R hD hR hD0 hmap
    have hRzero : exitCarry R.reverse 1=0 := by
      simpa only [hTshape,List.tail_cons] using hR0
    omega
  have hPheads : P.headD 0=1 ∨ P.headD 0=6 := by
    rcases h46rows with hh|hh|hh <;> omega
  have hTfour : T.headD 0=4 := by
    rcases h46rows with hh|hh|hh <;> omega
  have hTnext : exitCarry T.tail.reverse 1=1 := by
    rcases hTports with hh|hh <;> omega
  have hrows := phase46_surviving_row_join
    (H.headD 0) (exitCarry H.tail.reverse 0)
    (A.headD 0) (exitCarry A.reverse 0)
    (P.headD 0) (exitCarry P.tail.reverse 1)
    (O.headD 0) (exitCarry O.tail.reverse 1)
    (T.headD 0) (exitCarry O.reverse 1)
    h44rows h46rows hPnot4
  have hports : TwoPhase46SurvivingPorts Q := by
    simpa only [TwoPhase46SurvivingPorts,h43,h44,h45,h47,List.tail_cons]
      using And.intro hTfour (And.intro hTnext
        (And.intro hPnot4 (And.intro hPheads hrows)))
  exact ⟨hkeep,hports⟩

/-- Keep the complete ten-predicate producer on the same Q and append
only the surviving actual ports. -/
theorem returning_phase43_two_phase46_no_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q ∧ TwoPhase46EarlierTrace Q ∧ TwoPhase46SurvivingPorts Q := by
  have hprior := returning_phase43_two_phase46_pullback Q h hsix hp hk2
  have hnew := two_phase46_surviving_sources Q hprior.2.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2.2,hnew.2⟩

/-- Preserve the original Q12 terminal2 and phase33 second9 premises
and every one of the eleven preceding result predicates. -/
theorem returning_phase12_two_second9_two_phase46_no_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q ∧ TwoPhase46EarlierTrace Q ∧ TwoPhase46SurvivingPorts Q := by
  have hprior := returning_phase12_two_second9_two_phase46_pullback Q h P hrow12 h9 hk2
  have hnew := two_phase46_surviving_sources Q hprior.2.2.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.2.2,hnew.2⟩

#print axioms phase46_nine_zero_following
#print axioms two_phase46_surviving_sources
#print axioms returning_phase43_two_phase46_no_nine
#print axioms returning_phase12_two_second9_two_phase46_no_nine
end PhaseFortyThreeTwoPhaseFortySixNoNine
end UniformCapLeftTailDynamics
