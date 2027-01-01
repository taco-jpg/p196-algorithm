import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenTwoOpening

/-! The actual K7 phase41 second7 and following reverse1 outlet0 retain
the complete phase42 terminal4 map. Its literal residual begins at least5.
This gives a shorter exclusion of the old phase49-head2 opening rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyOneFortyFiveComplete PhaseThirtyThreeTwelveFortyFiveHeads
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyNineFiveSixSources
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenTwoOpening
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenPhaseFortyTwoLower

def phase42AfterFifteen (N : List Nat) : List Nat :=
  List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])
    ((5+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)

private theorem phase42_one_fifteen_factor
    (N : List Nat) (hNr : exitCarry N.reverse 0≤1) :
    phase42Prefix (1::15::N)=6::7::phase42AfterFifteen N := by
  have hc : exitCarry N.reverse 0=0 ∨ exitCarry N.reverse 0=1 := by omega
  rcases hc with hc | hc
  all_goals
    have hone := ffba_twelve_nine_nine_reverse_digits_cons 1 (15::N) 0
    have hfifteen := ffba_twelve_nine_nine_reverse_digits_cons 15 N 0
    unfold phase42Prefix phase42AfterFifteen
    rw [hone,hfifteen]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- Nonemptiness comes from the actual source forward outlet. The full
terminal4 equation is canceled before extracting any residual head. -/
theorem phase42_seven_tail_lower
    (C N L : List Nat) (hCf : exitCarry C 0=1) (hN : bounded N)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (hmap : phase42Prefix (1::15::N)=(6::7::L)++[4]) :
    C≠[] ∧ N≠[] ∧ L≠[] ∧
      phase42AfterFifteen N=L++[4] ∧
      N.length=C.length ∧ L.length=N.length ∧ 5≤L.headD 0 := by
  have hCne : C≠[] := by
    intro hn
    have hz : (0:Nat)=1 := by simpa only [hn,exitCarry] using hCf
    omega
  have hNlen : N.length=C.length := by
    simp only [hNword,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
  have hNne : N≠[] := by
    intro hn
    apply hCne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hNlen.symm
  have hNr : exitCarry N.reverse 0≤1 :=
    exit_bound N.reverse 0 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
  have hcons : 6::7::phase42AfterFifteen N=6::7::(L++[4]) := by
    simpa only [List.cons_append] using
      (phase42_one_fifteen_factor N hNr).symm.trans hmap
  have hres : phase42AfterFifteen N=L++[4] :=
    (List.cons.inj (List.cons.inj hcons).2).2
  have hLlen : L.length=N.length := by
    have hh := congrArg List.length hres
    simp only [phase42AfterFifteen,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  have hLne : L≠[] := by
    intro hn
    apply hNne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hLlen.symm
  have hlower : 5≤L.headD 0 := by
    cases N with
    | nil => exact False.elim (hNne rfl)
    | cons n T =>
      cases L with
      | nil => exact False.elim (hLne rfl)
      | cons l R =>
        have hh := congrArg (fun A : List Nat => A.headD 0) hres
        have he : (n+1)%10+(5+exitCarry (n::T).reverse 0)=l := by
          simpa only [phase42AfterFifteen,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons] using hh
        change 5≤l
        omega
  exact ⟨hCne,hNne,hLne,hres,hNlen,hLlen,hlower⟩

abbrev SevenPhase42LowerTrace (Q : Nat → List Nat) : Prop :=
  ∃ C N L : List Nat,
    Q 41=10::7::C ∧ C=(Q 41).tail.tail ∧
    C≠[] ∧ exitCarry C 0=1 ∧ exitCarry C.reverse 1=0 ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
    bounded N ∧ N≠[] ∧ Q 42=1::15::N ∧
    Q 43=6::7::L ∧ bounded L ∧ L≠[] ∧
    phase42Prefix (Q 42)=(Q 43)++[4] ∧
    phase42AfterFifteen N=L++[4] ∧
    N.length=C.length ∧ L.length=N.length ∧ 5≤L.headD 0 ∧
    5≤(Q 43).tail.tail.headD 0

private theorem seven_actual_phase42_lower
    (Q : Nat → List Nat) (hPrior : SevenContinuationTrace Q)
    (hsix : (Q 37).tail.headD 0=6) : SevenPhase42LowerTrace Q := by
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hPrior
  obtain ⟨h39,h39r,h41seven,h41r,L,U,W,V,c,hQ43,hL,hLne,hRest⟩ := hActual
  have hLate : TwelveLateTrace Q := hHead12.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hLateFirst,hLateRows,hLateRest⟩ := hLate
  have hHeads := ffba_five_six_late_row ((Q 37).tail.headD 0)
    ((Q 39).headD 0) (exitCarry (Q 39).tail.reverse 1)
    ((Q 40).headD 0) (exitCarry (Q 40).reverse 1)
    ((Q 41).headD 0) (exitCarry (Q 41).tail.reverse 1)
    ((Q 42).headD 0) (exitCarry (Q 42).reverse 0) hLateRows hsix
  have h41ten := ffba_five_six_word_of_head (Q 41) 10 hHeads.2.2.1 (by decide)
  have h41tail := ffba_five_six_word_of_head (Q 41).tail 7 h41seven (by decide)
  let C := (Q 41).tail.tail
  have hQ41 : Q 41=10::7::C :=
    h41ten.trans (congrArg (fun A : List Nat => 10::A) h41tail)
  have h4145 : FortyOneFortyFiveTrace Q := hHead12.2.2.2.2.1
  obtain ⟨hEdges,U45,hb42,hb43,hb44,hb45,h41f,h42aligned,hmap42,hRemainder⟩ :=
    h4145
  have hCf : exitCarry C 0=1 := by
    simpa only [hQ41,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h41f
  have hCr : exitCarry C.reverse 1=0 := h41r
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have h7r : exitCarry (7::C).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hCr,
      Nat.reduceAdd,Nat.reduceDiv]
  have h7aligned :
      N152CarrySeparation.NeutralRunInverse.aligned (7::C) 1 1=15::N := by
    simpa only [hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,N]
      using aligned_cons 7 C 1 1
  have h42whole : Q 42=N152CarrySeparation.NeutralRunInverse.aligned
      (10::7::C) 1 1 := by simpa only [hQ41] using h42aligned
  have hQ42 : Q 42=1::15::N := by
    have hh := h42whole.trans (aligned_cons 10 (7::C) 1 1)
    simpa only [h7r,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,h7aligned] using hh
  have hN : bounded N := by
    intro x hx
    apply hb42 x
    rw [hQ42]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 15 hx)
  have hfull : phase42Prefix (1::15::N)=(6::7::L)++[4] := by
    simpa only [hQ42,hQ43] using hmap42
  have hnew := phase42_seven_tail_lower C N L hCf hN rfl hfull
  have hLiteral : 5≤(Q 43).tail.tail.headD 0 := by
    simpa only [hQ43,List.tail_cons] using hnew.2.2.2.2.2.2
  exact ⟨C,N,L,hQ41,rfl,hnew.1,hCf,hCr,rfl,hN,hnew.2.1,hQ42,
    hQ43,hL,hLne,hmap42,hnew.2.2.2.1,hnew.2.2.2.2.1,
    hnew.2.2.2.2.2.1,hnew.2.2.2.2.2.2,hLiteral⟩

/-- This earlier lower bound is generic for the same K7 producer. -/
theorem returning_phase43_seven_phase42_lower
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q := by
  have hkeep := returning_phase43_seven_later_sources Q h hsix hp hk7
  exact ⟨hkeep,seven_actual_phase42_lower Q hkeep hsix⟩

/-- The old opening trace bounds the same actual L head by0 or4.
The complete earlier phase42 map rules out both values. -/
theorem seven_two_opening_impossible
    (Q : Nat → List Nat) (hPrior : SevenContinuationTrace Q)
    (hOpening : SevenTwoOpeningTrace Q)
    (hsix : (Q 37).tail.headD 0=6) : False := by
  have hLower := seven_actual_phase42_lower Q hPrior hsix
  obtain ⟨C,N,L,h41,hC,hCne,hCf,hCr,hN,hNb,hNne,h42,h43,hL,hLne,
    hmap,hres,hNC,hLN,hLowerL,hLowerQ⟩ := hLower
  obtain ⟨L0,M0,W0,N0,Z0,Y0,H0,h43old,h45,h46,h47,h48,h49,
    h44raw,h46raw,h48raw,hFirst,hRest⟩ := hOpening
  omega

/-- The entire K7 producer and new earlier map remain with the exclusion. -/
theorem returning_phase43_seven_phase49_ne_two_earlier
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2 := by
  have hkeep := returning_phase43_seven_phase42_lower Q h hsix hp hk7
  refine ⟨hkeep.1,hkeep.2,?_⟩
  intro h2
  have hOpening := returning_phase43_seven_two_opening Q h hsix hp hk7 h2
  exact seven_two_opening_impossible Q hOpening.1 hOpening.2 hsix

theorem returning_phase12_two_second9_seven_phase49_ne_two_earlier
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2 := by
  have hkeep := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hsix : (Q 37).tail.headD 0=6 := hkeep.1.2.1.2.2.1
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 := hkeep.2.2.2.2.1
  exact ⟨hkeep,returning_phase43_seven_phase49_ne_two_earlier Q h hsix hp hk7⟩

#print axioms phase42_seven_tail_lower
#print axioms returning_phase43_seven_phase42_lower
#print axioms seven_two_opening_impossible
#print axioms returning_phase43_seven_phase49_ne_two_earlier
#print axioms returning_phase12_two_second9_seven_phase49_ne_two_earlier
end PhaseFortyThreeSevenPhaseFortyTwoLower
end UniformCapLeftTailDynamics
