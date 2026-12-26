import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFourFollowingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFourTailUpper

/-! The actual phase43 second-cell4 arm gives incompatible bounds on
the SAME Q43 double tail. All complete accepted traces are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources PhaseThirtyNineFiveSixSources
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeFourFollowingSources PhaseFortyThreeFourTailUpper
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFourExclusion

private theorem four_row
    (p t y u k : Nat) (hr : FiveSixSecondRows p t y u k) (hk : k=4) :
    p=5 ∧ t=1 ∧ y=5 ∧ u=1 := by
  rcases hr with hr | hr | hr | hr | hr | hr <;> omega

abbrev FourExclusionTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
    FortyThreeSixSourceTrace Q ∧ FortyThreeFourFollowingTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    (Q 43).tail.headD 0≠4

/-- The six-row supplier fixes p5/t1/y5/u1 under k4. The complete
phase40/42 words give an upper bound8 on the actual Q43 double tail;
the complete phase44/47 supplier gives a lower bound9 on that same tail. -/
theorem returning_phase39_five_six_phase43_not_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FourExclusionTrace Q := by
  have hprior := returning_phase39_five_six_second_sources Q h hsix hp
  have hcap := returning_phase43_four_following_sources Q h
  have hkeep := hprior.1
  have hrows := hprior.2.2
  refine ⟨hcap.1,hcap.2.1,hcap.2.2.1,hcap.2.2.2.1,
    hcap.2.2.2.2,hrows,?_⟩
  intro hk4
  have hfour := four_row _ _ _ _ _ hrows hk4
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hlateRows,_,_,_,_,h43word,_⟩ := hlate
  have hrow := ffba_five_six_late_row ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hlateRows hsix
  let A := (Q 39).tail.tail
  let C := (Q 41).tail.tail
  let L := (Q 43).tail.tail
  let B := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  let N := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have hAr : exitCarry A.reverse 1=1 := hfour.2.1
  have hCr : exitCarry C.reverse 1=1 := hfour.2.2.2
  have h39head := ffba_five_six_word_of_head (Q 39) 11 hrow.1 (by decide)
  have h39tail := ffba_five_six_word_of_head (Q 39).tail 5 hfour.1 (by decide)
  have h39whole : Q 39=11::5::A :=
    h39head.trans (congrArg (List.cons 11) h39tail)
  have h41head := ffba_five_six_word_of_head (Q 41) 10 hrow.2.2.1 (by decide)
  have h41tail := ffba_five_six_word_of_head (Q 41).tail 5 hfour.2.2.1 (by decide)
  have h41whole : Q 41=10::5::C :=
    h41head.trans (congrArg (List.cons 10) h41tail)
  have h43tail := ffba_five_six_word_of_head (Q 43).tail 4 hk4 (by decide)
  have h43whole : Q 43=6::4::L :=
    h43word.trans (congrArg (List.cons 6) h43tail)
  obtain ⟨T,R,X,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hXdef,hX,
    h39,hXf,hXr,h40word,hrest⟩ := hkeep.2.2.1
  obtain ⟨hb40,hb41,hmap40,hrest40⟩ := hkeep.2.2.2.1
  obtain ⟨hEdges,U,hb42,hb43,hb44,hb45,h41f,h42word,hmap42,hrest42⟩ :=
    hkeep.2.2.2.2.1
  have h40base : Q 40=aligned (11::5::A) 0 1 :=
    h40word.trans (congrArg (fun W : List Nat => aligned W 0 1)
      (h39.symm.trans h39whole))
  have h40shape : Q 40=2::12::B := by
    apply h40base.trans
    simp only [aligned_cons,B,List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have h42base : Q 42=aligned (10::5::C) 1 1 :=
    h42word.trans (congrArg (fun W : List Nat => aligned W 1 1) h41whole)
  have h42shape : Q 42=1::12::N := by
    apply h42base.trans
    simp only [aligned_cons,N,List.reverse_cons,exit_append,exitCarry,hCr,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hB : bounded B := by
    intro a ha
    apply hb40 a
    rw [h40shape]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 12 ha)
  have hC : bounded C := by
    intro a ha
    apply hb41 a
    rw [h41whole]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 5 ha)
  have hN : bounded N := by
    intro a ha
    apply hb42 a
    rw [h42shape]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 12 ha)
  have hm40 : phase40Prefix (2::12::B)=(10::5::C)++[10] :=
    (congrArg phase40Prefix h40shape).symm.trans
      (hmap40.trans (congrArg (fun W : List Nat => W++[10]) h41whole))
  have hm42 : phase42Prefix (1::12::N)=(6::4::L)++[4] :=
    (congrArg phase42Prefix h42shape).symm.trans
      (hmap42.trans (congrArg (fun W : List Nat => W++[4]) h43whole))
  have hCupper := phase40_twelve_source_head_upper B C hB hm40
  have hupper := phase42_four_tail_head_upper C N L hC hN hCr hCupper rfl hm42
  obtain ⟨U45,h45,hU45,hUne,hUr,hUf,hsource⟩ := hcap.2.2.2.2 hk4
  obtain ⟨N44,W45,hN44word,hN44,hN44ne,hN44r,hN44upper,hLne,hlower,hsourceRest⟩ :=
    hsource
  change 9≤L.headD 0 at hlower
  exact (by decide : ¬((9:Nat)≤8)) (Nat.le_trans hlower hupper)

private theorem five_six_without_four
    (p t y u k : Nat) (hr : FiveSixSecondRows p t y u k) (hk : k≠4) :
    k=2 ∨ k=3 ∨ k=5 ∨ k=6 ∨ k=7 := by
  rcases hr with hr | hr | hr | hr | hr | hr <;> omega

/-- The explicit Q12/second9 branch retains its complete earlier/later
continuation and the complete new exclusion trace. No global claim follows. -/
theorem returning_phase12_two_second9_phase43_five_cells
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FourExclusionTrace Q ∧
      ((Q 43).tail.headD 0=2 ∨ (Q 43).tail.headD 0=3 ∨
        (Q 43).tail.headD 0=5 ∨ (Q 43).tail.headD 0=6 ∨
        (Q 43).tail.headD 0=7) := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hx := returning_phase39_five_six_phase43_not_four Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1
  exact ⟨ht,hx,five_six_without_four _ _ _ _ _ ht.2.2.1 hx.2.2.2.2.2.2⟩

#print axioms returning_phase39_five_six_phase43_not_four
#print axioms returning_phase12_two_second9_phase43_five_cells
end PhaseFortyThreeFourExclusion
end UniformCapLeftTailDynamics
