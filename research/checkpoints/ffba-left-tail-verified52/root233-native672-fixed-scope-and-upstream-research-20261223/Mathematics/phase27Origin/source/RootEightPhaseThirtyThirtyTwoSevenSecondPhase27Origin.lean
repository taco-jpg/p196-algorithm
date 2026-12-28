import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixOneOneElevenZeroObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical

/-! The phase28 compatibility construction is not the actual physical predecessor.
The true phase27 aligned source and complete phase25/26 maps rule out the
constructed leading word 3,3,2,2. The proof reuses the accepted non-nine cell
uniqueness theorem and the existing four-cell phase26 obstruction. No new
finite prefix search is performed. The whole c7 parent is retained; other
phase28 predecessor prefixes and recursive reachability remain unresolved.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting N76UniformCapGluing N76LiteralBridge
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixOneOneElevenZeroObstruction
open PhaseThirtyThirtyTwoSevenSecondBoundaryPhase28
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondPhase27Origin

private theorem aligned_known_nonnine_cell
    (A Z : List Nat) (l h a r : Nat)
    (hA : bounded A) (hl : l≤1) (hh : h≤1)
    (ha : a≤18) (hr : r≤1)
    (hPort : exitCarry A.reverse h=(a+r)/10)
    (hWord : aligned A l h=((a+l)%10+(a+r)%10)::Z)
    (hNotNine : (a+l)%10+(a+r)%10≠9) :
    ∃ T, A=a::T ∧ bounded T ∧ exitCarry T.reverse h=r ∧
      Z=aligned T ((a+l)/10) h := by
  cases A with
  | nil =>
    simp [aligned,digits] at hWord
  | cons x T =>
    have hx : x≤18 := hA x (by simp)
    have hT : bounded T := by
      intro y hy
      exact hA y (List.mem_cons_of_mem x hy)
    have hTr : exitCarry T.reverse h≤1 :=
      exit_bound T.reverse h hh
        (fun y hy => hT y (List.mem_reverse.mp hy))
    have hPort' : (x+exitCarry T.reverse h)/10=(a+r)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hPort
    have hParts := List.cons.inj ((aligned_cons x T l h).symm.trans hWord)
    have hUnique := nonnine_cell_unique x a l (exitCarry T.reverse h) r
      hx ha hl hTr hr hPort' hParts.1
      (by
        intro he
        exact hNotNine (hParts.1.symm.trans he))
    rcases hUnique with ⟨hxEq,hTail⟩
    subst x
    exact ⟨T,rfl,hT,hTail,hParts.2.symm⟩

theorem aligned_three_three_two_two_pullback
    (A D : List Nat) (j : Nat)
    (hA : bounded A) (hj : j≤1)
    (hAr : exitCarry A.reverse j=0)
    (hWord : aligned A 1 j=3::3::2::2::D) :
    ∃ C, bounded C ∧ A=1::1::11::0::C ∧
      exitCarry C.reverse j=1 ∧ D=aligned C 0 j := by
  obtain ⟨A1,hAword,hA1,hA1r,hD1⟩ :=
    aligned_known_nonnine_cell A (3::2::2::D) 1 j 1 0
      hA (by decide) hj (by decide) (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hAr)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hWord)
      (by decide)
  obtain ⟨A2,hA1word,hA2,hA2r,hD2⟩ :=
    aligned_known_nonnine_cell A1 (2::2::D) 0 j 1 1
      hA1 (by decide) hj (by decide) (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hA1r)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hD1.symm)
      (by decide)
  obtain ⟨A3,hA2word,hA3,hA3r,hD3⟩ :=
    aligned_known_nonnine_cell A2 (2::D) 0 j 11 0
      hA2 (by decide) hj (by decide) (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hA2r)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hD2.symm)
      (by decide)
  obtain ⟨C,hA3word,hC,hCr,hD4⟩ :=
    aligned_known_nonnine_cell A3 D 1 j 0 1
      hA3 (by decide) hj (by decide) (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hA3r)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hD3.symm)
      (by decide)
  refine ⟨C,hC,?_,hCr,?_⟩
  · rw [hAword,hA1word,hA2word,hA3word]
  · simpa only [Nat.reduceAdd,Nat.reduceDiv] using hD4

theorem phase25_phase27_three_three_two_two_impossible
    (X A D : List Nat)
    (hX : bounded X) (hG : bounded (aligned X 0 0))
    (hXr : exitCarry X.reverse 0=0)
    (hA : bounded A) (hAr : exitCarry A.reverse 1=0)
    (h26 : paddedScan (aligned X 0 0) 0 0 0 8=A++[16])
    (h28 : aligned A 1 1=3::3::2::2::D) : False := by
  obtain ⟨C,hC,hAword,hCr,hD⟩ :=
    aligned_three_three_two_two_pullback A D 1 hA (by decide) hAr h28
  apply phase26_one_one_eleven_zero_impossible X C hX hG hXr
  simpa only [hAword] using h26

theorem returning_phase28_not_three_three_two_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (D : List Nat) (h28word : Q 28=3::3::2::2::D) : False := by
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have hA : bounded (Q 27) := h27.1
  have hAr : exitCarry (Q 27).reverse 1=0 := h27.2.2.2.1
  have h28 : Q 28=aligned (Q 27) 1 1 := h27.2.2.2.2.1
  have h25 := h 25 (by decide)
  change Accept (leftFrame (tableFrame 25) 0 4 8)
    (Q 25++[4,4]) (Q 26++[8,8]) at h25
  have hX : bounded (Q 25) := by
    intro x hx
    exact h25.1 x (List.mem_append_left _ hx)
  obtain ⟨h26word,hXf,hXr⟩ := phase25_four_prefix (Q 25) (Q 26) h25
  have h26 := h 26 (by decide)
  change Accept (leftFrame (tableFrame 26) 0 8 16)
    (Q 26++[8,8]) (Q 27++[16,16]) at h26
  have hG : bounded (Q 26) := by
    intro x hx
    exact h26.1 x (List.mem_append_left _ hx)
  have hG' : bounded (aligned (Q 25) 0 0) := by
    rw [←h26word]
    exact hG
  have h26map := (phase26_eight_prefix (Q 26) (Q 27) h26).1
  have hMap : paddedScan (aligned (Q 25) 0 0) 0 0 0 8=Q 27++[16] := by
    simpa only [phase26Prefix,paddedScan,h26word] using h26map
  exact phase25_phase27_three_three_two_two_impossible (Q 25) (Q 27) D
    hX hG' hXr hA hAr hMap (h28.symm.trans h28word)

theorem returning_phase28_not_constructed_predecessor
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (K : List Nat) :
    Q 28≠c7Phase28Predecessor K := by
  intro hEq
  apply returning_phase28_not_three_three_two_two Q h (3::3::3::9::K)
  simpa only [c7Phase28Predecessor,List.cons_append,List.nil_append] using hEq

abbrev C7SecondPhase27OriginTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondBoundaryPhase28Trace Q B ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    (∀ D : List Nat, Q 28≠3::3::2::2::D) ∧
    (∀ K : List Nat, Q 28≠c7Phase28Predecessor K)

theorem returning_phase31_c7_phase27_origin
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondPhase27OriginTrace Q B := by
  exact ⟨returning_phase31_c7_boundary_phase28 Q h B h33,
    returning_phase27_thirty_one_prefix Q h (Q 27) rfl,
    fun D hEq => returning_phase28_not_three_three_two_two Q h D hEq,
    fun K => returning_phase28_not_constructed_predecessor Q h K⟩

#print axioms aligned_three_three_two_two_pullback
#print axioms phase25_phase27_three_three_two_two_impossible
#print axioms returning_phase28_not_three_three_two_two
#print axioms returning_phase28_not_constructed_predecessor
#print axioms returning_phase31_c7_phase27_origin
end PhaseThirtyThirtyTwoSevenSecondPhase27Origin
end UniformCapLeftTailDynamics
