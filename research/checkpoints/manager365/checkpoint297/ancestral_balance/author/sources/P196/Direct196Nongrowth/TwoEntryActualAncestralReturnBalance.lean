import P196.Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
import P196.Direct196Nongrowth.TwoEntryActualThirdBranchHistory

/-! SOURCE_ONLY_UNCOMPILED. The same q3=1/q4=17 actual witness carries
its complete genuine earlier words into the least first-return and the
unchanged post-return alternatives. No row is reselected, no later band
is assumed, and no surviving branch is excluded. -/
namespace Direct196Nongrowth.TwoEntryActualAncestralReturnBalance
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
set_option autoImplicit false
set_option Elab.async false

def SameAncestralWords
    (tau W : Nat) (w v u rho a : Nat → Nat) (L : Nat) : Prop :=
  6 ≤ W ∧ 5 ≤ L ∧ 100 ≤ tau - 4 ∧ L + 1 = W ∧
  Canonical (orbit 196 tau) w W ∧
  Canonical (orbit 196 (tau - 1)) v W ∧
  step (orbit 196 (tau - 1)) = orbit 196 tau ∧
  SameIncomingDigits v w W W ∧
  SixZeroEighteenPorts (columnSum v W) W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v W) 3) ∧
  TwelveOneSeventeenDigits w W ∧
  Canonical (orbit 196 (tau - 2)) u W ∧
  step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
  SameIncomingDigits u v W W ∧
  ThreeZeroNinePorts (columnSum u W) W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u W) 3) ∧
  SixZeroEighteenDigits v W ∧
  columnSum v W 3 = 10 ∧ carry (columnSum v W) 4 = 1 ∧
  carry (columnSum v W) (W - 4) = 0 ∧
  columnSum v W 4 = 8 ∧ carry (columnSum v W) 5 = 0 ∧
  carry (columnSum v W) (W - 5) = 0 ∧
  columnSum u W 3 = 5 ∧ carry (columnSum u W) 4 = 0 ∧
  carry (columnSum u W) (W - 4) = 0 ∧
  columnSum u W 4 = 4 ∧ carry (columnSum u W) 5 = 0 ∧
  carry (columnSum u W) (W - 5) = 0 ∧
  Canonical (orbit 196 (tau - 3)) rho W ∧
  step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
  SameIncomingDigits rho u W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum rho W) 3) ∧
  Canonical (orbit 196 (tau - 4)) a L ∧
  step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) ∧
  SameIncomingDigits a rho L W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
  carry (columnSum rho W) W = 0 ∧ carry (columnSum a L) L = 1 ∧
  Forced11922Ports W (columnSum rho W) ∧
  Growing1018Ports L (columnSum a L)

def AncestralCutStart (W : Nat) (rho u v : Nat → Nat) : Prop :=
  WeightedCut rho u v 3 = 5 ∧
  WeightedCut rho u v 4 = 1 ∧
  WeightedCut rho u v 5 = 0 ∧
  WeightedCut rho u v (W - 3) = 1 ∧
  WeightedCut rho u v (W - 4) = 0 ∧
  WeightedCut rho u v (W - 5) = 0

def ActualAncestralReturns (t P : Nat) (d p g : Nat → Nat) : Prop :=
  ActualThirdBranchHistory t P d p g ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
    (columnSum w W 3 = 1 →
      columnSum w W 4 = 17 ∧
      carry (columnSum w W) 4 = 0 ∧
      carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 3) = 0 ∧
      carry (columnSum w W) (W - 4) = 1 ∧
      GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
      GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
      columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
      p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9) ∧
    (columnSum w W 3 = 1 →
      Actual12117117Ancestry (t - 5) W w ∧
      ∃ v u rho a L,
        SameAncestralWords (t - 5) W w v u rho a L ∧
        ThreeNongrowingHistory W
          (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) ∧
        AncestralCutStart W (columnSum rho W) (columnSum u W) (columnSum v W) ∧
        AncestralIn W P (columnSum rho W) (columnSum u W) (columnSum v W)
          (columnSum w W) (columnSum d P) p 4 = 31 ∧
        AncestralOut W P (columnSum rho W) (columnSum u W) (columnSum v W)
          (columnSum w W) (columnSum d P) p 4 = 15 ∧
        ∃ k r, 1 ≤ k ∧ 5 ≤ 3 + k ∧ 3 + k ≤ (P - 1) / 2 ∧
          GrowingCoupledLowExit W P (columnSum w W) (columnSum d P) p g (3 + k) ∧
          (∀ i, i < k →
            GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g (3 + i)) ∧
          AncestralReturnData W P
            (columnSum rho W) (columnSum u W) (columnSum v W)
            (columnSum w W) (columnSum d P) p g (3 + k) r)

theorem retained_actual_ancestral_words
    (tau W : Nat) (w : Nat → Nat)
    (history : Actual12117117Ancestry tau W w) :
    Actual12117117Ancestry tau W w ∧
    ∃ v u rho a L,
      SameAncestralWords tau W w v u rho a L ∧
      ThreeNongrowingHistory W
        (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) ∧
      AncestralCutStart W (columnSum rho W) (columnSum u W) (columnSum v W) := by
  have original := history
  rcases history with
    ⟨old, _q3, _q4,
      v, V, hv, stepV, mapV, vports, vmem, qdigits,
      u, U, hu, stepU, mapU, uports, umem, vdigits,
      widthV, widthU, hU,
      v3, vl4, vb4, v4, vl5, vb5, u3, ul4, ub4, u4, ul5, ub5,
      rho, M, hr, stepR, mapR, rmem,
      a, L, ha, stepA, mapA, amem,
      htime, hL, rend, widthR, aend, widthA, rports, aports⟩
  subst V
  subst U
  subst M
  have hw : Canonical (orbit 196 tau) w W := old.1
  have ng : ThreeNongrowingHistory W
      (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) :=
    ⟨NormalizationBridge.canonical_admissible _ _ _ hr,
      NormalizationBridge.canonical_admissible _ _ _ hu,
      NormalizationBridge.canonical_admissible _ _ _ hv,
      NormalizationBridge.canonical_admissible _ _ _ hw,
      rend, uports.2.2.1, vports.2.2.1,
      mapR.columns, mapU.columns, mapV.columns⟩
  have vcopy := vports
  have ucopy := uports
  have rcopy := rports
  rcases vcopy with ⟨_vw, _vz, _ve, _v0, _vl1, _vb1, _v1,
    _vl2, _vb2, _v2, vl3, vb3⟩
  rcases ucopy with ⟨_uw, _uz, _ue, _u0, _ul1, _ub1, _u1,
    _ul2, _ub2, _u2, ul3, ub3⟩
  rcases rcopy with ⟨_r0, _r1, _r2, _r3, _r4,
    _rl1, _rl2, rl3, rl4, rl5, _rb1, _rb2, rb3, rb4, rb5⟩
  have anchored : AncestralCutStart W
      (columnSum rho W) (columnSum u W) (columnSum v W) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [WeightedCut] <;> omega
  refine ⟨original, v, u, rho, a, L, ?_, ng, anchored⟩
  exact ⟨hU, hL, htime, widthA, hw,
    hv, stepV, mapV, vports, vmem, qdigits,
    hu, stepU, mapU, uports, umem, vdigits,
    v3, vl4, vb4, v4, vl5, vb5, u3, ul4, ub4, u4, ul5, ub5,
    hr, stepR, mapR, rmem, ha, stepA, mapA, amem,
    rend, aend, rports, aports⟩


private theorem start_weights
    (W P : Nat) (rho u v q h p g : Nat → Nat)
    (hW : 5 ≤ W)
    (anchored : AncestralCutStart W rho u v)
    (state : CoupledNineAt P h p g 4)
    (h9 : h 4 = 9) (p9 : p 4 = 9)
    (hl4 : carry h 4 = 0) (pl4 : carry p 4 = 0)
    (ql4 : carry q 4 = 0) (ql5 : carry q 5 = 1)
    (qb3 : carry q (W - 3) = 0) (qb4 : carry q (W - 4) = 1) :
    AncestralIn W P rho u v q h p 4 = 31 ∧
    AncestralOut W P rho u v q h p 4 = 15 := by
  have pin := state.2.2.1
  have ports := state.2.1
  rcases ports with ⟨_hl, hb, _pl, pb, hL, hB, pL, pB, he, _pe⟩
  rw [h9, hl4] at hL
  rw [h9] at hB
  rw [p9, pl4] at pL
  rw [p9] at pB
  rw [p9, h9, hl4] at he
  have hLow : carry h 5 = 0 := by omega
  have pLow : carry p 5 = 0 := by omega
  have hBack : carry h (P - 1 - 4) = 1 := by omega
  have hOut : carry h (P - 4) = 1 := by omega
  have pBack : carry p (P - 1 - 4) = 1 := by omega
  have pOut : carry p (P - 4) = 1 := by omega
  rcases anchored with ⟨k3, k4, k5, kb3, kb4, kb5⟩
  have index0 : W - 1 - 4 = W - 5 := by omega
  have index1 : W - 4 + 1 = W - 3 := by omega
  constructor <;> dsimp only [AncestralIn, AncestralOut] <;>
    simp only [index0, index1] <;> omega

theorem retain_existing_true_ancestry_returns
    (t P : Nat) (d p g : Nat → Nat)
    (old : ActualThirdBranchHistory t P d p g) :
    ActualAncestralReturns t P d p g := by
  have original := old
  rcases old with ⟨retained, fourth, start, coupledStart,
    w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext, branches⟩
  refine ⟨original, w, W, hw, stepw, map, surviving, membership,
    digits, coupled, oneNext, ?_⟩
  intro qone
  have history : Actual12117117Ancestry (t - 5) W w := by
    rcases branches with h1 | h10 | h6 | h15 | h18
    · exact h1.2.2.2
    · omega
    · omega
    · omega
    · omega
  obtain ⟨historyKept, v, u, rho, a, L, words, ng, anchored⟩ :=
    retained_actual_ancestral_words (t - 5) W w history
  have width := coupled.1
  have hW : 6 ≤ W := words.1
  have hleft : 3 ≤ (P - 1) / 2 := by omega
  obtain ⟨k, hk, hmiddle, exited, before⟩ :=
    growing_first_low_exit_by_center W P (columnSum w W) (columnSum d P) p g 3
      coupled (by omega) hleft start
  have one := oneNext qone
  rcases one with ⟨_q4, ql4, ql5, qb3, qb4,
    _state3, state4, h3, h4, p3, p4, _g3, g4⟩
  have hl4 : carry (columnSum d P) 4 = 0 := by
    have eq := fourth.2.2.2.1
    rw [h3] at eq
    exact eq
  have pl4 : carry p 4 = 0 := by
    have eq := fourth.2.2.2.2.1
    rw [p3] at eq
    exact eq
  have weights := start_weights W P
    (columnSum rho W) (columnSum u W) (columnSum v W)
    (columnSum w W) (columnSum d P) p g
    (by omega) anchored state4.1 h4 p4 hl4 pl4 ql4 ql5 qb3 qb4
  have hstart : 5 ≤ 3 + k := by
    have low : g (3 + k) ≤ 4 := exited.1.1.1
    by_contra bad
    have index : 3 + k = 4 := by omega
    rw [index] at low
    omega
  have hj : 3 + k < P := by omega
  obtain ⟨sameExit, r, returnData⟩ :=
    same_ancestral_return W P
      (columnSum rho W) (columnSum u W) (columnSum v W)
      (columnSum w W) (columnSum d P) p g (3 + k)
      coupled ng hj exited
  exact ⟨historyKept, v, u, rho, a, L, words, ng, anchored,
    weights.1, weights.2, k, r, hk, hstart, hmiddle, sameExit, before, returnData⟩

theorem same_actual_ancestry_to_return
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualAncestralReturns t P d p g :=
  retain_existing_true_ancestry_returns t P d p g
    (retain_same_actual_branch_history t P d p g ht old fourth start)

#print axioms SameAncestralWords
#print axioms AncestralCutStart
#print axioms ActualAncestralReturns
#print axioms retained_actual_ancestral_words
#print axioms retain_existing_true_ancestry_returns
#print axioms same_actual_ancestry_to_return
end Direct196Nongrowth.TwoEntryActualAncestralReturnBalance
