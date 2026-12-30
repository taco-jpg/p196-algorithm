import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming
import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward
import P196.Direct196Overflow.ForwardPrefix
import P196.Direct196Nongrowth.EarlyFourteenEighteenNineSeventeenClock

/-!
SOURCE_ONLY_NOT_RUN.
Retains the complete actual incoming history and all eight stored canonical
predecessors. The finite clock109 supplier applies to the retained SAME final
row before one actual v is chosen. Both older suppliers receive this SAME
v-to-u edge. Existing late-prefix membership removes the E1 growing second4
branch without an additional clock or membership premise. No closure is recomputed.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  SevenColumnProjection
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward
  Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenActualOlder

def ActualFourteenEighteenNineSeventeenOlderBranchesData
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ActualFourteenEighteenNineSeventeenIncomingBranchesData t L d ∧
  109 ≤ t ∧
  ∃ k m n p q r s u v : Nat → Nat, ∃ LK LM LN LP LQ LR LS LU LV : Nat,
    Canonical (orbit 196 (t - 1)) k LK ∧
    Canonical (orbit 196 (t - 2)) m LM ∧
    Canonical (orbit 196 (t - 3)) n LN ∧
    Canonical (orbit 196 (t - 4)) p LP ∧
    Canonical (orbit 196 (t - 5)) q LQ ∧
    Canonical (orbit 196 (t - 6)) r LR ∧
    Canonical (orbit 196 (t - 7)) s LS ∧
    Canonical (orbit 196 (t - 8)) u LU ∧
    Canonical (orbit 196 (t - 9)) v LV ∧
    FourteenEighteenNineSeventeenFourthBranchesData
      (columnSum s LS) (columnSum r LR) (columnSum q LQ) (columnSum p LP)
      (columnSum n LN) (columnSum m LM) (columnSum k LK) (columnSum d L)
      LS LR LQ LP LN LM LK L ∧
    5 ≤ LS ∧ 7 ≤ LU ∧
    Admissible LU (columnSum u LU) ∧
    PhysicalStep (columnSum u LU) (columnSum s LS) LU LS ∧
    Admissible LV (columnSum v LV) ∧
    PhysicalStep (columnSum v LV) (columnSum u LU) LV LU ∧
    (columnSum r LR 2 = 15 →
      CZeroOlderData (columnSum v LV) (columnSum u LU) (columnSum s LS)
        LV LU LS) ∧
    (columnSum r LR 2 = 16 → ∃ D E : Nat,
      columnSum r LR 3 = 7 + D ∧
      COneOlderData (columnSum v LV) (columnSum u LU) (columnSum s LS)
        LV LU LS D E ∧
      (E = 1 → carry (columnSum v LV) LV = 1 →
        columnSum v LV 1 = 13))

theorem actual_fourteen_eighteen_nine_seventeen_older_branches
    (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEighteenNineSeventeenIncomingBranchesData t L d) :
    ActualFourteenEighteenNineSeventeenOlderBranchesData t L d := by
  have whole := data
  have base := data.1.1.1
  have age : 109 ≤ t :=
    Direct196Nongrowth.EarlyFourteenEighteenNineSeventeenClock.actual_fourteen_eighteen_nine_seventeen_clock109
      t L d base.1 base.2.2.2.1 base.2.2.2.2.1
  rcases data.2.2 with ⟨k, m, n, p, q, r, s, u,
    LK, LM, LN, LP, LQ, LR, LS, LU,
    canK, canM, canN, canP, canQ, canR, canS, canU,
    physical, fitS, haU, us, zeroBranch, oneBranch⟩
  have thirdChoices : columnSum r LR 2 = 15 ∨ columnSum r LR 2 = 16 := by
    rcases physical.1.1 with ⟨_haS, _haR, _haQ, _haP, _haN, _haM, _haK,
      _sr, _rq, _qp, _pn, _nm, _mk, _kh, _fitH, _prefixH, _fourthH,
      C, _D, _E, bitC, _bitD, _bitE, _nonzero, _fitS, _widthH,
      _dataK, _dataM, _dataN, _dataP, _dataQ, dataR, _dataS⟩
    have value := dataR.2.2.1.2.2.2
    omega
  have fitU : 7 ≤ LU := by
    rcases thirdChoices with zero | one
    · rcases zeroBranch zero with ⟨_old, _ha, _edge, _fitS, fitU, _remaining⟩
      omega
    · rcases oneBranch one with ⟨D, E, _fourth, incoming⟩
      exact incoming.2.2.2.2.1
  obtain ⟨v, LV, canV⟩ := canonical_exists
    (orbit 196 (t - 9)) (orbit_positive 196 (by decide) (t - 9))
  have adjacent : t - 9 + 1 = t - 8 := by omega
  have vu : PhysicalStep (columnSum v LV) (columnSum u LU) LV LU :=
    physical_step_of_orbit 196 (t - 9) v u LV LU canV
      (by simpa only [adjacent] using canU)
  have haV := canonical_admissible (orbit 196 (t - 9)) v LV canV
  refine ⟨whole, age, k, m, n, p, q, r, s, u, v,
    LK, LM, LN, LP, LQ, LR, LS, LU, LV,
    canK, canM, canN, canP, canQ, canR, canS, canU, canV,
    physical, fitS, fitU, haU, us, haV, vu, ?_, ?_⟩
  · intro zero
    exact physical_c_zero_older
      (columnSum v LV) (columnSum u LU) (columnSum s LS)
      LV LU LS haV vu (zeroBranch zero)
  · intro one
    rcases oneBranch one with ⟨D, E, fourthR, incoming⟩
    have older := physical_c_one_older
      (columnSum v LV) (columnSum u LU) (columnSum s LS)
      LV LU LS D E haV vu incoming
    refine ⟨D, E, fourthR, older, ?_⟩
    intro oneE growsV
    have mem := (Direct196Overflow.ForwardPrefix.late_prefix_mem
      (t - 9) LV v canV (by omega)).2
    have word : wordPrefix (columnSum v LV) 3 =
        [columnSum v LV 0, columnSum v LV 1, columnSum v LV 2] := by
      rw [wordPrefix_eq_range_map]
      rfl
    rw [word] at mem
    exact e_one_older_growing_second_forced
      (columnSum v LV) (columnSum u LU) (columnSum s LS)
      LV LU LS D E (older.2.2.2.1 growsV) oneE mem

end Direct196Nongrowth.FourteenEighteenNineSeventeenActualOlder
