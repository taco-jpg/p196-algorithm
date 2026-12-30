import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming
import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming

/-!
SOURCE_ONLY_NOT_RUN.
Retains the whole actual fourth-branch history and its SAME seven stored
predecessors. The retained canonical s at time t-7 has width at least five,
so t is at least eight. Only then is one actual u at t-8 chosen.
Both incoming suppliers receive this SAME u-to-s edge. No caller premise,
old witness, physical classification or actual orbit is replaced.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenSevenOlder
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming

def ActualFourteenEighteenNineSeventeenIncomingBranchesData
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ActualFourteenEighteenNineSeventeenFourthBranchesData t L d ∧
  8 ≤ t ∧
  ∃ k m n p q r s u : Nat → Nat, ∃ LK LM LN LP LQ LR LS LU : Nat,
    Canonical (orbit 196 (t - 1)) k LK ∧
    Canonical (orbit 196 (t - 2)) m LM ∧
    Canonical (orbit 196 (t - 3)) n LN ∧
    Canonical (orbit 196 (t - 4)) p LP ∧
    Canonical (orbit 196 (t - 5)) q LQ ∧
    Canonical (orbit 196 (t - 6)) r LR ∧
    Canonical (orbit 196 (t - 7)) s LS ∧
    Canonical (orbit 196 (t - 8)) u LU ∧
    FourteenEighteenNineSeventeenFourthBranchesData
      (columnSum s LS) (columnSum r LR) (columnSum q LQ) (columnSum p LP)
      (columnSum n LN) (columnSum m LM) (columnSum k LK) (columnSum d L)
      LS LR LQ LP LN LM LK L ∧
    5 ≤ LS ∧ Admissible LU (columnSum u LU) ∧
    PhysicalStep (columnSum u LU) (columnSum s LS) LU LS ∧
    (columnSum r LR 2 = 15 →
      CZeroIncomingData (columnSum u LU) (columnSum s LS) LU LS) ∧
    (columnSum r LR 2 = 16 → ∃ D E : Nat,
      columnSum r LR 3 = 7 + D ∧
      COneIncomingData (columnSum u LU) (columnSum s LS) LU LS D E)

theorem actual_fourteen_eighteen_nine_seventeen_incoming_branches
    (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEighteenNineSeventeenFourthBranchesData t L d) :
    ActualFourteenEighteenNineSeventeenIncomingBranchesData t L d := by
  have whole := data
  rcases data.2 with ⟨k, m, n, p, q, r, s, LK, LM, LN, LP, LQ, LR, LS,
    canK, canM, canN, canP, canQ, canR, canS, physical⟩
  have fitS : 5 ≤ LS := by
    rcases physical.1.1 with ⟨_haS, _haR, _haQ, _haP, _haN, _haM, _haK,
      _sr, _rq, _qp, _pn, _nm, _mk, _kh, _fitH, _prefixH, _fourthH,
      _C, _D, _E, _bitC, _bitD, _bitE, _nonzero, fitS, _remaining⟩
    exact fitS
  have age : 8 ≤ t := by
    apply Classical.byContradiction
    intro tooEarly
    have zeroTime : t - 7 = 0 := by omega
    have widthS := DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 (t - 7)) s LS canS
    rw [zeroTime] at widthS
    have initialWidth : DecimalQuantitativeMass.decimalLength (orbit 196 0) = 3 := by
      simp [Lychrel196.orbit, DecimalQuantitativeMass.decimalLength]
    rw [initialWidth] at widthS
    omega
  obtain ⟨u, LU, canU⟩ := canonical_exists
    (orbit 196 (t - 8)) (orbit_positive 196 (by decide) (t - 8))
  have adjacent : t - 8 + 1 = t - 7 := by omega
  have us : PhysicalStep (columnSum u LU) (columnSum s LS) LU LS :=
    physical_step_of_orbit 196 (t - 8) u s LU LS canU
      (by simpa only [adjacent] using canS)
  have haU := canonical_admissible (orbit 196 (t - 8)) u LU canU
  refine ⟨whole, age, k, m, n, p, q, r, s, u,
    LK, LM, LN, LP, LQ, LR, LS, LU,
    canK, canM, canN, canP, canQ, canR, canS, canU,
    physical, fitS, haU, us, ?_, ?_⟩
  · intro zeroBranch
    exact physical_c_zero_incoming
      (columnSum u LU) (columnSum s LS) LU LS haU us
      (physical.1.2 zeroBranch)
  · intro oneBranch
    rcases physical.2 oneBranch with ⟨D, E, fourthR, fourthData⟩
    exact ⟨D, E, fourthR, physical_c_one_incoming
      (columnSum u LU) (columnSum s LS) LU LS D E haU us fitS fourthData⟩

end Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming
