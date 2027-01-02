import P196.OriginalMotifNineCapWindow
import P196.OriginalMotifNineCoreBirth

/-!
Original all-nine observed-window reset on a stripped preserving-nine edge.
A nonempty observed run is a genuine positive right gain, hence the qualified
CoreBirth endpoint makes the clock flat and identifies its actual front alias.
The original cap-width budget then gives a decrease of at least twice the
observed ordinary width. Further unseen removals remain explicit.

This is a symbolic local adapter. It proves no cap bound, finite-table
coverage, graph exclusion, full return, or literal196 claim.
Source only, not compiled. The parent CapWindow is separately reviewed
source-only work; CoreBirth is an actual qualified original supplier.
-/
namespace P196.OriginalMotifNineCapWindowReset

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineCoreBirth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An actual nonempty all-nine output prefix cannot be charged as growth.
The complete edge and its arbitrary remaining output are retained. -/
theorem nine_all_nine_prefix_reset {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (Y Z : List Nat) (hSplit : e.outRight = Y ++ Z)
    (hAll : observedCore Y = []) (hNonempty : 0 < Y.length) :
    e.overflow = 0 ∧
      ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
        (e.port.low = 1 ∧ a.right.head? = some 4)) ∧
      Y.length ≤ e.rightAdded ∧
      capWidth b + 2 * Y.length ≤ capWidth a := by
  have hOutput : e.outMotif = [9] := by
    simpa only [hBridge, hTarget, List.append_nil, List.nil_append] using
      e.bridge_layout.symm
  have hRight : Y ++ (Z ++ (terminalExtra e.finish a.center).toList) =
      motifPower [9] e.rightAdded ++ b.right := by
    simpa only [hBridge, hTarget, hSplit, List.nil_append,
      List.append_assoc] using e.right_layout
  have hObs := nine_output_prefix_split Y
    (Z ++ (terminalExtra e.finish a.center).toList)
    b.right e.rightAdded hTargetCore hRight
  have hLength := (hObs.2.2 hAll).2.1
  have hCount : Y.length ≤ e.rightAdded := by
    have h := hObs.1
    omega
  have hGain : 0 < e.rightAdded := by omega
  obtain ⟨hFlat, hAlias⟩ :=
    nine_core_right_birth e hInput hOutput hBridge hSourceCore hGain
  have hWidth := edge_right_cap_width e hTarget hBridge
  rw [hFlat] at hWidth
  exact ⟨hFlat, hAlias, hCount, by omega⟩

/-- The actual complete suffix supplies the observation. If every visible
output is nine, the exact abstract label is -2*K, the actual cap-width drop
is at least 2*K, and the arbitrary unseen suffix keeps every further removed
copy and the original terminal. The cut state is not identified with any
later motif-loop port. -/
theorem nine_cap_window_reset {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (K : Nat) (hK : 0 < K) (hRoom : K ≤ a.right.length) :
    ∃ (u : State) (Y Z : List Nat),
      PairPath e.port (a.right.take K) Y u ∧
      PairPath u (a.right.drop K) Z e.finish ∧
      e.outRight = Y ++ Z ∧ Y.length = K ∧
      u.overflow = e.overflow ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      (-1 : Int) ≤ u.delay ∧ u.delay ≤ 9 ∧
      (∀ q ∈ a.right.take K, q ≤ 18) ∧ (∀ q ∈ Y, q ≤ 18) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      (observedCore Y = [] →
        e.overflow = 0 ∧
        ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
          (e.port.low = 1 ∧ a.right.head? = some 4)) ∧
        K ≤ e.rightAdded ∧
        capWidth b + 2 * K ≤ capWidth a ∧
        observedWeight e.overflow Y = -(2 * (K : Int)) ∧
        Z ++ (terminalExtra e.finish a.center).toList =
          motifPower [9] (e.rightAdded - K) ++ b.right) := by
  obtain ⟨u, Y, Z, hPrefix, hSuffix, hSplit, hLength, _hBound,
    hOverflow, hLow, hHigh, hDelayLower, hDelayUpper,
    hInputBounds, hOutputBounds, hTerminal, hCenter,
    _hCount, _hStrict, hAll, _hWeight, _hWeightLower, _hWeightUpper⟩ :=
      nine_cap_window_sound e hTarget hBridge hTargetCore K
  have hLengthK : Y.length = K := by
    rw [List.length_take] at hLength
    omega
  refine ⟨u, Y, Z, hPrefix, hSuffix, hSplit, hLengthK, hOverflow,
    hLow, hHigh, hDelayLower, hDelayUpper, hInputBounds,
    hOutputBounds, hTerminal, hCenter, ?_⟩
  intro hAllNine
  obtain ⟨hFlat, hAlias, hCount, hWidth⟩ :=
    nine_all_nine_prefix_reset e hInput hTarget hBridge
      hSourceCore hTargetCore Y Z hSplit hAllNine (by omega)
  have hNines := (hAll hAllNine).2.1
  have hTail := (hAll hAllNine).2.2
  have hObserved : observedWeight e.overflow Y = -(2 * (K : Int)) := by
    dsimp [observedWeight]
    omega
  refine ⟨hFlat, hAlias, ?_, ?_, hObserved, ?_⟩
  · omega
  · omega
  · simpa only [hNines, hLengthK] using hTail

#print axioms P196.OriginalMotifNineCapWindowReset.nine_all_nine_prefix_reset
#print axioms P196.OriginalMotifNineCapWindowReset.nine_cap_window_reset

end P196.OriginalMotifNineCapWindowReset
