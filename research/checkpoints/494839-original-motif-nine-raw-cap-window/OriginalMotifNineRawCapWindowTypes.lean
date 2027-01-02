import P196.OriginalMotifNineRawCapWindow

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineRawCapWindow

set_option autoImplicit false
set_option Elab.async false

example : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat :=
  @P196.OriginalMotifNineRawCapWindow.rawThreeOutput

example {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (q0 q1 q2 : Nat) (R : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R) :
    ∃ (s1 s2 u : State) (Y Z : List Nat),
      Y = rawThreeOutput e.overflow e.port.low (q0 % 10)
        q1 q2 s2.high u.high ∧
      Transition e.port q0 s1 ∧ Transition s1 q1 s2 ∧
      Transition s2 q2 u ∧ PairPath u R Z e.finish ∧
      e.outRight = Y ++ Z ∧ Y.length = 3 ∧
      e.overflow ≤ 1 ∧ e.port.low ≤ 1 ∧ q0 % 10 ≤ 8 ∧
      q0 = q0 % 10 + 10 * (1 - e.port.low) ∧
      s1.low = 1 - e.port.low ∧
      q1 ≤ 18 ∧ q2 ≤ 18 ∧ s2.high ≤ 1 ∧ u.high ≤ 1 ∧
      s1.high = (q1 + s2.high) / 10 ∧
      (q2 + u.high) / 10 = s2.high ∧
      u.overflow = e.overflow ∧ u.low ≤ 1 ∧
      (-1 : Int) ≤ u.delay ∧ u.delay ≤ 9 ∧
      (∀ q ∈ Y, q ≤ 18) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      observedNines Y ≤ e.rightAdded ∧
      (observedCore Y ≠ [] →
        e.rightAdded = observedNines Y ∧ observedNines Y ≤ 2 ∧
        b.right = observedCore Y ++
          (Z ++ (terminalExtra e.finish a.center).toList) ∧
        (capWidth b : Int) - (capWidth a : Int) =
          observedWeight e.overflow Y ∧
        (0 < observedNines Y →
          e.overflow = 0 ∧
            ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
              (e.port.low = 1 ∧ a.right.head? = some 4)))) ∧
      (observedCore Y = [] →
        Y = [9, 9, 9] ∧ e.overflow = 0 ∧
        ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
          (e.port.low = 1 ∧ a.right.head? = some 4)) ∧
        3 ≤ e.rightAdded ∧ capWidth b + 6 ≤ capWidth a ∧
        observedWeight e.overflow Y = -6 ∧
        Z ++ (terminalExtra e.finish a.center).toList =
          motifPower [9] (e.rightAdded - 3) ++ b.right) ∧
      (capWidth b : Int) - (capWidth a : Int) ≤
        observedWeight e.overflow Y ∧
      (-6 : Int) ≤ observedWeight e.overflow Y ∧
      observedWeight e.overflow Y ≤ 1 := by
  exact P196.OriginalMotifNineRawCapWindow.nine_raw_cap_window_sound
    e hInput hTarget hBridge hSourceCore hTargetCore q0 q1 q2 R hRight

#print axioms P196.OriginalMotifNineRawCapWindow.rawThreeOutput
#print axioms P196.OriginalMotifNineRawCapWindow.nine_raw_cap_window_sound
