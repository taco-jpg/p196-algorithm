import P196.OriginalMotifNineRawDeleteOneFront

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineRawCapWindow

example : ∀ {a b c : Frame}
    (e : MotifEdge a b) (eNext : MotifEdge b c)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (hNextOutput : eNext.outMotif = [9])
    (q0 q1 q2 y : Nat) (R S : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R)
    (hOutput : e.outRight = 9 :: y :: S) (hy : y ≠ 9)
    (hLong : 3 ≤ b.right.length),
    e.overflow = 0 ∧ e.rightAdded = 1 ∧
      terminalExtra e.finish a.center = none ∧
      b.center = terminalCenter e.finish a.center ∧
      capWidth b + 2 = capWidth a ∧
      (capWidth b : Int) - (capWidth a : Int) = -2 ∧
      ∃ (s1 s2 u v : State) (q3 : Nat) (R1 Z1 : List Nat)
        (highDigit lowDigit : Nat),
        R = q3 :: R1 ∧
        Transition e.port q0 s1 ∧ Transition s1 q1 s2 ∧
        Transition s2 q2 u ∧ Transition u q3 v ∧
        PairPath v R1 Z1 e.finish ∧
        rawThreeOutput e.overflow e.port.low (q0 % 10)
          q1 q2 s2.high u.high = [9, y, highDigit + lowDigit] ∧
        e.outRight =
          9 :: y :: (highDigit + lowDigit) :: emit u q3 v.high :: Z1 ∧
        b.right = y :: (highDigit + lowDigit) :: emit u q3 v.high :: Z1 ∧
        e.port.low ≤ 1 ∧ q0 % 10 ≤ 8 ∧
        q0 = q0 % 10 + 10 * (1 - e.port.low) ∧
        q1 ≤ 18 ∧ q2 ≤ 18 ∧ q3 ≤ 18 ∧
        s2.high ≤ 1 ∧ u.high ≤ 1 ∧ v.high ≤ 1 ∧
        (q2 + u.high) / 10 = s2.high ∧
        (q3 + v.high) / 10 = u.high ∧
        highDigit ≤ 9 ∧ lowDigit ≤ 9 ∧
        highDigit = (q2 + u.high) % 10 ∧
        lowDigit = (q2 + (q1 + (1 - e.port.low)) / 10) % 10 ∧
        u.overflow = 0 ∧ u.low ≤ 1 ∧
        emit u q3 v.high =
          (q3 + u.low) % 10 + (q3 + v.high) % 10 ∧
        emit u q3 v.high ≤ 18 ∧
        eNext.port.low ≤ 1 ∧ y % 10 ≤ 8 ∧
        y = y % 10 + 10 * (1 - eNext.port.low) ∧
        Terminal e.finish a.center :=
  @P196.OriginalMotifNineRawDeleteOneFront.nine_raw_delete_one_front

#print axioms P196.OriginalMotifNineRawDeleteOneFront.nine_raw_delete_one_front
