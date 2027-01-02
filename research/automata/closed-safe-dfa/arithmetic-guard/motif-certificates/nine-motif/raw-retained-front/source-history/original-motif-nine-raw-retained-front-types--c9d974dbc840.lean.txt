import P196.OriginalMotifNineRawRetainedFront

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b c : Frame}
    (e : MotifEdge a b) (eNext : MotifEdge b c)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (hNextOutput : eNext.outMotif = [9])
    (q0 q1 q2 : Nat) (R : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R)
    (y : Nat) (S : List Nat)
    (hOutput : e.outRight = y :: S) (hy : y ≠ 9),
    ∃ (s1 s2 u : State) (Z : List Nat)
      (highDigit lowDigit third : Nat),
      Transition e.port q0 s1 ∧
      Transition s1 q1 s2 ∧ Transition s2 q2 u ∧
      PairPath u R Z e.finish ∧
      e.outRight = y :: (highDigit + lowDigit) :: third :: Z ∧
      e.rightAdded = 0 ∧
      b.right = y :: (highDigit + lowDigit) :: third ::
        (Z ++ (terminalExtra e.finish a.center).toList) ∧
      e.overflow ≤ 1 ∧ e.port.low ≤ 1 ∧
      q0 % 10 ≤ 8 ∧ q1 ≤ 18 ∧ q2 ≤ 18 ∧
      s2.high ≤ 1 ∧ u.high ≤ 1 ∧
      (q2 + u.high) / 10 = s2.high ∧
      highDigit ≤ 9 ∧ lowDigit ≤ 9 ∧ third ≤ 18 ∧
      highDigit = (if e.overflow = 0 then (q1 + s2.high) % 10
        else q0 % 10 + (q1 + s2.high) / 10) ∧
      lowDigit = (q1 + (1 - e.port.low)) % 10 ∧
      third = (if e.overflow = 0 then
        (q2 + (q1 + (1 - e.port.low)) / 10) % 10 +
          (q2 + u.high) % 10
        else (q2 + (q1 + (1 - e.port.low)) / 10) % 10 +
          (q1 + s2.high) % 10) ∧
      eNext.port.low ≤ 1 ∧ y % 10 ≤ 8 ∧
      y = y % 10 + 10 * (1 - eNext.port.low) ∧
      (e.overflow = 0 →
        y = 2 * (q0 % 10) + e.port.low + (q1 + s2.high) / 10) ∧
      (e.overflow = 1 →
        y % 10 = q0 % 10 ∧ eNext.port.low = 1 - e.port.low) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      (capWidth b : Int) - (capWidth a : Int) = (e.overflow : Int) :=
  @P196.OriginalMotifNineRawRetainedFront.nine_raw_retained_front

#print axioms P196.OriginalMotifNineRawRetainedFront.nine_raw_retained_front
