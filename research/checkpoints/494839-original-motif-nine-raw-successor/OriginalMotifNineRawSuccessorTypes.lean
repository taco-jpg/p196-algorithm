import P196.OriginalMotifNineRawSuccessor

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow

set_option autoImplicit false
set_option Elab.async false

example {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (q0 q1 q2 y : Nat) (R Z : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R)
    (hOutput : e.outRight = [9, 9, y] ++ Z) (hy : y ≠ 9) :
    e.overflow = 0 ∧ e.rightAdded = 2 ∧
      terminalExtra e.finish a.center = none ∧
      b.right = y :: Z ∧
      b.center = terminalCenter e.finish a.center ∧
      capWidth b + 4 = capWidth a ∧
      ∃ s1 s2 u : State,
        Transition e.port q0 s1 ∧ Transition s1 q1 s2 ∧
        Transition s2 q2 u ∧
        emit e.port q0 s1.high = 9 ∧ emit s1 q1 s2.high = 9 ∧
        emit s2 q2 u.high = y ∧ PairPath u R Z e.finish ∧
        u.overflow = 0 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
        Terminal e.finish a.center ∧
        (b.right.length < 3 ↔ R.length < 2) ∧
        ((R = [] ∧ Z = [] ∧ u = e.finish ∧ b.right = [y]) ∨
          (∃ q3 : Nat,
            R = [q3] ∧ Transition u q3 e.finish ∧
            Z = [emit u q3 e.finish.high] ∧
            b.right = [y, emit u q3 e.finish.high]) ∨
          (∃ (q3 q4 : Nat) (R1 : List Nat) (s4 s5 : State) (Z1 : List Nat),
            R = q3 :: q4 :: R1 ∧
            Transition u q3 s4 ∧ Transition s4 q4 s5 ∧
            PairPath s5 R1 Z1 e.finish ∧
            Z = emit u q3 s4.high :: emit s4 q4 s5.high :: Z1 ∧
            b.right = y :: emit u q3 s4.high :: emit s4 q4 s5.high :: Z1 ∧
            q3 ≤ 18 ∧ q4 ≤ 18 ∧ s4.high ≤ 1 ∧ s5.high ≤ 1 ∧
            (q3 + s4.high) / 10 = u.high ∧
            (q4 + s5.high) / 10 = s4.high ∧
            (q3 + u.low) % 10 ≤ 9 ∧ (q3 + s4.high) % 10 ≤ 9 ∧
            emit u q3 s4.high =
              (q3 + u.low) % 10 + (q3 + s4.high) % 10)) := by
  exact P196.OriginalMotifNineRawSuccessor.nine_delete_two_successor
    e hInput hTarget hBridge hSourceCore hTargetCore q0 q1 q2 y R Z
      hRight hOutput hy

#print axioms P196.OriginalMotifNineRawSuccessor.nine_delete_two_successor
