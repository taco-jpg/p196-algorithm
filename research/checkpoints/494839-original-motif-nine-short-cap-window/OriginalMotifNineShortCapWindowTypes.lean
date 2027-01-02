import P196.OriginalMotifNineShortCapWindow

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R),
    e.rightAdded = observedNines e.outRight ∧
      e.rightAdded ≤ a.right.length ∧
      b.right = observedCore e.outRight ++
        (terminalExtra e.finish a.center).toList ∧
      capWidth b + 2 * e.rightAdded = capWidth a + e.overflow ∧
      (capWidth b : Int) - (capWidth a : Int) =
        observedWeight e.overflow e.outRight :=
  @P196.OriginalMotifNineShortCapWindow.nine_full_cap_observation

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (hShort : a.right.length ≤ 2),
    e.rightAdded = observedNines e.outRight ∧
      e.rightAdded ≤ 2 ∧ capWidth a ≤ 5 ∧ capWidth b ≤ 6 ∧
      b.right = observedCore e.outRight ++
        (terminalExtra e.finish a.center).toList ∧
      b.center = terminalCenter e.finish a.center ∧
      Terminal e.finish a.center ∧
      (capWidth b : Int) - (capWidth a : Int) =
        observedWeight e.overflow e.outRight ∧
      ((a.right = [] ∧ e.outRight = [] ∧ e.finish = e.port) ∨
       (∃ q : Nat, a.right = [q] ∧ Transition e.port q e.finish ∧
         e.outRight = [emit e.port q e.finish.high]) ∨
       (∃ q0 q1 : Nat, ∃ u : State,
         a.right = [q0, q1] ∧ Transition e.port q0 u ∧
           Transition u q1 e.finish ∧
           e.outRight = [emit e.port q0 u.high, emit u q1 e.finish.high])) :=
  @P196.OriginalMotifNineShortCapWindow.nine_short_cap_sound

#print axioms P196.OriginalMotifNineShortCapWindow.nine_full_cap_observation
#print axioms P196.OriginalMotifNineShortCapWindow.nine_short_cap_sound
