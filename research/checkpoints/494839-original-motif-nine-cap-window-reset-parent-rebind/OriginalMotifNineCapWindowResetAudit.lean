import P196.OriginalMotifNineCapWindowReset

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineCapWindowReset

set_option autoImplicit false
set_option Elab.async false

example {a b : Frame} (e : MotifEdge a b)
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
      capWidth b + 2 * Y.length ≤ capWidth a :=
  nine_all_nine_prefix_reset e hInput hTarget hBridge hSourceCore hTargetCore Y Z hSplit hAll hNonempty

example {a b : Frame} (e : MotifEdge a b)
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
          motifPower [9] (e.rightAdded - K) ++ b.right) :=
  nine_cap_window_reset e hInput hTarget hBridge hSourceCore hTargetCore K hK hRoom

#print axioms P196.OriginalMotifNineCapWindowReset.nine_all_nine_prefix_reset
#print axioms P196.OriginalMotifNineCapWindowReset.nine_cap_window_reset
