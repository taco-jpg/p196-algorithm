import P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction

set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory DecimalZeroGap

example
    (x w v s : Nat → Nat) (P Q : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hroom : 6 < P) (hwidth : Q = P + 1)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ i, i < P → nextColumns x P i = w i)
    (hwv : ∀ i, i < Q → nextColumns w Q i = v i)
    (hvs : ∀ i, i < Q → nextColumns v Q i = s i)
    (hsm5 : nextColumns s Q 5 = 6)
    (hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,13])
    (hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,6])
    (hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,13])
    (hxlast : x 5 = 18 ∨ (x 4 = 4 ∧ x 5 = 9)) : False := by
  exact P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction.third_sixth_history_impossible
    x w v s P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng
    hxw hwv hvs hsm5 hwp hvp hsp hxlast

#print axioms P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction.third_sixth_history_impossible
