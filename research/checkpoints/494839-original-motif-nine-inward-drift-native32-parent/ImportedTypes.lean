import P196.OriginalMotifNineInwardDrift

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifNineRightCore

example : ∀ {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hgain : e.rightAdded = 0),
    (0 < centralDefect a → centralDefect b < centralDefect a) ∧
      (centralDefect a < 0 → centralDefect a < centralDefect b) :=
  @P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_inward

example : ∀ {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hgain : e.rightAdded = 0)
    (hamplify : (centralDefect a).natAbs * 10 ^ b.right.length <
      (centralDefect b).natAbs * 10 ^ a.right.length),
    (0 < centralDefect a ∧ centralDefect b < 0) ∨
      (centralDefect a < 0 ∧ 0 < centralDefect b) :=
  @P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_amplification_switches_sign

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (gOriginal : Nat → Nat)
    (hgOriginal : ∀ j (hj : j < p), gOriginal j = (e j hj).added)
    (hpositive : 0 < budgetSum gOriginal p),
    ∃ j, ∃ hj : j < p,
      (e j hj).added + rightNineCount (f (j + 1)) = rightNineCount (f j) ∧
      ((0 < centralDefect (rightNineCore (f j)) ∧
          centralDefect (rightNineCore (f (j + 1))) < 0) ∨
        (centralDefect (rightNineCore (f j)) < 0 ∧
          0 < centralDefect (rightNineCore (f (j + 1))))) :=
  @P196.OriginalMotifNineInwardDrift.returned_nine_core_has_zero_gain_sign_switch

#print axioms P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_inward
#print axioms P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_amplification_switches_sign
#print axioms P196.OriginalMotifNineInwardDrift.returned_nine_core_has_zero_gain_sign_switch
