import P196.OriginalMotifNineAnchorTransition

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (q : Nat) (R : List Nat) (hright : a.right = q :: R)
    (hnine : q ≠ 9),
    (0 < centralDefect a ↔ 10 ≤ q) ∧
      (centralDefect a < 0 ↔ q ≤ 8) :=
  @P196.OriginalMotifNineAnchorTransition.nine_right_anchor_sign

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hright : a.right = []),
    ∃ v : Nat, a.center = some v ∧ v ≤ 18 ∧ v % 2 = 0 ∧
      (0 < centralDefect a ↔ 10 ≤ v) ∧
      (centralDefect a < 0 ↔ v ≤ 8) :=
  @P196.OriginalMotifNineAnchorTransition.nine_empty_right_center_sign

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hbridge : e.bridge = []) (hgain : e.rightAdded = 0)
    (hgrowth : e.overflow = 1)
    (q : Nat) (R : List Nat) (hright : a.right = q :: R)
    (hnine : q ≠ 9),
    ∃ q' : Nat, ∃ R' : List Nat, b.right = q' :: R' ∧ q' ≠ 9 ∧
      ((10 ≤ q ∧ q' + 10 = q) ∨ (q ≤ 8 ∧ q' = q + 10)) :=
  @P196.OriginalMotifNineAnchorTransition.nine_zero_gain_growth_anchor

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hbridge : e.bridge = []) (hgain : e.rightAdded = 0)
    (hflat : e.overflow = 0)
    (q : Nat) (R : List Nat) (hright : a.right = q :: R)
    (hnine : q ≠ 9),
    ∃ q' c : Nat, ∃ R' : List Nat, c ≤ 1 ∧ b.right = q' :: R' ∧
      ((q ≤ 8 ∧ q' = 2 * q + 1 + c) ∨
        (10 ≤ q ∧ q' + 20 = 2 * q + c)) :=
  @P196.OriginalMotifNineAnchorTransition.nine_zero_gain_flat_anchor

#print axioms P196.OriginalMotifNineAnchorTransition.nine_right_anchor_sign
#print axioms P196.OriginalMotifNineAnchorTransition.nine_empty_right_center_sign
#print axioms P196.OriginalMotifNineAnchorTransition.nine_zero_gain_growth_anchor
#print axioms P196.OriginalMotifNineAnchorTransition.nine_zero_gain_flat_anchor
