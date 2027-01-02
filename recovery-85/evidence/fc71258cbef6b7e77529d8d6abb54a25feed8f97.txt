import P196.OriginalMotifNineFlatPreimage

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineFlatPreimage

set_option autoImplicit false
set_option Elab.async false

example {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    s.overflow = 0 → s.low ≤ 1 →
    (∀ q, q ∈ ys → q = 9) →
    (∀ q, q ∈ xs → q = 4 ∨ q = 9 ∨ q = 14) ∧
      xs.sum + 5 * s.low + 5 * t.high =
        9 * xs.length + 5 * t.low + 5 * s.high := flat_nine_preimage hp

example {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hflat : e.overflow = 0) (hbridge : e.bridge = []) :
    ∃ u : State, ∃ P R : List Nat,
      a.right = P ++ R ∧
      P.length = e.rightAdded ∧
      PairPath e.port P (motifPower [9] e.rightAdded) u ∧
      PairPath u R b.right e.finish ∧
      (∀ q, q ∈ P → q = 4 ∨ q = 9 ∨ q = 14) ∧
      P.sum + 5 * e.port.low + 5 * u.high =
        9 * P.length + 5 * u.low + 5 * e.port.high := nine_flat_gain_preimage e hInput hOutput hflat hbridge

#print axioms P196.OriginalMotifNineFlatPreimage.flat_nine_preimage
#print axioms P196.OriginalMotifNineFlatPreimage.nine_flat_gain_preimage
