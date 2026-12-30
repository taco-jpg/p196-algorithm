import CompactReturnHeadPropagation

open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
set_option autoImplicit false

example
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length) (k : Nat) (hk : 1 ≤ k) (hk6 : k ≤ 6)
    (hf : (compactRun 0 C 480).2 = true)
    (hr : (compactRun 0 C (80*k)).1 = C) :
    ∀ n : Nat, n < 480 →
      digitAt (compactRun 0 C n).1 0 =
        digitAt (run periodicDonor (n%8)) (place (n/8+1) (n%8)) ∨
      (n%80 = 25 ∧ digitAt (compactRun 0 C n).1 0 = 6) ∨
      (n%80 = 26 ∧ digitAt (compactRun 0 C n).1 0 = 12) ∨
      (n%80 = 27 ∧ digitAt (compactRun 0 C n).1 0 = 9) ∨
      (n%80 = 45 ∧ digitAt (compactRun 0 C n).1 0 = 9) :=
  Rec0Rotation.CompactReturnHeadPropagation.six_return_head_footprint C hb hs hl k hk hk6 hf hr

#print axioms Rec0Rotation.CompactReturnHeadPropagation.six_return_head_footprint
