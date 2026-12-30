import CompactPeriodicHeadFootprint

open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
set_option autoImplicit false

example
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length) (j : Nat)
    (hf : (compactRun 0 C (80*j+81)).2 = true) :
    ∀ t : Nat, t < 80 →
      digitAt (compactRun 0 C (80*j+t)).1 0 =
        digitAt (run periodicDonor ((80*j+t)%8))
          (place ((80*j+t)/8+1) ((80*j+t)%8)) ∨
      (t = 25 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 6) ∨
      (t = 26 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 12) ∨
      (t = 27 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 9) ∨
      (t = 45 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 9) :=
  Rec0Rotation.CompactPeriodicHeadFootprint.compact_zero_block_head_footprint C hb hs hl j hf

example
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length)
    (hf : ∀ N : Nat, (compactRun 0 C N).2 = true) :
    ∀ n : Nat,
      digitAt (compactRun 0 C n).1 0 =
        digitAt (run periodicDonor (n%8)) (place (n/8+1) (n%8)) ∨
      (n%80 = 25 ∧ digitAt (compactRun 0 C n).1 0 = 6) ∨
      (n%80 = 26 ∧ digitAt (compactRun 0 C n).1 0 = 12) ∨
      (n%80 = 27 ∧ digitAt (compactRun 0 C n).1 0 = 9) ∨
      (n%80 = 45 ∧ digitAt (compactRun 0 C n).1 0 = 9) :=
  Rec0Rotation.CompactPeriodicHeadFootprint.compact_zero_all_time_head_footprint C hb hs hl hf

#print axioms Rec0Rotation.CompactPeriodicHeadFootprint.compact_zero_block_head_footprint
#print axioms Rec0Rotation.CompactPeriodicHeadFootprint.compact_zero_all_time_head_footprint
