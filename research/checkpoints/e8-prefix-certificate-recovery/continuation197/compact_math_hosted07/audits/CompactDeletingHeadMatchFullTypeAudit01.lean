import CompactDeletingHeadMatch

open Rec0Rotation Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false

example
    (u t : Nat) (C : List Nat) (hu : u ≤ 19) (ht : t%4 = 0)
    (hs : C.reverse = C) (hb : ∀ a ∈ C, a ≤ 18)
    (hf : compactOK t (donorPort u t) C = true) :
    digitAt C 0 =
      digitAt (run periodicDonor (t%8)) (place (t/8+1) (t%8)+u) :=
  Rec0Rotation.CompactDeletingHeadMatch.compactOK_deleting_head_matches_donor u t C hu ht hs hb hf

#print axioms Rec0Rotation.CompactDeletingHeadMatch.compactOK_deleting_head_matches_donor
