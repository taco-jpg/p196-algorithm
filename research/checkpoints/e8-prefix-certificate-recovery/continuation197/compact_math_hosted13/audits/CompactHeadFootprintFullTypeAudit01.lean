import CompactHeadFootprint

open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
set_option autoImplicit false

example
    (u t N : Nat) (C : List Nat) (ht : t%4 = 0)
    (hl : 0 < (compactRun u C (t+1)).1.length)
    (hf : (compactRun u C N).2 = true) (hN : t+3 < N) :
    let C1 := (compactRun u C (t+1)).1
    let C2 := (compactRun u C (t+2)).1
    let C3 := (compactRun u C (t+3)).1
    let C4 := (compactRun u C (t+4)).1
    let p1 := donorPort u (t+1)
    let p2 := donorPort u (t+2)
    let p3 := donorPort u (t+3)
    let r := entering p1.lo C1 (C1.length-1)
    let q := entering p2.lo C2 (C2.length-1)
    let s := entering p3.lo C3 (C3.length-1)
    r ≤ 1 ∧ q ≤ 1 ∧ s ≤ 1 ∧
    digitAt C2 0 = (digitAt C1 0+p1.lo)%10+(digitAt C1 0+r)%10 ∧
    digitAt C3 0 = (digitAt C2 0+p2.lo)%10+p2.delay ∧
    digitAt C4 0 = (digitAt C3 0+p3.lo)%10+(digitAt C3 0+s)%10 ∧
    (digitAt C1 0+r)/10 = p1.hi ∧
    (digitAt C2 0+q)/10 = p2.hi ∧
    (digitAt C3 0+s)/10 = p3.hi :=
  Rec0Rotation.CompactHeadFootprint.compact_nondeleting_three_step u t N C ht hl hf hN

example
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 81).2 = true) :
    ∀ t : Nat, t < 80 →
      digitAt (compactRun 0 C t).1 0 =
        digitAt (run periodicDonor (t%8)) (place (t/8+1) (t%8)) ∨
      (t = 25 ∧ digitAt (compactRun 0 C t).1 0 = 6) ∨
      (t = 26 ∧ digitAt (compactRun 0 C t).1 0 = 12) ∨
      (t = 27 ∧ digitAt (compactRun 0 C t).1 0 = 9) ∨
      (t = 45 ∧ digitAt (compactRun 0 C t).1 0 = 9) :=
  Rec0Rotation.CompactHeadFootprint.compact_zero_head_footprint C hb hs hl hf

#print axioms Rec0Rotation.CompactHeadFootprint.compact_nondeleting_three_step
#print axioms Rec0Rotation.CompactHeadFootprint.compact_zero_head_footprint
