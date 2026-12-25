import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part001

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_003 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h200 : A 10 1 ∈ ([11] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h220 : A 11 1 ∈ ([4] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h372 : A 8 2 ∈ ([9] : List Nat))
    (h373 : H 8 2 ∈ ([1] : List Nat))
    (h374 : H 9 1 ∈ ([0] : List Nat))
    (h375 : H 10 1 ∈ ([1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h382 : A 12 2 ∈ ([3,4,13,14] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h407 : L 8 2 ∈ ([0] : List Nat))
    (h412 : A 11 2 ∈ ([1,2,6,7] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h437 : A 10 3 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h502 : H 7 2 ∈ ([0] : List Nat))
    (h504 : A 8 3 ∈ ([0,1,5] : List Nat))
    (h505 : A 9 2 ∈ ([10,11,15] : List Nat))
    (h506 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h507 : A 10 2 ∈ ([1,2,11] : List Nat))
    (h510 : A 6 4 ∈ ([7,8,9,17,18] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h513 : A 5 4 ∈ ([3,4,8,9] : List Nat))
    (h514 : A 4 5 ∈ ([0,1,2,3,4,7,8,9,10,11,12,13,14,17,18] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h524 : A 12 3 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h525 : A 12 4 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat))
    (h527 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h528 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h535 : A 7 3 ∈ ([10] : List Nat)) : False := by
  have h536 : A 6 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_109 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h510 h465 (by simpa only [he] using h535)
    exact hs
  have h537 : A 7 4 ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_110 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h536
    simpa only [he] using hs
  have h538 : A 8 3 ∈ ([0,1] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_111 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h535 h502 (by simpa only [he] using h504)
    simpa only [he] using hs
  have h539 : A 9 2 ∈ ([10,11] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_112 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h538 h373 (by simpa only [he] using h505)
    simpa only [he] using hs
  have h540 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_113 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h538 h461 (by simpa only [he] using h506)
    simpa only [he] using hs
  have h541 : A 10 2 ∈ ([1,2] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_114 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h539 h374 (by simpa only [he] using h507)
    simpa only [he] using hs
  have h542 : L 10 1 ∈ ([0] : List Nat) := by
    have he : L 10 1 = (((A 10 2)+(L 10 2))/10) := r.low 10 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ h541
    simpa only [he] using hs
  have h543 : A 10 2 ∈ ([2] : List Nat) := by
    have he : A 11 1 = (((A 10 1)+(L 10 1))%10+((A 10 2)+(H 10 1))%10) := r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_115 ⟨A 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).1)⟩ ⟨L 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.1)⟩ ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h200 h542 h541 h375 (by simpa only [he] using h220)
    exact hs
  have h544 : H 10 2 ∈ ([0] : List Nat) := by
    have he : H 10 2 = (((A 10 2)+(H 10 1))/10) := r.high 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h543 h375
    simpa only [he] using hs
  have h545 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_116 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h437 h544 (by simpa only [he] using h412)
    exact hs
  have h546 : A 11 2 ∈ ([2,6,7] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_117 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h437 h544 (by simpa only [he] using h412)
    simpa only [he] using hs
  have h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_118 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h545 (by simpa only [he] using h527)
    simpa only [he] using hs
  have h548 : A 12 2 ∈ ([4,13,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_119 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h546 h378 (by simpa only [he] using h382)
    simpa only [he] using hs
  have h549 : A 5 4 ∈ ([3,8] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_120 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h513 h485 (by simpa only [he] using h536)
    exact hs
  have h550 : A 9 2 ∈ ([11] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_121 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h539 h374 (by simpa only [he] using h543)
    exact hs
  have h551 : L 9 2 ∈ ([0] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h539 h374 (by simpa only [he] using h543)
    exact hs
  have h552 : A 9 3 ∈ ([1,2,4,6,7,9,11] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_122 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h540 h436 (by simpa only [he] using h545)
    exact hs
  have h553 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_123 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h514 (by simpa only [he] using h549)
    exact hs
  have h554 : H 5 4 ∈ ([0] : List Nat) := by
    have he : H 5 4 = (((A 5 4)+(H 5 3))/10) := r.high 5 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_146 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h549 h485
    simpa only [he] using hs
  have h555 : A 8 3 ∈ ([1] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_124 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h538 h373 (by simpa only [he] using h550)
    exact hs
  have h556 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat) := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_125 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h552 (by simpa only [he] using h551)
    exact hs
  have h557 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_126 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h555 h461 (by simpa only [he] using h556)
    exact hs
  have h558 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_147 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ (by simpa only [he] using h553)
    exact hs
  have h559 : L 7 3 ∈ ([1] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_141 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h535 h502 (by simpa only [he] using h555)
    exact hs
  have h560 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 7 3 = (((A 7 4)+(L 7 4))/10) := r.low 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_127 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ h537 (by simpa only [he] using h559)
    exact hs
  have h561 : H 7 4 ∈ ([1] : List Nat) := by
    have he : H 7 4 = (((A 7 4)+(H 7 3))/10) := r.high 7 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_128 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h560 h511
    simpa only [he] using hs
  have cases3 : A 5 4=3 ∨ A 5 4=8 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h549
  rcases cases3 with hc3_0 | hc3_1
  ·
    have h562 : A 5 4 ∈ ([3] : List Nat) := by simpa using hc3_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_004 A L H r h455 h495 h497 h553 h562
  ·
    have h575 : A 5 4 ∈ ([8] : List Nat) := by simpa using hc3_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_005 A L H r h48 h49 h88 h208 h228 h240 h260 h328 h378 h381 h384 h397 h401 h402 h405 h414 h418 h421 h422 h423 h424 h436 h438 h445 h450 h453 h454 h455 h461 h465 h471 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h511 h515 h516 h524 h525 h528 h529 h530 h531 h532 h535 h536 h543 h544 h545 h546 h547 h548 h551 h553 h554 h555 h556 h557 h558 h560 h561 h575

theorem node_036 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h372 : A 8 2 ∈ ([9] : List Nat))
    (h373 : H 8 2 ∈ ([1] : List Nat))
    (h374 : H 9 1 ∈ ([0] : List Nat))
    (h375 : H 10 1 ∈ ([1] : List Nat))
    (h407 : L 8 2 ∈ ([0] : List Nat))
    (h412 : A 11 2 ∈ ([1,2,6,7] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h437 : A 10 3 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat))
    (h502 : H 7 2 ∈ ([0] : List Nat))
    (h504 : A 8 3 ∈ ([0,1,5] : List Nat))
    (h505 : A 9 2 ∈ ([10,11,15] : List Nat))
    (h506 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h507 : A 10 2 ∈ ([1,2,11] : List Nat))
    (h510 : A 6 4 ∈ ([7,8,9,17,18] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1260 : A 7 3 ∈ ([12] : List Nat)) : False := by
  have h1261 : L 6 3 ∈ ([1] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_271 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h510 h465 (by simpa only [he] using h1260)
    exact hs
  have h1262 : A 6 4 ∈ ([9] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_272 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h510 h465 (by simpa only [he] using h1260)
    exact hs
  have h1263 : H 6 4 ∈ ([0] : List Nat) := by
    have he : H 6 4 = (((A 6 4)+(H 6 3))/10) := r.high 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h1262 h465
    simpa only [he] using hs
  have h1264 : L 7 3 ∈ ([1] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_273 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h1260 h502 (by simpa only [he] using h504)
    exact hs
  have h1265 : A 8 3 ∈ ([5] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_274 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h1260 h502 (by simpa only [he] using h504)
    simpa only [he] using hs
  have h1266 : A 9 2 ∈ ([15] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_275 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h1265 h373 (by simpa only [he] using h505)
    simpa only [he] using hs
  have h1267 : A 9 3 ∈ ([5,6,7,9,10,11,12,14,15] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_276 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1265 h461 (by simpa only [he] using h506)
    simpa only [he] using hs
  have h1268 : L 9 2 ∈ ([1] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_277 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h1266 h374 (by simpa only [he] using h507)
    exact hs
  have h1269 : A 10 2 ∈ ([11] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_278 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h1266 h374 (by simpa only [he] using h507)
    simpa only [he] using hs
  have h1271 : H 10 2 ∈ ([1] : List Nat) := by
    have he : H 10 2 = (((A 10 2)+(H 10 1))/10) := r.high 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_279 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h1269 h375
    simpa only [he] using hs
  have h1272 : A 10 3 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_280 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1269 h437 h1271 (by simpa only [he] using h412)
    exact hs
  have h1273 : L 6 4 ∈ ([1] : List Nat) := by
    have he : L 6 3 = (((A 6 4)+(L 6 4))/10) := r.low 6 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ h1262 (by simpa only [he] using h1261)
    exact hs
  have h1276 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 7 3 = (((A 7 4)+(L 7 4))/10) := r.low 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ (by simpa only [he] using h1264)
    exact hs
  have h1277 : A 9 3 ∈ ([9,10,11,12,14,15] : List Nat) := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_281 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h1267 (by simpa only [he] using h1268)
    exact hs
  have h1278 : A 9 3 ∈ ([9,11,12,14] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_282 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1277 h436 (by simpa only [he] using h1272)
    exact hs
  have h1280 : A 6 5 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 6 4 = (((A 6 5)+(L 6 5))/10) := r.low 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ (by simpa only [he] using h1273)
    exact hs
  have h1282 : A 7 4 ∈ ([9] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_283 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h1262 h1273 h1280 h1263 (by simpa only [he] using h1276)
    simpa only [he] using hs
  have h1285 : L 7 4 ∈ ([1] : List Nat) := by
    have he : L 7 3 = (((A 7 4)+(L 7 4))/10) := r.low 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ h1282 (by simpa only [he] using h1264)
    exact hs
  have h1287 : A 8 4 ∈ ([0] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_284 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h1282 h1285 h511
    simpa only [he] using hs
  have h1288 : False := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_285 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1265 h1287 h461 (by simpa only [he] using h1278)
    exact hs
  exact h1288

theorem node_002 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h200 : A 10 1 ∈ ([11] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h220 : A 11 1 ∈ ([4] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h320 : A 16 1 ∈ ([11] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h340 : A 17 1 ∈ ([6] : List Nat))
    (h372 : A 8 2 ∈ ([9] : List Nat))
    (h373 : H 8 2 ∈ ([1] : List Nat))
    (h374 : H 9 1 ∈ ([0] : List Nat))
    (h375 : H 10 1 ∈ ([1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h382 : A 12 2 ∈ ([3,4,13,14] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h387 : A 14 2 ∈ ([9] : List Nat))
    (h388 : H 14 2 ∈ ([0] : List Nat))
    (h389 : H 15 1 ∈ ([1] : List Nat))
    (h390 : H 16 1 ∈ ([1] : List Nat))
    (h391 : A 16 2 ∈ ([3,4,13,14] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h407 : L 8 2 ∈ ([0] : List Nat))
    (h412 : A 11 2 ∈ ([1,2,6,7] : List Nat))
    (h413 : L 14 2 ∈ ([1] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h437 : A 10 3 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h441 : A 15 2 ∈ ([1,6] : List Nat))
    (h442 : A 12 3 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h470 : A 13 3 ∈ ([5,7,8] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h472 : A 15 3 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h502 : H 7 2 ∈ ([0] : List Nat))
    (h503 : A 7 3 ∈ ([10,12] : List Nat))
    (h504 : A 8 3 ∈ ([0,1,5] : List Nat))
    (h505 : A 9 2 ∈ ([10,11,15] : List Nat))
    (h506 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h507 : A 10 2 ∈ ([1,2,11] : List Nat))
    (h510 : A 6 4 ∈ ([7,8,9,17,18] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h513 : A 5 4 ∈ ([3,4,8,9] : List Nat))
    (h514 : A 4 5 ∈ ([0,1,2,3,4,7,8,9,10,11,12,13,14,17,18] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat)) : False := by
  have h516 : A 13 3 ∈ ([5] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_097 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h470 (by simpa only [he] using h515)
    exact hs
  have h517 : A 15 2 ∈ ([1] : List Nat) := by
    have he : A 15 2 = (((A 14 2)+(L 14 2))%10+((A 14 3)+(H 14 2))%10) := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_098 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h387 h413 h515 h388 (by simpa only [he] using h441)
    simpa only [he] using hs
  have h518 : A 15 3 ∈ ([1,2,3,4,5,6,7,8,9,10,11] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_099 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h515 h471 (by simpa only [he] using h472)
    simpa only [he] using hs
  have h519 : A 16 2 ∈ ([3,4] : List Nat) := by
    have he : A 16 2 = (((A 15 2)+(L 15 2))%10+((A 15 2)+(H 15 1))%10) := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_188 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h517 h389 (by simpa only [he] using h391)
    simpa only [he] using hs
  have h520 : L 16 1 ∈ ([0] : List Nat) := by
    have he : L 16 1 = (((A 16 2)+(L 16 2))/10) := r.low 16 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_189 ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨L 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).2.1)⟩ h519
    simpa only [he] using hs
  have h521 : A 16 2 ∈ ([4] : List Nat) := by
    have he : A 17 1 = (((A 16 1)+(L 16 1))%10+((A 16 2)+(H 16 1))%10) := r.even 16 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_100 ⟨A 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).1)⟩ ⟨L 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.1)⟩ ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨H 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.2)⟩ h320 h520 h519 h390 (by simpa only [he] using h340)
    exact hs
  have h524 : A 12 3 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_101 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h442 (by simpa only [he] using h516)
    exact hs
  have h525 : A 12 4 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_102 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h442 (by simpa only [he] using h516)
    exact hs
  have h526 : L 15 2 ∈ ([1] : List Nat) := by
    have he : A 16 2 = (((A 15 2)+(L 15 2))%10+((A 15 2)+(H 15 1))%10) := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_193 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h517 h389 (by simpa only [he] using h521)
    exact hs
  have h527 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_103 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h438 (by simpa only [he] using h524)
    exact hs
  have h528 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_104 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ (by simpa only [he] using h525)
    exact hs
  have h529 : A 15 3 ∈ ([9,10,11] : List Nat) := by
    have he : L 15 2 = (((A 15 3)+(L 15 3))/10) := r.low 15 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_105 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ h518 (by simpa only [he] using h526)
    exact hs
  have h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_106 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h515 h471 (by simpa only [he] using h529)
    exact hs
  have h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_107 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h529 h445
    simpa only [he] using hs
  have h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_108 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h473 (by simpa only [he] using h530)
    exact hs
  have cases2 : A 7 3=10 ∨ A 7 3=12 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h503
  rcases cases2 with hc2_0 | hc2_1
  ·
    have h535 : A 7 3 ∈ ([10] : List Nat) := by simpa using hc2_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_003 A L H r h48 h49 h88 h200 h208 h220 h228 h240 h260 h328 h372 h373 h374 h375 h378 h381 h382 h384 h397 h401 h402 h405 h407 h412 h414 h418 h421 h422 h423 h424 h436 h437 h438 h445 h450 h453 h454 h455 h461 h465 h471 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h502 h504 h505 h506 h507 h510 h511 h513 h514 h515 h516 h524 h525 h527 h528 h529 h530 h531 h532 h535
  ·
    have h1260 : A 7 3 ∈ ([12] : List Nat) := by simpa using hc2_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_036 A L H r h372 h373 h374 h375 h407 h412 h436 h437 h461 h465 h496 h502 h504 h505 h506 h507 h510 h511 h1260

theorem node_041 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h1350 : A 5 4 ∈ ([3] : List Nat)) : False := by
  have h1351 : A 4 4 ∈ ([9] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_209 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h1324 (by simpa only [he] using h1350)
    exact hs
  have h1352 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_210 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h1324 (by simpa only [he] using h1350)
    exact hs
  have h1361 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_211 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h1351 h1352
    simpa only [he] using hs
  have h1362 : False := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_212 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h1361 h1351 (by simpa only [he] using h497)
    exact hs
  exact h1362

theorem node_046 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1414 : L 10 2 ∈ ([0] : List Nat))
    (h1416 : A 10 3 ∈ ([0,4,5] : List Nat))
    (h1418 : A 9 3 ∈ ([1,2,9] : List Nat))
    (h1424 : L 11 2 ∈ ([0] : List Nat)) : False := by
  have h1426 : A 11 2 ∈ ([2,7] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_140 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h1424 h378 (by simpa only [he] using h1319)
    exact hs
  have h1427 : A 12 2 ∈ ([4,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_141 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h1424 h378 (by simpa only [he] using h1319)
    simpa only [he] using hs
  have h1429 : L 12 1 ∈ ([0] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_142 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h1427 h381 (by simpa only [he] using h260)
    exact hs
  have h1436 : A 10 3 ∈ ([0,5] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_143 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1414 h1416 h1315 (by simpa only [he] using h1426)
    exact hs
  have h1437 : A 12 2 ∈ ([4] : List Nat) := by
    have he : L 12 1 = (((A 12 2)+(L 12 2))/10) := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_144 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h1427 (by simpa only [he] using h1429)
    exact hs
  have h1442 : A 9 3 ∈ ([2,9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_145 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1418 h436 (by simpa only [he] using h1436)
    exact hs
  have h1443 : A 11 2 ∈ ([2] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_146 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1426 h1424 h378 (by simpa only [he] using h1437)
    exact hs
  have h1445 : A 10 3 ∈ ([0] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_147 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1414 h1436 h1315 (by simpa only [he] using h1443)
    exact hs
  have h1447 : A 9 3 ∈ ([9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_148 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1442 h436 (by simpa only [he] using h1445)
    exact hs
  have h1448 : L 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_149 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1442 h436 (by simpa only [he] using h1445)
    exact hs
  have h1452 : False := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_258 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h1447 h1448 (by simpa only [he] using h1322)
    exact hs
  exact h1452

theorem node_047 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat))
    (h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat))
    (h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat))
    (h1414 : L 10 2 ∈ ([0] : List Nat))
    (h1416 : A 10 3 ∈ ([0,4,5] : List Nat))
    (h1417 : H 10 3 ∈ ([0] : List Nat))
    (h1418 : A 9 3 ∈ ([1,2,9] : List Nat))
    (h1419 : A 8 4 ∈ ([0,1,7,8,10,11] : List Nat))
    (h1453 : L 11 2 ∈ ([1] : List Nat)) : False := by
  have h1454 : A 11 3 ∈ ([11,12,13] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_306 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h1348 (by simpa only [he] using h1453)
    exact hs
  have h1455 : A 11 2 ∈ ([6] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_151 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h1453 h378 (by simpa only [he] using h1319)
    exact hs
  have h1456 : A 12 2 ∈ ([13] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_307 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h1453 h378 (by simpa only [he] using h1319)
    simpa only [he] using hs
  have h1458 : A 12 3 ∈ ([3,4,5,6] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_308 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1454 h438 (by simpa only [he] using h1344)
    simpa only [he] using hs
  have h1461 : L 12 2 ∈ ([0] : List Nat) := by
    have he : L 12 2 = (((A 12 3)+(L 12 3))/10) := r.low 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_309 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h1458
    simpa only [he] using hs
  have h1462 : H 12 2 ∈ ([1] : List Nat) := by
    have he : H 12 2 = (((A 12 2)+(H 12 1))/10) := r.high 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_033 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h1456 h381
    simpa only [he] using hs
  have h1463 : A 12 3 ∈ ([5] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_310 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1456 h1461 h1458 h1462 (by simpa only [he] using h1343)
    exact hs
  have h1469 : A 10 3 ∈ ([4,5] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_311 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h1416 h1417 (by simpa only [he] using h1454)
    exact hs
  have h1470 : A 10 4 ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_312 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h1416 h1417 (by simpa only [he] using h1454)
    exact hs
  have h1471 : A 10 3 ∈ ([4] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_313 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1414 h1469 h1315 (by simpa only [he] using h1455)
    exact hs
  have h1472 : A 11 3 ∈ ([12] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_314 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1454 h438 (by simpa only [he] using h1463)
    exact hs
  have h1478 : A 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_155 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1418 h436 (by simpa only [he] using h1471)
    exact hs
  have h1479 : L 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_156 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1418 h436 (by simpa only [he] using h1471)
    exact hs
  have h1480 : A 10 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_315 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h1471 h1470 h1417 (by simpa only [he] using h1472)
    exact hs
  have h1481 : A 9 4 ∈ ([3,4,8,9,13,14,18] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_316 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ (by simpa only [he] using h1480)
    exact hs
  have h1484 : A 8 4 ∈ ([0,10] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_158 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h1419 h461 (by simpa only [he] using h1478)
    exact hs
  have h1485 : H 9 3 ∈ ([0] : List Nat) := by
    have he : H 9 3 = (((A 9 3)+(H 9 2))/10) := r.high 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_098 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1478 h436
    simpa only [he] using hs
  have h1486 : A 9 4 ∈ ([9,13,14,18] : List Nat) := by
    have he : L 9 3 = (((A 9 4)+(L 9 4))/10) := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_317 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h1481 (by simpa only [he] using h1479)
    exact hs
  have h1488 : A 9 4 ∈ ([9] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_318 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1484 (by simpa only [he] using h1486)
    simpa only [he] using hs
  have h1490 : L 9 4 ∈ ([0] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_319 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1488 h1485 (by simpa only [he] using h1480)
    exact hs
  have h1497 : False := by
    have he : L 9 3 = (((A 9 4)+(L 9 4))/10) := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h1488 h1490 (by simpa only [he] using h1479)
    exact hs
  exact h1497

theorem node_045 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat))
    (h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat))
    (h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat))
    (h1371 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h1414 : L 10 2 ∈ ([0] : List Nat)) : False := by
  have h1415 : A 10 3 ∈ ([0,3,4,5] : List Nat) := by
    have he : L 10 2 = (((A 10 3)+(L 10 3))/10) := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_132 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h1316 (by simpa only [he] using h1414)
    exact hs
  have h1416 : A 10 3 ∈ ([0,4,5] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_133 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1414 h1415 h1315 (by simpa only [he] using h1317)
    exact hs
  have h1417 : H 10 3 ∈ ([0] : List Nat) := by
    have he : H 10 3 = (((A 10 3)+(H 10 2))/10) := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_134 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1416 h1315
    simpa only [he] using hs
  have h1418 : A 9 3 ∈ ([1,2,9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_135 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1327 h436 (by simpa only [he] using h1416)
    exact hs
  have h1419 : A 8 4 ∈ ([0,1,7,8,10,11] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_136 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h1371 h461 (by simpa only [he] using h1418)
    exact hs
  have cases45 : L 11 2=0 ∨ L 11 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h228
  rcases cases45 with hc45_0 | hc45_1
  ·
    have h1424 : L 11 2 ∈ ([0] : List Nat) := by simpa using hc45_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_046 A L H r h240 h260 h378 h381 h436 h1314 h1315 h1317 h1319 h1322 h1414 h1416 h1418 h1424
  ·
    have h1453 : L 11 2 ∈ ([1] : List Nat) := by simpa using hc45_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_047 A L H r h378 h381 h436 h438 h461 h1314 h1315 h1317 h1319 h1326 h1343 h1344 h1348 h1414 h1416 h1417 h1418 h1419 h1453

theorem node_050 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1565 : L 16 2 ∈ ([0] : List Nat)) : False := by
  have h1566 : A 16 3 ∈ ([9] : List Nat) := by
    have he : L 16 2 = (((A 16 3)+(L 16 3))/10) := r.low 16 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_255 ⟨A 16 3,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 3).1)⟩ ⟨L 16 3,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 3).2.1)⟩ h1302 (by simpa only [he] using h1565)
    exact hs
  have h1571 : A 15 3 ∈ ([9] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_256 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h1299 h445 (by simpa only [he] using h1566)
    exact hs
  have h1572 : L 15 3 ∈ ([1] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_257 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h1299 h445 (by simpa only [he] using h1566)
    exact hs
  have h1575 : False := by
    have he : L 15 2 = (((A 15 3)+(L 15 3))/10) := r.low 15 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_258 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ h1571 h1572 (by simpa only [he] using h1298)
    exact hs
  exact h1575

theorem node_053 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1582 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h1583 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1584 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h1586 : H 4 5 ∈ ([1] : List Nat))
    (h1593 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h1594 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1584 h1401 (by simpa only [he] using h1593)
    exact hs
  have h1595 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1584 h1401 (by simpa only [he] using h1593)
    exact hs
  have h1596 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h1593 h1408 (by simpa only [he] using h1363)
    exact hs
  have h1597 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1593 h1586 (by simpa only [he] using h1543)
    exact hs
  have h1598 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1582 h1583 (by simpa only [he] using h1594)
    exact hs
  have h1599 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1594 h1595 (by simpa only [he] using h1411)
    exact hs
  have h1600 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h1595)
    exact hs
  have h1601 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1593 (by simpa only [he] using h1596)
    exact hs
  have h1602 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h1597 (by simpa only [he] using h1601)
    exact hs
  have h1603 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1593 h1601 h1602 h1586 (by simpa only [he] using h1543)
    exact hs
  have h1604 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1582 h1598 (by simpa only [he] using h1599)
    exact hs
  have h1606 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1604 (by simpa only [he] using h1600)
    simpa only [he] using hs
  have h1607 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1606 h1413 (by simpa only [he] using h1603)
    exact hs
  have h1608 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1606 h1413 (by simpa only [he] using h1603)
    exact hs
  have h1614 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h1607 h1608 (by simpa only [he] using h1595)
    exact hs
  exact h1614

theorem node_054 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1615 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h1618 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1615
    simpa only [he] using hs
  have h1619 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h1618 h1615 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h1619

theorem node_052 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1377 : A 2 3 ∈ ([5] : List Nat))
    (h1378 : H 2 3 ∈ ([0] : List Nat))
    (h1393 : A 3 3 ∈ ([11] : List Nat))
    (h1397 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h1399 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h1400 : A 3 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1409 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1412 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1578 : L 2 3 ∈ ([0] : List Nat)) : False := by
  have h1579 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h1578)
    exact hs
  have h1580 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h1578 h1579 h1378 (by simpa only [he] using h1393)
    exact hs
  have h1581 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1580 h1378
    simpa only [he] using hs
  have h1582 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1580 h1399 h1581 (by simpa only [he] using h1400)
    exact hs
  have h1583 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1582 (by simpa only [he] using h1412)
    exact hs
  have h1584 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1582 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h1585 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1584 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h1586 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1585 h1408
    simpa only [he] using hs
  have cases52 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1585
  rcases cases52 with hc52_0 | hc52_1
  ·
    have h1593 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc52_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_053 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h1582 h1583 h1584 h1586 h1593
  ·
    have h1615 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc52_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_054 A L H r h1363 h1407 h1408 h1615

theorem node_056 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1626 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h1628 : H 4 5 ∈ ([1] : List Nat))
    (h1639 : A 2 5 ∈ ([2] : List Nat))
    (h1640 : H 2 5 ∈ ([0] : List Nat))
    (h1651 : L 2 5 ∈ ([1] : List Nat))
    (h1652 : A 2 6 ∈ ([11,12,16] : List Nat))
    (h1653 : H 2 6 ∈ ([1] : List Nat))
    (h1655 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h1658 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h1659 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1626 h1401 (by simpa only [he] using h1658)
    exact hs
  have h1660 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1626 h1401 (by simpa only [he] using h1658)
    exact hs
  have h1661 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h1658 h1408 (by simpa only [he] using h1363)
    exact hs
  have h1662 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1658 h1628 (by simpa only [he] using h1543)
    exact hs
  have h1663 : A 2 6 ∈ ([11,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1639 h1651 h1652 h1640 (by simpa only [he] using h1659)
    exact hs
  have h1664 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1659 h1660 (by simpa only [he] using h1411)
    exact hs
  have h1665 : A 3 6 ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h1655 (by simpa only [he] using h1660)
    exact hs
  have h1666 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1658 (by simpa only [he] using h1661)
    exact hs
  have h1667 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1665 h1413 (by simpa only [he] using h1662)
    simpa only [he] using hs
  have h1668 : A 4 6 ∈ ([9,10,11,12,13,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h1667 (by simpa only [he] using h1666)
    exact hs
  have h1669 : A 4 6 ∈ ([10,11,12,13,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1658 h1666 h1668 h1628 (by simpa only [he] using h1543)
    exact hs
  have h1671 : A 2 6 ∈ ([11] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1639 h1651 h1663 h1640 (by simpa only [he] using h1664)
    exact hs
  have h1673 : A 3 6 ∈ ([9,10,11] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1671 h1653 (by simpa only [he] using h1665)
    simpa only [he] using hs
  have h1674 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1673 h1413 (by simpa only [he] using h1669)
    exact hs
  have h1675 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1673 h1413 (by simpa only [he] using h1669)
    exact hs
  have h1685 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h1674 h1675 (by simpa only [he] using h1660)
    exact hs
  exact h1685

theorem node_057 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1686 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h1689 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1686
    simpa only [he] using hs
  have h1690 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h1689 h1686 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h1690

theorem node_055 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1377 : A 2 3 ∈ ([5] : List Nat))
    (h1378 : H 2 3 ∈ ([0] : List Nat))
    (h1383 : A 0 4 ∈ ([12] : List Nat))
    (h1386 : H 1 4 ∈ ([0] : List Nat))
    (h1393 : A 3 3 ∈ ([11] : List Nat))
    (h1397 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h1399 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h1400 : A 3 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1404 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h1405 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1409 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h1410 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1412 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1620 : L 2 3 ∈ ([1] : List Nat)) : False := by
  have h1621 : A 2 4 ∈ ([15,16] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h1620)
    exact hs
  have h1622 : A 2 4 ∈ ([15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h1620 h1621 h1378 (by simpa only [he] using h1393)
    exact hs
  have h1623 : H 2 4 ∈ ([1] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1622 h1378
    simpa only [he] using hs
  have h1624 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1622 h1399 h1623 (by simpa only [he] using h1400)
    exact hs
  have h1625 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1624 (by simpa only [he] using h1412)
    exact hs
  have h1626 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1624 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h1627 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1626 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h1628 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1627 h1408
    simpa only [he] using hs
  have h1629 : A 1 4 ∈ ([7] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h1622)
    exact hs
  have h1630 : L 1 4 ∈ ([1] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h1622)
    exact hs
  have h1631 : A 0 5 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1383 h1410 h492 (by simpa only [he] using h1629)
    exact hs
  have h1632 : A 1 5 ∈ ([10,11,15,16] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h1405 (by simpa only [he] using h1630)
    exact hs
  have h1633 : A 0 6 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1631 (by simpa only [he] using h1632)
    exact hs
  have h1634 : A 1 5 ∈ ([10,11] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1631 (by simpa only [he] using h1632)
    simpa only [he] using hs
  have h1635 : H 1 5 ∈ ([1] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1634 h1386
    simpa only [he] using hs
  have h1636 : A 2 5 ∈ ([1,2] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1634 h1386 (by simpa only [he] using h1624)
    simpa only [he] using hs
  have h1637 : A 1 6 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h1633
    simpa only [he] using hs
  have h1638 : L 2 4 ∈ ([0] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h1636
    simpa only [he] using hs
  have h1639 : A 2 5 ∈ ([2] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1622 h1638 h1636 h1623 (by simpa only [he] using h1400)
    exact hs
  have h1640 : H 2 5 ∈ ([0] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1639 h1623
    simpa only [he] using hs
  have h1641 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1639 h1625 h1640 (by simpa only [he] using h1626)
    exact hs
  have h1643 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1634 h1386 (by simpa only [he] using h1639)
    exact hs
  have h1644 : A 1 6 ∈ ([5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h1637 h1635 (by simpa only [he] using h1641)
    exact hs
  have h1645 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1641
    simpa only [he] using hs
  have h1647 : A 1 6 ∈ ([5,6,7,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h1644 (by simpa only [he] using h1643)
    exact hs
  have h1650 : A 2 6 ∈ ([11,12,13,16,17] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h1647 h1635 (by simpa only [he] using h1641)
    simpa only [he] using hs
  have h1651 : L 2 5 ∈ ([1] : List Nat) := by
    have he : L 2 5 = (((A 2 6)+(L 2 6))/10) := r.low 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ h1650
    simpa only [he] using hs
  have h1652 : A 2 6 ∈ ([11,12,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1639 h1651 h1650 h1640 (by simpa only [he] using h1626)
    exact hs
  have h1653 : H 2 6 ∈ ([1] : List Nat) := by
    have he : H 2 6 = (((A 2 6)+(H 2 5))/10) := r.high 2 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1652 h1640
    simpa only [he] using hs
  have h1655 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1652 h1653 (by simpa only [he] using h1645)
    simpa only [he] using hs
  have cases55 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1627
  rcases cases55 with hc55_0 | hc55_1
  ·
    have h1658 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc55_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_056 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h1626 h1628 h1639 h1640 h1651 h1652 h1653 h1655 h1658
  ·
    have h1686 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc55_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_057 A L H r h1363 h1407 h1408 h1686

theorem node_051 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1377 : A 2 3 ∈ ([5] : List Nat))
    (h1378 : H 2 3 ∈ ([0] : List Nat))
    (h1383 : A 0 4 ∈ ([12] : List Nat))
    (h1386 : H 1 4 ∈ ([0] : List Nat))
    (h1393 : A 3 3 ∈ ([11] : List Nat))
    (h1397 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h1399 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h1400 : A 3 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1404 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h1405 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1409 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h1410 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1412 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat)) : False := by
  have cases51 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases51 with hc51_0 | hc51_1
  ·
    have h1578 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc51_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_052 A L H r h1363 h1377 h1378 h1393 h1397 h1399 h1400 h1401 h1407 h1408 h1409 h1411 h1412 h1413 h1543 h1578
  ·
    have h1620 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc51_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_055 A L H r h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h1620

theorem node_049 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1377 : A 2 3 ∈ ([5] : List Nat))
    (h1378 : H 2 3 ∈ ([0] : List Nat))
    (h1383 : A 0 4 ∈ ([12] : List Nat))
    (h1386 : H 1 4 ∈ ([0] : List Nat))
    (h1393 : A 3 3 ∈ ([11] : List Nat))
    (h1397 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h1399 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h1400 : A 3 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1404 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h1405 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1409 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h1410 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1412 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat)) : False := by
  have cases49 : L 16 2=0 ∨ L 16 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h328
  rcases cases49 with hc49_0 | _hc49_1
  ·
    have h1565 : L 16 2 ∈ ([0] : List Nat) := by simpa using hc49_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_050 A L H r h445 h1298 h1299 h1302 h1565
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_051 A L H r h49 h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543

#print axioms node_003
#print axioms node_036
#print axioms node_002
#print axioms node_041
#print axioms node_046
#print axioms node_047
#print axioms node_045
#print axioms node_050
#print axioms node_053
#print axioms node_054
#print axioms node_052
#print axioms node_056
#print axioms node_057
#print axioms node_055
#print axioms node_051
#print axioms node_049
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
