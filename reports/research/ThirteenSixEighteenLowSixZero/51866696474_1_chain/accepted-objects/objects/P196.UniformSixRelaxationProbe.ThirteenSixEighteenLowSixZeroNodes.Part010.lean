import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part009

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_168 (A L H : Nat → Nat → Nat)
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
  have cases168 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases168 with hc168_0 | hc168_1
  ·
    have h3567 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc168_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_169 A L H r h1363 h1377 h1378 h1393 h1397 h1399 h1400 h1401 h1407 h1408 h1409 h1411 h1412 h1413 h1543 h3567
  ·
    have h3609 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc168_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_172 A L H r h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h3609

theorem node_177 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h3697 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h3698 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h3699 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h3701 : H 4 5 ∈ ([1] : List Nat))
    (h3708 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h3709 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3699 h1401 (by simpa only [he] using h3708)
    exact hs
  have h3710 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3699 h1401 (by simpa only [he] using h3708)
    exact hs
  have h3711 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3708 h1408 (by simpa only [he] using h1363)
    exact hs
  have h3712 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3708 h3701 (by simpa only [he] using h1543)
    exact hs
  have h3713 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3697 h3698 (by simpa only [he] using h3709)
    exact hs
  have h3714 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3709 h3710 (by simpa only [he] using h1411)
    exact hs
  have h3715 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h3710)
    exact hs
  have h3716 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3708 (by simpa only [he] using h3711)
    exact hs
  have h3717 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h3712 (by simpa only [he] using h3716)
    exact hs
  have h3718 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3708 h3716 h3717 h3701 (by simpa only [he] using h1543)
    exact hs
  have h3719 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3697 h3713 (by simpa only [he] using h3714)
    exact hs
  have h3721 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3719 (by simpa only [he] using h3715)
    simpa only [he] using hs
  have h3722 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3721 h1413 (by simpa only [he] using h3718)
    exact hs
  have h3723 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3721 h1413 (by simpa only [he] using h3718)
    exact hs
  have h3729 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3722 h3723 (by simpa only [he] using h3710)
    exact hs
  exact h3729

theorem node_178 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h3730 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h3733 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3730
    simpa only [he] using hs
  have h3734 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3733 h3730 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h3734

theorem node_176 (A L H : Nat → Nat → Nat)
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
    (h3693 : L 2 3 ∈ ([0] : List Nat)) : False := by
  have h3694 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h3693)
    exact hs
  have h3695 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h3693 h3694 h1378 (by simpa only [he] using h1393)
    exact hs
  have h3696 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3695 h1378
    simpa only [he] using hs
  have h3697 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3695 h1399 h3696 (by simpa only [he] using h1400)
    exact hs
  have h3698 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3697 (by simpa only [he] using h1412)
    exact hs
  have h3699 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3697 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h3700 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3699 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h3701 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h3700 h1408
    simpa only [he] using hs
  have cases176 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h3700
  rcases cases176 with hc176_0 | hc176_1
  ·
    have h3708 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc176_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_177 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h3697 h3698 h3699 h3701 h3708
  ·
    have h3730 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc176_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_178 A L H r h1363 h1407 h1408 h3730

theorem node_180 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h3741 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h3743 : H 4 5 ∈ ([1] : List Nat))
    (h3754 : A 2 5 ∈ ([2] : List Nat))
    (h3755 : H 2 5 ∈ ([0] : List Nat))
    (h3766 : L 2 5 ∈ ([1] : List Nat))
    (h3767 : A 2 6 ∈ ([11,12,16] : List Nat))
    (h3768 : H 2 6 ∈ ([1] : List Nat))
    (h3770 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h3773 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h3774 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3741 h1401 (by simpa only [he] using h3773)
    exact hs
  have h3775 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3741 h1401 (by simpa only [he] using h3773)
    exact hs
  have h3776 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3773 h1408 (by simpa only [he] using h1363)
    exact hs
  have h3777 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3773 h3743 (by simpa only [he] using h1543)
    exact hs
  have h3778 : A 2 6 ∈ ([11,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3754 h3766 h3767 h3755 (by simpa only [he] using h3774)
    exact hs
  have h3779 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3774 h3775 (by simpa only [he] using h1411)
    exact hs
  have h3780 : A 3 6 ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3770 (by simpa only [he] using h3775)
    exact hs
  have h3781 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3773 (by simpa only [he] using h3776)
    exact hs
  have h3782 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3780 h1413 (by simpa only [he] using h3777)
    simpa only [he] using hs
  have h3783 : A 4 6 ∈ ([9,10,11,12,13,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h3782 (by simpa only [he] using h3781)
    exact hs
  have h3784 : A 4 6 ∈ ([10,11,12,13,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3773 h3781 h3783 h3743 (by simpa only [he] using h1543)
    exact hs
  have h3786 : A 2 6 ∈ ([11] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3754 h3766 h3778 h3755 (by simpa only [he] using h3779)
    exact hs
  have h3788 : A 3 6 ∈ ([9,10,11] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3786 h3768 (by simpa only [he] using h3780)
    simpa only [he] using hs
  have h3789 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3788 h1413 (by simpa only [he] using h3784)
    exact hs
  have h3790 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3788 h1413 (by simpa only [he] using h3784)
    exact hs
  have h3800 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3789 h3790 (by simpa only [he] using h3775)
    exact hs
  exact h3800

theorem node_181 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h3801 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h3804 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3801
    simpa only [he] using hs
  have h3805 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3804 h3801 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h3805

theorem node_179 (A L H : Nat → Nat → Nat)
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
    (h3735 : L 2 3 ∈ ([1] : List Nat)) : False := by
  have h3736 : A 2 4 ∈ ([15,16] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h3735)
    exact hs
  have h3737 : A 2 4 ∈ ([15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h3735 h3736 h1378 (by simpa only [he] using h1393)
    exact hs
  have h3738 : H 2 4 ∈ ([1] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3737 h1378
    simpa only [he] using hs
  have h3739 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3737 h1399 h3738 (by simpa only [he] using h1400)
    exact hs
  have h3740 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3739 (by simpa only [he] using h1412)
    exact hs
  have h3741 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3739 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h3742 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3741 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h3743 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h3742 h1408
    simpa only [he] using hs
  have h3744 : A 1 4 ∈ ([7] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h3737)
    exact hs
  have h3745 : L 1 4 ∈ ([1] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h3737)
    exact hs
  have h3746 : A 0 5 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1383 h1410 h492 (by simpa only [he] using h3744)
    exact hs
  have h3747 : A 1 5 ∈ ([10,11,15,16] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h1405 (by simpa only [he] using h3745)
    exact hs
  have h3748 : A 0 6 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3746 (by simpa only [he] using h3747)
    exact hs
  have h3749 : A 1 5 ∈ ([10,11] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3746 (by simpa only [he] using h3747)
    simpa only [he] using hs
  have h3750 : H 1 5 ∈ ([1] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3749 h1386
    simpa only [he] using hs
  have h3751 : A 2 5 ∈ ([1,2] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3749 h1386 (by simpa only [he] using h3739)
    simpa only [he] using hs
  have h3752 : A 1 6 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h3748
    simpa only [he] using hs
  have h3753 : L 2 4 ∈ ([0] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h3751
    simpa only [he] using hs
  have h3754 : A 2 5 ∈ ([2] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3737 h3753 h3751 h3738 (by simpa only [he] using h1400)
    exact hs
  have h3755 : H 2 5 ∈ ([0] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3754 h3738
    simpa only [he] using hs
  have h3756 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3754 h3740 h3755 (by simpa only [he] using h3741)
    exact hs
  have h3758 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3749 h1386 (by simpa only [he] using h3754)
    exact hs
  have h3759 : A 1 6 ∈ ([5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3752 h3750 (by simpa only [he] using h3756)
    exact hs
  have h3760 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3756
    simpa only [he] using hs
  have h3762 : A 1 6 ∈ ([5,6,7,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h3759 (by simpa only [he] using h3758)
    exact hs
  have h3765 : A 2 6 ∈ ([11,12,13,16,17] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3762 h3750 (by simpa only [he] using h3756)
    simpa only [he] using hs
  have h3766 : L 2 5 ∈ ([1] : List Nat) := by
    have he : L 2 5 = (((A 2 6)+(L 2 6))/10) := r.low 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ h3765
    simpa only [he] using hs
  have h3767 : A 2 6 ∈ ([11,12,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3754 h3766 h3765 h3755 (by simpa only [he] using h3741)
    exact hs
  have h3768 : H 2 6 ∈ ([1] : List Nat) := by
    have he : H 2 6 = (((A 2 6)+(H 2 5))/10) := r.high 2 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3767 h3755
    simpa only [he] using hs
  have h3770 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3767 h3768 (by simpa only [he] using h3760)
    simpa only [he] using hs
  have cases179 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h3742
  rcases cases179 with hc179_0 | hc179_1
  ·
    have h3773 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc179_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_180 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h3741 h3743 h3754 h3755 h3766 h3767 h3768 h3770 h3773
  ·
    have h3801 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc179_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_181 A L H r h1363 h1407 h1408 h3801

theorem node_175 (A L H : Nat → Nat → Nat)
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
  have cases175 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases175 with hc175_0 | hc175_1
  ·
    have h3693 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc175_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_176 A L H r h1363 h1377 h1378 h1393 h1397 h1399 h1400 h1401 h1407 h1408 h1409 h1411 h1412 h1413 h1543 h3693
  ·
    have h3735 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc175_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_179 A L H r h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h3735

theorem node_167 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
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
    (h2211 : L 14 3 ∈ ([0] : List Nat))
    (h2222 : A 15 3 ∈ ([7,8] : List Nat))
    (h2224 : A 16 3 ∈ ([14,15,16,17] : List Nat))
    (h3548 : A 14 4 ∈ ([1] : List Nat)) : False := by
  have h3550 : A 15 3 ∈ ([8] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_477 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h1289 h2211 h3548 h471 (by simpa only [he] using h2222)
    simpa only [he] using hs
  have h3552 : A 16 3 ∈ ([16,17] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_478 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h3550 h445 (by simpa only [he] using h2224)
    simpa only [he] using hs
  have cases167 : A 16 3=16 ∨ A 16 3=17 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h3552
  rcases cases167 with _hc167_0 | _hc167_1
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_168 A L H r h49 h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_175 A L H r h49 h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543

theorem node_087 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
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
    (h1527 : H 11 4 ∈ ([1] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1696 : A 12 4 ∈ ([11] : List Nat))
    (h1697 : H 12 4 ∈ ([1] : List Nat))
    (h1705 : H 11 5 ∈ ([0] : List Nat))
    (h1708 : L 12 4 ∈ ([1] : List Nat))
    (h1709 : H 12 5 ∈ ([1] : List Nat))
    (h2205 : A 11 5 ∈ ([8] : List Nat))
    (h2207 : A 13 4 ∈ ([10,11] : List Nat))
    (h2208 : A 13 5 ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h2209 : H 13 4 ∈ ([1] : List Nat))
    (h2210 : A 14 4 ∈ ([0,1,2] : List Nat))
    (h2211 : L 14 3 ∈ ([0] : List Nat))
    (h2212 : A 15 3 ∈ ([7,8,9] : List Nat))
    (h2213 : H 14 4 ∈ ([0] : List Nat))
    (h2214 : A 15 4 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat))
    (h2215 : A 16 3 ∈ ([9,14,15,16,17,18] : List Nat))
    (h2217 : A 12 5 ∈ ([17] : List Nat)) : False := by
  have h2218 : L 11 5 ∈ ([0] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h2205 h1527 (by simpa only [he] using h2217)
    exact hs
  have h2219 : A 13 4 ∈ ([10] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_446 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1696 h1708 h2217 h1697 (by simpa only [he] using h2207)
    simpa only [he] using hs
  have h2220 : A 13 5 ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 13 5 = (((A 12 5)+(L 12 5))%10+((A 12 6)+(H 12 5))%10) := r.even 12 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_447 ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨L 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.1)⟩ ⟨A 12 6,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 6).1)⟩ ⟨H 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.2)⟩ h2217 h1709 (by simpa only [he] using h2208)
    simpa only [he] using hs
  have h2221 : A 14 4 ∈ ([0,1] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_448 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h2219 h473 (by simpa only [he] using h2210)
    simpa only [he] using hs
  have h2222 : A 15 3 ∈ ([7,8] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_449 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h1289 h2211 h2221 h471 (by simpa only [he] using h2212)
    simpa only [he] using hs
  have h2223 : A 15 4 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11] : List Nat) := by
    have he : A 15 4 = (((A 14 4)+(L 14 4))%10+((A 14 5)+(H 14 4))%10) := r.even 14 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_450 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨H 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.2)⟩ h2221 h2213 (by simpa only [he] using h2214)
    simpa only [he] using hs
  have h2224 : A 16 3 ∈ ([14,15,16,17] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_451 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h2222 h445 (by simpa only [he] using h2215)
    simpa only [he] using hs
  have h2228 : A 11 6 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 11 5 = (((A 11 6)+(L 11 6))/10) := r.low 11 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 11 6,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 6).1)⟩ ⟨L 11 6,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 6).2.1)⟩ (by simpa only [he] using h2218)
    exact hs
  have cases87 : A 14 4=0 ∨ A 14 4=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h2221
  rcases cases87 with hc87_0 | hc87_1
  ·
    have h2230 : A 14 4 ∈ ([0] : List Nat) := by simpa using hc87_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_088 A L H r h49 h445 h471 h473 h480 h492 h1289 h1301 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h1705 h1709 h2209 h2211 h2213 h2217 h2219 h2220 h2222 h2223 h2224 h2228 h2230
  ·
    have h3548 : A 14 4 ∈ ([1] : List Nat) := by simpa using hc87_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_167 A L H r h49 h445 h471 h480 h492 h1289 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h2211 h2222 h2224 h3548

theorem node_183 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h2209 : H 13 4 ∈ ([1] : List Nat))
    (h3810 : L 13 4 ∈ ([0] : List Nat))
    (h3823 : A 13 5 ∈ ([8,9] : List Nat))
    (h3833 : A 14 5 ∈ ([0] : List Nat)) : False := by
  have h3834 : A 13 5 ∈ ([9] : List Nat) := by
    have he : A 14 5 = (((A 13 5)+(L 13 5))%10+((A 13 5)+(H 13 4))%10) := r.odd 13 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_488 ⟨A 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).1)⟩ ⟨L 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).2.1)⟩ ⟨H 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.2)⟩ h3823 h2209 (by simpa only [he] using h3833)
    exact hs
  have h3835 : L 13 5 ∈ ([1] : List Nat) := by
    have he : A 14 5 = (((A 13 5)+(L 13 5))%10+((A 13 5)+(H 13 4))%10) := r.odd 13 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_489 ⟨A 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).1)⟩ ⟨L 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).2.1)⟩ ⟨H 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.2)⟩ h3823 h2209 (by simpa only [he] using h3833)
    exact hs
  have h3845 : False := by
    have he : L 13 4 = (((A 13 5)+(L 13 5))/10) := r.low 13 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_258 ⟨A 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).1)⟩ ⟨L 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).2.1)⟩ h3834 h3835 (by simpa only [he] using h3810)
    exact hs
  exact h3845

theorem node_184 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h2213 : H 14 4 ∈ ([0] : List Nat))
    (h3811 : A 14 4 ∈ ([2] : List Nat))
    (h3827 : A 15 4 ∈ ([2,3,9] : List Nat))
    (h3846 : A 14 5 ∈ ([17] : List Nat)) : False := by
  have h3849 : L 14 4 ∈ ([1] : List Nat) := by
    have he : L 14 4 = (((A 14 5)+(L 14 5))/10) := r.low 14 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_490 ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨L 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).2.1)⟩ h3846
    simpa only [he] using hs
  have h3850 : False := by
    have he : A 15 4 = (((A 14 4)+(L 14 4))%10+((A 14 5)+(H 14 4))%10) := r.even 14 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_491 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨H 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.2)⟩ h3811 h3849 h3846 h2213 (by simpa only [he] using h3827)
    exact hs
  exact h3850

theorem node_182 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1696 : A 12 4 ∈ ([11] : List Nat))
    (h1697 : H 12 4 ∈ ([1] : List Nat))
    (h1708 : L 12 4 ∈ ([1] : List Nat))
    (h1709 : H 12 5 ∈ ([1] : List Nat))
    (h2207 : A 13 4 ∈ ([10,11] : List Nat))
    (h2208 : A 13 5 ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h2209 : H 13 4 ∈ ([1] : List Nat))
    (h2210 : A 14 4 ∈ ([0,1,2] : List Nat))
    (h2211 : L 14 3 ∈ ([0] : List Nat))
    (h2212 : A 15 3 ∈ ([7,8,9] : List Nat))
    (h2213 : H 14 4 ∈ ([0] : List Nat))
    (h2214 : A 15 4 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat))
    (h3806 : A 12 5 ∈ ([18] : List Nat)) : False := by
  have h3808 : A 13 4 ∈ ([11] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_479 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1696 h1708 h3806 h1697 (by simpa only [he] using h2207)
    simpa only [he] using hs
  have h3809 : A 13 5 ∈ ([8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 13 5 = (((A 12 5)+(L 12 5))%10+((A 12 6)+(H 12 5))%10) := r.even 12 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_480 ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨L 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.1)⟩ ⟨A 12 6,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 6).1)⟩ ⟨H 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.2)⟩ h3806 h1709 (by simpa only [he] using h2208)
    simpa only [he] using hs
  have h3810 : L 13 4 ∈ ([0] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_481 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h3808 h473 (by simpa only [he] using h2210)
    exact hs
  have h3811 : A 14 4 ∈ ([2] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_482 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h3808 h473 (by simpa only [he] using h2210)
    simpa only [he] using hs
  have h3812 : A 15 3 ∈ ([9] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_483 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h1289 h2211 h3811 h471 (by simpa only [he] using h2212)
    simpa only [he] using hs
  have h3813 : A 15 4 ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he : A 15 4 = (((A 14 4)+(L 14 4))%10+((A 14 5)+(H 14 4))%10) := r.even 14 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_484 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨H 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.2)⟩ h3811 h2213 (by simpa only [he] using h2214)
    simpa only [he] using hs
  have h3814 : L 15 3 ∈ ([0] : List Nat) := by
    have he : L 15 2 = (((A 15 3)+(L 15 3))/10) := r.low 15 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ h3812 (by simpa only [he] using h1298)
    exact hs
  have h3815 : A 15 4 ∈ ([2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 15 3 = (((A 15 4)+(L 15 4))/10) := r.low 15 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_028 ⟨A 15 4,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 4).1)⟩ ⟨L 15 4,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 4).2.1)⟩ h3813 (by simpa only [he] using h3814)
    exact hs
  have h3823 : A 13 5 ∈ ([8,9] : List Nat) := by
    have he : L 13 4 = (((A 13 5)+(L 13 5))/10) := r.low 13 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_485 ⟨A 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).1)⟩ ⟨L 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).2.1)⟩ h3809 (by simpa only [he] using h3810)
    exact hs
  have h3824 : A 14 5 ∈ ([0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 15 4 = (((A 14 4)+(L 14 4))%10+((A 14 5)+(H 14 4))%10) := r.even 14 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_055 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨H 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.2)⟩ h3811 h2213 (by simpa only [he] using h3815)
    exact hs
  have h3826 : A 14 5 ∈ ([0,17] : List Nat) := by
    have he : A 14 5 = (((A 13 5)+(L 13 5))%10+((A 13 5)+(H 13 4))%10) := r.odd 13 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_486 ⟨A 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).1)⟩ ⟨L 13 5,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 5).2.1)⟩ ⟨H 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.2)⟩ h3823 h2209 (by simpa only [he] using h3824)
    simpa only [he] using hs
  have h3827 : A 15 4 ∈ ([2,3,9] : List Nat) := by
    have he : A 15 4 = (((A 14 4)+(L 14 4))%10+((A 14 5)+(H 14 4))%10) := r.even 14 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_487 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨H 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.2)⟩ h3811 h3826 h2213 (by simpa only [he] using h3815)
    simpa only [he] using hs
  have cases182 : A 14 5=0 ∨ A 14 5=17 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h3826
  rcases cases182 with hc182_0 | hc182_1
  ·
    have h3833 : A 14 5 ∈ ([0] : List Nat) := by simpa using hc182_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_183 A L H r h2209 h3810 h3823 h3833
  ·
    have h3846 : A 14 5 ∈ ([17] : List Nat) := by simpa using hc182_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_184 A L H r h2213 h3811 h3827 h3846

theorem node_086 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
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
    (h1511 : A 13 4 ∈ ([9,10,11] : List Nat))
    (h1512 : A 14 4 ∈ ([0,1,2,9] : List Nat))
    (h1527 : H 11 4 ∈ ([1] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1696 : A 12 4 ∈ ([11] : List Nat))
    (h1697 : H 12 4 ∈ ([1] : List Nat))
    (h1699 : A 13 5 ∈ ([6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1705 : H 11 5 ∈ ([0] : List Nat))
    (h1706 : A 12 5 ∈ ([16,17,18] : List Nat))
    (h1708 : L 12 4 ∈ ([1] : List Nat))
    (h1709 : H 12 5 ∈ ([1] : List Nat))
    (h2205 : A 11 5 ∈ ([8] : List Nat)) : False := by
  have h2206 : A 12 5 ∈ ([17,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_437 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h2205 h1527 (by simpa only [he] using h1706)
    simpa only [he] using hs
  have h2207 : A 13 4 ∈ ([10,11] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_438 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1696 h1708 h2206 h1697 (by simpa only [he] using h1511)
    simpa only [he] using hs
  have h2208 : A 13 5 ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 13 5 = (((A 12 5)+(L 12 5))%10+((A 12 6)+(H 12 5))%10) := r.even 12 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_439 ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨L 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.1)⟩ ⟨A 12 6,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 6).1)⟩ ⟨H 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.2)⟩ h2206 h1709 (by simpa only [he] using h1699)
    simpa only [he] using hs
  have h2209 : H 13 4 ∈ ([1] : List Nat) := by
    have he : H 13 4 = (((A 13 4)+(H 13 3))/10) := r.high 13 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h2207 h473
    simpa only [he] using hs
  have h2210 : A 14 4 ∈ ([0,1,2] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_440 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h2207 h473 (by simpa only [he] using h1512)
    simpa only [he] using hs
  have h2211 : L 14 3 ∈ ([0] : List Nat) := by
    have he : L 14 3 = (((A 14 4)+(L 14 4))/10) := r.low 14 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_441 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ h2210
    simpa only [he] using hs
  have h2212 : A 15 3 ∈ ([7,8,9] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_442 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h1289 h2211 h2210 h471 (by simpa only [he] using h1299)
    simpa only [he] using hs
  have h2213 : H 14 4 ∈ ([0] : List Nat) := by
    have he : H 14 4 = (((A 14 4)+(H 14 3))/10) := r.high 14 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_443 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h2210 h471
    simpa only [he] using hs
  have h2214 : A 15 4 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he : A 15 4 = (((A 14 4)+(L 14 4))%10+((A 14 5)+(H 14 4))%10) := r.even 14 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_444 ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨L 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.1)⟩ ⟨A 14 5,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 5).1)⟩ ⟨H 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).2.2)⟩ h2210 h2213
    simpa only [he] using hs
  have h2215 : A 16 3 ∈ ([9,14,15,16,17,18] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_445 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h2212 h445 (by simpa only [he] using h1302)
    simpa only [he] using hs
  have cases86 : A 12 5=17 ∨ A 12 5=18 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h2206
  rcases cases86 with hc86_0 | hc86_1
  ·
    have h2217 : A 12 5 ∈ ([17] : List Nat) := by simpa using hc86_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_087 A L H r h49 h445 h471 h473 h480 h492 h1289 h1301 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1527 h1543 h1696 h1697 h1705 h1708 h1709 h2205 h2207 h2208 h2209 h2210 h2211 h2212 h2213 h2214 h2215 h2217
  ·
    have h3806 : A 12 5 ∈ ([18] : List Nat) := by simpa using hc86_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_182 A L H r h471 h473 h1289 h1298 h1696 h1697 h1708 h1709 h2207 h2208 h2209 h2210 h2211 h2212 h2213 h2214 h3806

theorem node_058 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1336 : L 13 3 ∈ ([1] : List Nat))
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
    (h1502 : H 10 3 ∈ ([1] : List Nat))
    (h1511 : A 13 4 ∈ ([9,10,11] : List Nat))
    (h1512 : A 14 4 ∈ ([0,1,2,9] : List Nat))
    (h1524 : H 11 3 ∈ ([1] : List Nat))
    (h1527 : H 11 4 ∈ ([1] : List Nat))
    (h1533 : A 12 3 ∈ ([5] : List Nat))
    (h1534 : H 12 3 ∈ ([0] : List Nat))
    (h1535 : A 12 4 ∈ ([1,2,11,12] : List Nat))
    (h1539 : A 10 4 ∈ ([8,17,18] : List Nat))
    (h1542 : A 12 5 ∈ ([5,6,7,8,9,15,16,17,18] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1546 : A 10 5 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat))
    (h1547 : A 11 5 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h1691 : A 11 4 ∈ ([15] : List Nat)) : False := by
  have h1692 : A 10 5 ∈ ([5,6,7,8,15,16,17,18] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_376 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1539 h1546 (by simpa only [he] using h1691)
    exact hs
  have h1693 : A 11 5 ∈ ([7,8,9,12,13,14,17,18] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_377 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h1692 (by simpa only [he] using h1547)
    simpa only [he] using hs
  have h1694 : A 12 4 ∈ ([11,12] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_378 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1691 h1524 (by simpa only [he] using h1535)
    simpa only [he] using hs
  have h1695 : L 12 3 ∈ ([1] : List Nat) := by
    have he : L 12 3 = (((A 12 4)+(L 12 4))/10) := r.low 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_365 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h1694
    simpa only [he] using hs
  have h1696 : A 12 4 ∈ ([11] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_379 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1533 h1695 h1694 h1534 (by simpa only [he] using h1333)
    exact hs
  have h1697 : H 12 4 ∈ ([1] : List Nat) := by
    have he : H 12 4 = (((A 12 4)+(H 12 3))/10) := r.high 12 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_076 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1696 h1534
    simpa only [he] using hs
  have h1698 : A 12 5 ∈ ([6,7,8,16,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_380 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1696 h1542 h1697 (by simpa only [he] using h1511)
    exact hs
  have h1699 : A 13 5 ∈ ([6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 13 5 = (((A 12 5)+(L 12 5))%10+((A 12 6)+(H 12 5))%10) := r.even 12 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_381 ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨L 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.1)⟩ ⟨A 12 6,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 6).1)⟩ ⟨H 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.2)⟩ h1698
    simpa only [he] using hs
  have h1701 : L 11 4 ∈ ([0] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_382 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1691 h1524 (by simpa only [he] using h1696)
    exact hs
  have h1702 : A 11 5 ∈ ([7,8,12,13,17,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_383 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h1693 h1527 (by simpa only [he] using h1698)
    exact hs
  have h1703 : A 11 5 ∈ ([7,8] : List Nat) := by
    have he : L 11 4 = (((A 11 5)+(L 11 5))/10) := r.low 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_384 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ h1702 (by simpa only [he] using h1701)
    exact hs
  have h1704 : A 10 6 ∈ ([0,1,2,3,9,10,11,12,13] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_385 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h1692 (by simpa only [he] using h1703)
    exact hs
  have h1705 : H 11 5 ∈ ([0] : List Nat) := by
    have he : H 11 5 = (((A 11 5)+(H 11 4))/10) := r.high 11 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_386 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h1703 h1527
    simpa only [he] using hs
  have h1706 : A 12 5 ∈ ([16,17,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_387 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h1703 h1527 (by simpa only [he] using h1698)
    simpa only [he] using hs
  have h1708 : L 12 4 ∈ ([1] : List Nat) := by
    have he : L 12 4 = (((A 12 5)+(L 12 5))/10) := r.low 12 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_388 ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨L 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).2.1)⟩ h1706
    simpa only [he] using hs
  have h1709 : H 12 5 ∈ ([1] : List Nat) := by
    have he : H 12 5 = (((A 12 5)+(H 12 4))/10) := r.high 12 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_389 ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1706 h1697
    simpa only [he] using hs
  have cases58 : A 11 5=7 ∨ A 11 5=8 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1703
  rcases cases58 with hc58_0 | hc58_1
  ·
    have h1710 : A 11 5 ∈ ([7] : List Nat) := by simpa using hc58_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_059 A L H r h49 h445 h471 h473 h480 h492 h1289 h1299 h1302 h1336 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1502 h1511 h1512 h1527 h1539 h1543 h1691 h1692 h1696 h1697 h1699 h1704 h1705 h1706 h1708 h1709 h1710
  ·
    have h2205 : A 11 5 ∈ ([8] : List Nat) := by simpa using hc58_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_086 A L H r h49 h445 h471 h473 h480 h492 h1289 h1298 h1299 h1301 h1302 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1511 h1512 h1527 h1543 h1696 h1697 h1699 h1705 h1706 h1708 h1709 h2205

theorem node_048 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1325 : H 5 4 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1336 : L 13 3 ∈ ([1] : List Nat))
    (h1338 : A 13 4 ∈ ([9,10,11,14,15,16] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat))
    (h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat))
    (h1345 : A 12 4 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat))
    (h1349 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1367 : A 6 4 ∈ ([17] : List Nat))
    (h1368 : H 6 4 ∈ ([1] : List Nat))
    (h1369 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1370 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h1371 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h1373 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat))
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
    (h1498 : L 10 2 ∈ ([1] : List Nat)) : False := by
  have h1499 : A 10 3 ∈ ([10,13,14,15] : List Nat) := by
    have he : L 10 2 = (((A 10 3)+(L 10 3))/10) := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_169 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h1316 (by simpa only [he] using h1498)
    exact hs
  have h1500 : A 10 3 ∈ ([13,14] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_170 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1498 h1499 h1315 (by simpa only [he] using h1317)
    exact hs
  have h1501 : A 11 2 ∈ ([6,7] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_171 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1498 h1499 h1315 (by simpa only [he] using h1317)
    simpa only [he] using hs
  have h1502 : H 10 3 ∈ ([1] : List Nat) := by
    have he : H 10 3 = (((A 10 3)+(H 10 2))/10) := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_172 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1500 h1315
    simpa only [he] using hs
  have h1503 : A 11 3 ∈ ([3,6,7,8,11,12,13] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_320 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h1500 h1502 (by simpa only [he] using h1348)
    simpa only [he] using hs
  have h1504 : A 12 2 ∈ ([13,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_174 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1501 h378 (by simpa only [he] using h1319)
    simpa only [he] using hs
  have h1505 : L 12 1 ∈ ([1] : List Nat) := by
    have he : L 12 1 = (((A 12 2)+(L 12 2))/10) := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_200 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h1504
    simpa only [he] using hs
  have h1506 : A 12 2 ∈ ([13] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_175 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h1505 h1504 h381 (by simpa only [he] using h260)
    exact hs
  have h1507 : H 12 2 ∈ ([1] : List Nat) := by
    have he : H 12 2 = (((A 12 2)+(H 12 1))/10) := r.high 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_033 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h1506 h381
    simpa only [he] using hs
  have h1508 : A 12 3 ∈ ([4,5,14,15] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_321 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1506 h1344 h1507 (by simpa only [he] using h1343)
    exact hs
  have h1509 : A 12 4 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_322 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1508 h1345 (by simpa only [he] using h1333)
    exact hs
  have h1510 : A 12 5 ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_323 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1509 (by simpa only [he] using h1338)
    exact hs
  have h1511 : A 13 4 ∈ ([9,10,11] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_324 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1509 (by simpa only [he] using h1338)
    simpa only [he] using hs
  have h1512 : A 14 4 ∈ ([0,1,2,9] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_183 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h1511 h473 (by simpa only [he] using h1300)
    simpa only [he] using hs
  have h1513 : A 9 3 ∈ ([6] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_179 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1327 h436 (by simpa only [he] using h1500)
    exact hs
  have h1514 : A 11 2 ∈ ([6] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_180 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1501 h378 (by simpa only [he] using h1506)
    exact hs
  have h1515 : L 11 2 ∈ ([1] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_181 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1501 h378 (by simpa only [he] using h1506)
    exact hs
  have h1516 : A 11 3 ∈ ([7,12] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_325 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1503 h438 (by simpa only [he] using h1508)
    exact hs
  have h1517 : A 11 4 ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_326 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1349 (by simpa only [he] using h1509)
    exact hs
  have h1518 : A 11 5 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_327 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ (by simpa only [he] using h1510)
    exact hs
  have h1519 : A 8 4 ∈ ([4,5,14,15] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_183 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h1371 h461 (by simpa only [he] using h1513)
    exact hs
  have h1520 : H 9 3 ∈ ([0] : List Nat) := by
    have he : H 9 3 = (((A 9 3)+(H 9 2))/10) := r.high 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_084 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1513 h436
    simpa only [he] using hs
  have h1521 : A 10 3 ∈ ([13] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_201 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1498 h1500 h1315 (by simpa only [he] using h1514)
    exact hs
  have h1522 : A 11 3 ∈ ([12] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_328 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h1516 (by simpa only [he] using h1515)
    exact hs
  have h1523 : A 10 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_329 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h1521 h1502 (by simpa only [he] using h1522)
    exact hs
  have h1524 : H 11 3 ∈ ([1] : List Nat) := by
    have he : H 11 3 = (((A 11 3)+(H 11 2))/10) := r.high 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_066 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1522 h438
    simpa only [he] using hs
  have h1525 : A 12 3 ∈ ([4,5] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_330 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1522 h438 (by simpa only [he] using h1508)
    simpa only [he] using hs
  have h1526 : A 11 4 ∈ ([9,10,11,14,15,16] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_331 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1523 (by simpa only [he] using h1517)
    simpa only [he] using hs
  have h1527 : H 11 4 ∈ ([1] : List Nat) := by
    have he : H 11 4 = (((A 11 4)+(H 11 3))/10) := r.high 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_332 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1526 h1524
    simpa only [he] using hs
  have h1528 : A 7 4 ∈ ([11,12,16,17] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_188 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h1370 h511 (by simpa only [he] using h1519)
    exact hs
  have h1529 : A 9 4 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_069 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h1519
    simpa only [he] using hs
  have h1530 : A 9 4 ∈ ([4,8,9,13,14] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_333 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1529 h1520 (by simpa only [he] using h1523)
    exact hs
  have h1531 : L 9 3 ∈ ([0] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_205 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1513 h436 (by simpa only [he] using h1521)
    exact hs
  have h1532 : L 12 2 ∈ ([0] : List Nat) := by
    have he : L 12 2 = (((A 12 3)+(L 12 3))/10) := r.low 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_171 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h1525
    simpa only [he] using hs
  have h1533 : A 12 3 ∈ ([5] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_172 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1506 h1532 h1525 h1507 (by simpa only [he] using h1343)
    exact hs
  have h1534 : H 12 3 ∈ ([0] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_358 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1533 h1507
    simpa only [he] using hs
  have h1535 : A 12 4 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_334 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1533 h1509 h1534 (by simpa only [he] using h1333)
    exact hs
  have h1536 : A 6 5 ∈ ([2,3,4,7,8,12,13,14,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_191 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h1367 h1369 h1368 (by simpa only [he] using h1528)
    exact hs
  have h1537 : A 9 4 ∈ ([4,8,9] : List Nat) := by
    have he : L 9 3 = (((A 9 4)+(L 9 4))/10) := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_207 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h1530 (by simpa only [he] using h1531)
    exact hs
  have h1539 : A 10 4 ∈ ([8,17,18] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_208 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h1537 h1520 (by simpa only [he] using h1523)
    simpa only [he] using hs
  have h1541 : A 11 4 ∈ ([10,15] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_335 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h1526 h1524 (by simpa only [he] using h1535)
    exact hs
  have h1542 : A 12 5 ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_336 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h1535 h1510 (by simpa only [he] using h1511)
    exact hs
  have h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
    have he : A 6 5 = (((A 5 5)+(L 5 5))%10+((A 5 5)+(H 5 4))%10) := r.odd 5 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_195 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ ⟨H 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.2)⟩ h1373 h1325 (by simpa only [he] using h1536)
    exact hs
  have h1546 : A 10 5 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_337 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h1539 (by simpa only [he] using h1541)
    exact hs
  have h1547 : A 11 5 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_131 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h1518 h1527 (by simpa only [he] using h1542)
    exact hs
  have cases48 : A 11 4=10 ∨ A 11 4=15 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1541
  rcases cases48 with _hc48_0 | hc48_1
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_049 A L H r h49 h328 h445 h480 h492 h1298 h1299 h1302 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543
  ·
    have h1691 : A 11 4 ∈ ([15] : List Nat) := by simpa using hc48_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_058 A L H r h49 h445 h471 h473 h480 h492 h1289 h1298 h1299 h1301 h1302 h1333 h1336 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1502 h1511 h1512 h1524 h1527 h1533 h1534 h1535 h1539 h1542 h1543 h1546 h1547 h1691

#print axioms node_168
#print axioms node_177
#print axioms node_178
#print axioms node_176
#print axioms node_180
#print axioms node_181
#print axioms node_179
#print axioms node_175
#print axioms node_167
#print axioms node_087
#print axioms node_183
#print axioms node_184
#print axioms node_182
#print axioms node_086
#print axioms node_058
#print axioms node_048
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
