import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part000

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_028 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1033 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h1034 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1035 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h1037 : H 4 5 ∈ ([1] : List Nat))
    (h1044 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h1045 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1035 h613 (by simpa only [he] using h1044)
    exact hs
  have h1046 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1035 h613 (by simpa only [he] using h1044)
    exact hs
  have h1047 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h1044 h620 (by simpa only [he] using h575)
    exact hs
  have h1048 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1044 h1037 (by simpa only [he] using h741)
    exact hs
  have h1049 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1033 h1034 (by simpa only [he] using h1045)
    exact hs
  have h1050 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1045 h1046 (by simpa only [he] using h623)
    exact hs
  have h1051 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h1046)
    exact hs
  have h1052 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1044 (by simpa only [he] using h1047)
    exact hs
  have h1053 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h1048 (by simpa only [he] using h1052)
    exact hs
  have h1054 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1044 h1052 h1053 h1037 (by simpa only [he] using h741)
    exact hs
  have h1055 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1033 h1049 (by simpa only [he] using h1050)
    exact hs
  have h1057 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1055 (by simpa only [he] using h1051)
    simpa only [he] using hs
  have h1058 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1057 h625 (by simpa only [he] using h1054)
    exact hs
  have h1059 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1057 h625 (by simpa only [he] using h1054)
    exact hs
  have h1065 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h1058 h1059 (by simpa only [he] using h1046)
    exact hs
  exact h1065

theorem node_029 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h1066 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h1069 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1066
    simpa only [he] using hs
  have h1070 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h1069 h1066 h620 (by simpa only [he] using h575)
    exact hs
  exact h1070

theorem node_027 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1029 : L 2 3 ∈ ([0] : List Nat)) : False := by
  have h1030 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h609 (by simpa only [he] using h1029)
    exact hs
  have h1031 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h1029 h1030 h590 (by simpa only [he] using h605)
    exact hs
  have h1032 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1031 h590
    simpa only [he] using hs
  have h1033 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1031 h611 h1032 (by simpa only [he] using h612)
    exact hs
  have h1034 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1033 (by simpa only [he] using h624)
    exact hs
  have h1035 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1033 (by simpa only [he] using h624)
    simpa only [he] using hs
  have h1036 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1035 h613 (by simpa only [he] using h621)
    simpa only [he] using hs
  have h1037 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1036 h620
    simpa only [he] using hs
  have cases27 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1036
  rcases cases27 with hc27_0 | hc27_1
  ·
    have h1044 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc27_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_028 A L H r h575 h613 h619 h620 h623 h625 h741 h1033 h1034 h1035 h1037 h1044
  ·
    have h1066 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc27_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_029 A L H r h575 h619 h620 h1066

theorem node_031 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1077 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h1079 : H 4 5 ∈ ([1] : List Nat))
    (h1090 : A 2 5 ∈ ([2] : List Nat))
    (h1091 : H 2 5 ∈ ([0] : List Nat))
    (h1102 : L 2 5 ∈ ([1] : List Nat))
    (h1103 : A 2 6 ∈ ([11,12,16] : List Nat))
    (h1104 : H 2 6 ∈ ([1] : List Nat))
    (h1106 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h1109 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h1110 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1077 h613 (by simpa only [he] using h1109)
    exact hs
  have h1111 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1077 h613 (by simpa only [he] using h1109)
    exact hs
  have h1112 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h1109 h620 (by simpa only [he] using h575)
    exact hs
  have h1113 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1109 h1079 (by simpa only [he] using h741)
    exact hs
  have h1114 : A 2 6 ∈ ([11,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1090 h1102 h1103 h1091 (by simpa only [he] using h1110)
    exact hs
  have h1115 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1110 h1111 (by simpa only [he] using h623)
    exact hs
  have h1116 : A 3 6 ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h1106 (by simpa only [he] using h1111)
    exact hs
  have h1117 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1109 (by simpa only [he] using h1112)
    exact hs
  have h1118 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1116 h625 (by simpa only [he] using h1113)
    simpa only [he] using hs
  have h1119 : A 4 6 ∈ ([9,10,11,12,13,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h1118 (by simpa only [he] using h1117)
    exact hs
  have h1120 : A 4 6 ∈ ([10,11,12,13,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h1109 h1117 h1119 h1079 (by simpa only [he] using h741)
    exact hs
  have h1122 : A 2 6 ∈ ([11] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1090 h1102 h1114 h1091 (by simpa only [he] using h1115)
    exact hs
  have h1124 : A 3 6 ∈ ([9,10,11] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1122 h1104 (by simpa only [he] using h1116)
    simpa only [he] using hs
  have h1125 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1124 h625 (by simpa only [he] using h1120)
    exact hs
  have h1126 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h1124 h625 (by simpa only [he] using h1120)
    exact hs
  have h1136 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h1125 h1126 (by simpa only [he] using h1111)
    exact hs
  exact h1136

theorem node_032 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h1137 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h1140 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h1137
    simpa only [he] using hs
  have h1141 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h1140 h1137 h620 (by simpa only [he] using h575)
    exact hs
  exact h1141

theorem node_030 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h1071 : L 2 3 ∈ ([1] : List Nat)) : False := by
  have h1072 : A 2 4 ∈ ([15,16] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h609 (by simpa only [he] using h1071)
    exact hs
  have h1073 : A 2 4 ∈ ([15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h1071 h1072 h590 (by simpa only [he] using h605)
    exact hs
  have h1074 : H 2 4 ∈ ([1] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1073 h590
    simpa only [he] using hs
  have h1075 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1073 h611 h1074 (by simpa only [he] using h612)
    exact hs
  have h1076 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1075 (by simpa only [he] using h624)
    exact hs
  have h1077 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1075 (by simpa only [he] using h624)
    simpa only [he] using hs
  have h1078 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1077 h613 (by simpa only [he] using h621)
    simpa only [he] using hs
  have h1079 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1078 h620
    simpa only [he] using hs
  have h1080 : A 1 4 ∈ ([7] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h616 h480 (by simpa only [he] using h1073)
    exact hs
  have h1081 : L 1 4 ∈ ([1] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h616 h480 (by simpa only [he] using h1073)
    exact hs
  have h1082 : A 0 5 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h595 h622 h492 (by simpa only [he] using h1080)
    exact hs
  have h1083 : A 1 5 ∈ ([10,11,15,16] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h617 (by simpa only [he] using h1081)
    exact hs
  have h1084 : A 0 6 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1082 (by simpa only [he] using h1083)
    exact hs
  have h1085 : A 1 5 ∈ ([10,11] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1082 (by simpa only [he] using h1083)
    simpa only [he] using hs
  have h1086 : H 1 5 ∈ ([1] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1085 h598
    simpa only [he] using hs
  have h1087 : A 2 5 ∈ ([1,2] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1085 h598 (by simpa only [he] using h1075)
    simpa only [he] using hs
  have h1088 : A 1 6 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h1084
    simpa only [he] using hs
  have h1089 : L 2 4 ∈ ([0] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h1087
    simpa only [he] using hs
  have h1090 : A 2 5 ∈ ([2] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1073 h1089 h1087 h1074 (by simpa only [he] using h612)
    exact hs
  have h1091 : H 2 5 ∈ ([0] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1090 h1074
    simpa only [he] using hs
  have h1092 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1090 h1076 h1091 (by simpa only [he] using h1077)
    exact hs
  have h1094 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1085 h598 (by simpa only [he] using h1090)
    exact hs
  have h1095 : A 1 6 ∈ ([5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h1088 h1086 (by simpa only [he] using h1092)
    exact hs
  have h1096 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1092
    simpa only [he] using hs
  have h1098 : A 1 6 ∈ ([5,6,7,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h1095 (by simpa only [he] using h1094)
    exact hs
  have h1101 : A 2 6 ∈ ([11,12,13,16,17] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h1098 h1086 (by simpa only [he] using h1092)
    simpa only [he] using hs
  have h1102 : L 2 5 ∈ ([1] : List Nat) := by
    have he : L 2 5 = (((A 2 6)+(L 2 6))/10) := r.low 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ h1101
    simpa only [he] using hs
  have h1103 : A 2 6 ∈ ([11,12,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1090 h1102 h1101 h1091 (by simpa only [he] using h1077)
    exact hs
  have h1104 : H 2 6 ∈ ([1] : List Nat) := by
    have he : H 2 6 = (((A 2 6)+(H 2 5))/10) := r.high 2 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1103 h1091
    simpa only [he] using hs
  have h1106 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h1103 h1104 (by simpa only [he] using h1096)
    simpa only [he] using hs
  have cases30 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1078
  rcases cases30 with hc30_0 | hc30_1
  ·
    have h1109 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc30_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_031 A L H r h575 h613 h619 h620 h623 h625 h741 h1077 h1079 h1090 h1091 h1102 h1103 h1104 h1106 h1109
  ·
    have h1137 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc30_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_032 A L H r h575 h619 h620 h1137

theorem node_026 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat)) : False := by
  have cases26 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases26 with hc26_0 | hc26_1
  ·
    have h1029 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc26_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_027 A L H r h575 h589 h590 h605 h609 h611 h612 h613 h619 h620 h621 h623 h624 h625 h741 h1029
  ·
    have h1071 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc26_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_030 A L H r h480 h492 h575 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h741 h1071

theorem node_033 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h855 : A 10 4 ∈ ([8,17,18] : List Nat))
    (h859 : H 11 4 ∈ ([1] : List Nat))
    (h862 : A 12 4 ∈ ([0] : List Nat))
    (h863 : H 12 4 ∈ ([0] : List Nat))
    (h867 : A 11 4 ∈ ([9] : List Nat))
    (h870 : A 10 5 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1006 : A 12 5 ∈ ([2,3,7,8,12,13,17,18] : List Nat))
    (h1009 : A 11 5 ∈ ([10,11,13,15,16,18] : List Nat))
    (h1142 : A 13 4 ∈ ([8] : List Nat)) : False := by
  have h1143 : A 12 5 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_268 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h862 h1006 h863 (by simpa only [he] using h1142)
    exact hs
  have h1154 : A 11 5 ∈ ([13,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_269 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h1009 h859 (by simpa only [he] using h1143)
    exact hs
  have h1157 : A 10 5 ∈ ([9] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_417 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h870 (by simpa only [he] using h1154)
    exact hs
  have h1158 : L 10 5 ∈ ([0] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_418 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h870 (by simpa only [he] using h1154)
    exact hs
  have h1166 : L 10 4 ∈ ([0] : List Nat) := by
    have he : L 10 4 = (((A 10 5)+(L 10 5))/10) := r.low 10 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_419 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h1157 h1158
    simpa only [he] using hs
  have h1167 : False := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_270 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h855 h1166 h1157 (by simpa only [he] using h867)
    exact hs
  exact h1167

theorem node_025 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h844 : A 13 4 ∈ ([3,4,8,9] : List Nat))
    (h855 : A 10 4 ∈ ([8,17,18] : List Nat))
    (h859 : H 11 4 ∈ ([1] : List Nat))
    (h862 : A 12 4 ∈ ([0] : List Nat))
    (h863 : H 12 4 ∈ ([0] : List Nat))
    (h864 : A 12 5 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h867 : A 11 4 ∈ ([9] : List Nat))
    (h869 : A 11 5 ∈ ([9,10,11,13,14,15,16,18] : List Nat))
    (h870 : A 10 5 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h990 : L 16 2 ∈ ([1] : List Nat)) : False := by
  have h991 : A 16 3 ∈ ([9,18] : List Nat) := by
    have he : L 16 2 = (((A 16 3)+(L 16 3))/10) := r.low 16 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_262 ⟨A 16 3,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 3).1)⟩ ⟨L 16 3,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 3).2.1)⟩ h531 (by simpa only [he] using h990)
    exact hs
  have h993 : A 15 3 ∈ ([9] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_263 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h529 h445 (by simpa only [he] using h991)
    exact hs
  have h994 : A 14 4 ∈ ([6,7,16,17] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_264 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h515 h530 h471 (by simpa only [he] using h993)
    exact hs
  have h998 : A 13 4 ∈ ([3,8] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_265 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h844 h473 (by simpa only [he] using h994)
    exact hs
  have h1006 : A 12 5 ∈ ([2,3,7,8,12,13,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_266 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h862 h864 h863 (by simpa only [he] using h998)
    exact hs
  have h1009 : A 11 5 ∈ ([10,11,13,15,16,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_267 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h869 h859 (by simpa only [he] using h1006)
    exact hs
  have cases25 : A 13 4=3 ∨ A 13 4=8 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h998
  rcases cases25 with _hc25_0 | hc25_1
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_026 A L H r h49 h480 h492 h575 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h741
  ·
    have h1142 : A 13 4 ∈ ([8] : List Nat) := by simpa using hc25_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_033 A L H r h855 h859 h862 h863 h867 h870 h1006 h1009 h1142

theorem node_017 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h710 : H 10 3 ∈ ([1] : List Nat))
    (h714 : A 12 2 ∈ ([13] : List Nat))
    (h715 : H 12 2 ∈ ([1] : List Nat))
    (h718 : A 12 4 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h727 : A 10 3 ∈ ([13] : List Nat))
    (h730 : A 11 3 ∈ ([9,10,12] : List Nat))
    (h731 : A 12 3 ∈ ([0,4,5,9] : List Nat))
    (h736 : A 11 4 ∈ ([4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h740 : A 10 4 ∈ ([8,14,15,16,17,18] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h840 : A 13 2 ∈ ([9] : List Nat)) : False := by
  have h841 : A 12 3 ∈ ([4,5] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_164 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h714 h731 h715 (by simpa only [he] using h840)
    exact hs
  have h842 : H 12 3 ∈ ([0] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_165 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h841 h715
    simpa only [he] using hs
  have h843 : A 12 4 ∈ ([0,1,10,11] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_245 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h841 h718 h842 (by simpa only [he] using h516)
    exact hs
  have h844 : A 13 4 ∈ ([3,4,8,9] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_246 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h843 (by simpa only [he] using h532)
    simpa only [he] using hs
  have h848 : A 11 3 ∈ ([12] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_247 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h730 h438 (by simpa only [he] using h841)
    exact hs
  have h849 : L 12 2 ∈ ([0] : List Nat) := by
    have he : L 12 2 = (((A 12 3)+(L 12 3))/10) := r.low 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_171 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ h841
    simpa only [he] using hs
  have h850 : A 12 3 ∈ ([5] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_172 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h714 h849 h841 h715 (by simpa only [he] using h840)
    exact hs
  have h851 : A 11 4 ∈ ([4,5,9,10,14,15] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_248 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h736 (by simpa only [he] using h843)
    exact hs
  have h852 : L 12 3 ∈ ([0] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_249 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h850 h843 h842 (by simpa only [he] using h516)
    exact hs
  have h853 : A 12 4 ∈ ([0,10] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_250 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h850 h843 h842 (by simpa only [he] using h516)
    exact hs
  have h854 : A 12 5 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_251 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h853 (by simpa only [he] using h844)
    exact hs
  have h855 : A 10 4 ∈ ([8,17,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_252 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h727 h740 h710 (by simpa only [he] using h848)
    exact hs
  have h856 : H 11 3 ∈ ([1] : List Nat) := by
    have he : H 11 3 = (((A 11 3)+(H 11 2))/10) := r.high 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_066 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h848 h438
    simpa only [he] using hs
  have h858 : A 11 4 ∈ ([9,10,14,15] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_253 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h855 (by simpa only [he] using h851)
    simpa only [he] using hs
  have h859 : H 11 4 ∈ ([1] : List Nat) := by
    have he : H 11 4 = (((A 11 4)+(H 11 3))/10) := r.high 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_254 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h858 h856
    simpa only [he] using hs
  have h860 : A 11 4 ∈ ([9,14] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_255 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h858 h856 (by simpa only [he] using h853)
    exact hs
  have h861 : L 11 4 ∈ ([1] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_256 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h858 h856 (by simpa only [he] using h853)
    exact hs
  have h862 : A 12 4 ∈ ([0] : List Nat) := by
    have he : L 12 3 = (((A 12 4)+(L 12 4))/10) := r.low 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_034 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h853 (by simpa only [he] using h852)
    exact hs
  have h863 : H 12 4 ∈ ([0] : List Nat) := by
    have he : H 12 4 = (((A 12 4)+(H 12 3))/10) := r.high 12 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_015 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h862 h842
    simpa only [he] using hs
  have h864 : A 12 5 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_257 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h862 h854 h863 (by simpa only [he] using h844)
    exact hs
  have h866 : A 10 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_258 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h855 (by simpa only [he] using h860)
    exact hs
  have h867 : A 11 4 ∈ ([9] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_259 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h860 h861 h856 (by simpa only [he] using h862)
    exact hs
  have h868 : A 11 5 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 11 4 = (((A 11 5)+(L 11 5))/10) := r.low 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ (by simpa only [he] using h861)
    exact hs
  have h869 : A 11 5 ∈ ([9,10,11,13,14,15,16,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_260 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h868 h859 (by simpa only [he] using h864)
    exact hs
  have h870 : A 10 5 ∈ ([0,1,2,9,10,11,12] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_261 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h855 h866 (by simpa only [he] using h867)
    exact hs
  have cases17 : L 16 2=0 ∨ L 16 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h328
  rcases cases17 with _hc17_0 | hc17_1
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_018 A L H r h49 h480 h492 h575 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h741
  ·
    have h990 : L 16 2 ∈ ([1] : List Nat) := by simpa using hc17_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_025 A L H r h49 h445 h471 h473 h480 h492 h515 h529 h530 h531 h575 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h741 h844 h855 h859 h862 h863 h864 h867 h869 h870 h990

theorem node_011 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h524 : A 12 3 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h525 : A 12 4 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat))
    (h528 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h545 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h554 : H 5 4 ∈ ([0] : List Nat))
    (h555 : A 8 3 ∈ ([1] : List Nat))
    (h556 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h579 : A 6 4 ∈ ([17] : List Nat))
    (h580 : H 6 4 ∈ ([1] : List Nat))
    (h581 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h582 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h583 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h585 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h706 : L 10 2 ∈ ([1] : List Nat)) : False := by
  have h707 : A 10 3 ∈ ([10,13,14,15] : List Nat) := by
    have he : L 10 2 = (((A 10 3)+(L 10 3))/10) := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_169 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h545 (by simpa only [he] using h706)
    exact hs
  have h708 : A 10 3 ∈ ([13,14] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_170 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h706 h707 h544 (by simpa only [he] using h546)
    exact hs
  have h709 : A 11 2 ∈ ([6,7] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_171 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h706 h707 h544 (by simpa only [he] using h546)
    simpa only [he] using hs
  have h710 : H 10 3 ∈ ([1] : List Nat) := by
    have he : H 10 3 = (((A 10 3)+(H 10 2))/10) := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_172 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h708 h544
    simpa only [he] using hs
  have h711 : A 11 3 ∈ ([4,5,6,7,9,10,11,12,14] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_173 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h708 h710 (by simpa only [he] using h547)
    simpa only [he] using hs
  have h712 : A 12 2 ∈ ([13,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_174 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h709 h378 (by simpa only [he] using h548)
    simpa only [he] using hs
  have h713 : L 12 1 ∈ ([1] : List Nat) := by
    have he : L 12 1 = (((A 12 2)+(L 12 2))/10) := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_200 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h712
    simpa only [he] using hs
  have h714 : A 12 2 ∈ ([13] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_175 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h713 h712 h381 (by simpa only [he] using h260)
    exact hs
  have h715 : H 12 2 ∈ ([1] : List Nat) := by
    have he : H 12 2 = (((A 12 2)+(H 12 1))/10) := r.high 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_033 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h714 h381
    simpa only [he] using hs
  have h716 : A 12 3 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_176 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h714 h524 h715 (by simpa only [he] using h414)
    exact hs
  have h717 : A 13 2 ∈ ([4,9] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_177 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h714 h524 h715 (by simpa only [he] using h414)
    simpa only [he] using hs
  have h718 : A 12 4 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_178 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h716 h525 (by simpa only [he] using h516)
    exact hs
  have h721 : A 9 3 ∈ ([6] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_179 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h556 h436 (by simpa only [he] using h708)
    exact hs
  have h722 : A 11 2 ∈ ([6] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_180 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h709 h378 (by simpa only [he] using h714)
    exact hs
  have h723 : L 11 2 ∈ ([1] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_181 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h709 h378 (by simpa only [he] using h714)
    exact hs
  have h724 : A 11 3 ∈ ([4,5,7,9,10,12,14] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_182 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h711 h438 (by simpa only [he] using h716)
    exact hs
  have h725 : A 8 4 ∈ ([4,5,14,15] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_183 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h555 h583 h461 (by simpa only [he] using h721)
    exact hs
  have h726 : H 9 3 ∈ ([0] : List Nat) := by
    have he : H 9 3 = (((A 9 3)+(H 9 2))/10) := r.high 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_084 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h721 h436
    simpa only [he] using hs
  have h727 : A 10 3 ∈ ([13] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_201 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h706 h708 h544 (by simpa only [he] using h722)
    exact hs
  have h728 : A 11 3 ∈ ([9,10,12,14] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_184 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h724 (by simpa only [he] using h723)
    exact hs
  have h729 : A 10 4 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_185 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h727 h710 (by simpa only [he] using h728)
    exact hs
  have h730 : A 11 3 ∈ ([9,10,12] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_186 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h727 h710 (by simpa only [he] using h728)
    simpa only [he] using hs
  have h731 : A 12 3 ∈ ([0,4,5,9] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_187 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h730 h438 (by simpa only [he] using h716)
    simpa only [he] using hs
  have h732 : A 7 4 ∈ ([11,12,16,17] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_188 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h582 h511 (by simpa only [he] using h725)
    exact hs
  have h733 : A 9 4 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_069 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h725
    simpa only [he] using hs
  have h734 : A 9 4 ∈ ([4,7,8,9,12,13,14] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_189 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h733 h726 (by simpa only [he] using h729)
    exact hs
  have h735 : L 9 3 ∈ ([0] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_205 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h721 h436 (by simpa only [he] using h727)
    exact hs
  have h736 : A 11 4 ∈ ([4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_190 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h729 (by simpa only [he] using h528)
    simpa only [he] using hs
  have h737 : A 6 5 ∈ ([2,3,4,7,8,12,13,14,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_191 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h579 h581 h580 (by simpa only [he] using h732)
    exact hs
  have h738 : A 9 4 ∈ ([4,7,8,9] : List Nat) := by
    have he : L 9 3 = (((A 9 4)+(L 9 4))/10) := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_192 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h734 (by simpa only [he] using h735)
    exact hs
  have h739 : H 9 4 ∈ ([0] : List Nat) := by
    have he : H 9 4 = (((A 9 4)+(H 9 3))/10) := r.high 9 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_193 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h738 h726
    simpa only [he] using hs
  have h740 : A 10 4 ∈ ([8,14,15,16,17,18] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_194 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h738 h726 (by simpa only [he] using h729)
    simpa only [he] using hs
  have h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat) := by
    have he : A 6 5 = (((A 5 5)+(L 5 5))%10+((A 5 5)+(H 5 4))%10) := r.odd 5 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_195 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ ⟨H 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.2)⟩ h585 h554 (by simpa only [he] using h737)
    exact hs
  have h743 : A 8 5 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_196 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h725 (by simpa only [he] using h738)
    exact hs
  have cases11 : A 13 2=4 ∨ A 13 2=9 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h717
  rcases cases11 with hc11_0 | hc11_1
  ·
    have h745 : A 13 2 ∈ ([4] : List Nat) := by simpa using hc11_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_012 A L H r h384 h438 h515 h516 h532 h710 h714 h715 h718 h725 h726 h727 h730 h731 h736 h738 h739 h740 h743 h745
  ·
    have h840 : A 13 2 ∈ ([9] : List Nat) := by simpa using hc11_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_017 A L H r h49 h328 h438 h445 h471 h473 h480 h492 h515 h516 h529 h530 h531 h532 h575 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h710 h714 h715 h718 h727 h730 h731 h736 h740 h741 h840

theorem node_007 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h524 : A 12 3 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h525 : A 12 4 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat))
    (h528 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h545 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h551 : L 9 2 ∈ ([0] : List Nat))
    (h554 : H 5 4 ∈ ([0] : List Nat))
    (h555 : A 8 3 ∈ ([1] : List Nat))
    (h556 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h558 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h561 : H 7 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h576 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h579 : A 6 4 ∈ ([17] : List Nat))
    (h580 : H 6 4 ∈ ([1] : List Nat))
    (h581 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h582 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h583 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h585 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h591 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h596 : A 1 4 ∈ ([2,3,4,7,8,9] : List Nat))
    (h597 : A 0 5 ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h599 : L 4 2 ∈ ([0] : List Nat)) : False := by
  have h600 : A 4 3 ∈ ([2,3] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_233 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h455 (by simpa only [he] using h599)
    exact hs
  have h601 : A 4 3 ∈ ([3] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_234 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h401 h599 h600 h424 (by simpa only [he] using h405)
    exact hs
  have h602 : H 4 3 ∈ ([0] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h601 h424
    simpa only [he] using hs
  have h603 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_236 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h601 h495 h602 (by simpa only [he] using h497)
    exact hs
  have h604 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_237 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h603 h576 (by simpa only [he] using h575)
    exact hs
  have h605 : A 3 3 ∈ ([11] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_238 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h601)
    exact hs
  have h606 : L 3 3 ∈ ([0] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_239 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h601)
    exact hs
  have h607 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_240 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h494 h453 (by simpa only [he] using h603)
    exact hs
  have h608 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_241 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h558 (by simpa only [he] using h604)
    exact hs
  have h609 : A 2 4 ∈ ([5,6,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_242 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h591 h590 (by simpa only [he] using h605)
    exact hs
  have h610 : A 3 4 ∈ ([3,8] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_243 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h607 (by simpa only [he] using h606)
    exact hs
  have h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_244 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h609 (by simpa only [he] using h610)
    exact hs
  have h612 : A 3 4 ∈ ([8] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_245 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h609 (by simpa only [he] using h610)
    simpa only [he] using hs
  have h613 : H 3 4 ∈ ([0] : List Nat) := by
    have he : H 3 4 = (((A 3 4)+(H 3 3))/10) := r.high 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_246 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h612 h453
    simpa only [he] using hs
  have h614 : A 4 4 ∈ ([17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h612 h453 (by simpa only [he] using h603)
    simpa only [he] using hs
  have h615 : A 3 5 ∈ ([0,4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_247 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h611 (by simpa only [he] using h608)
    simpa only [he] using hs
  have h616 : A 1 4 ∈ ([2,3,7,8] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_248 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h596 h480 (by simpa only [he] using h609)
    exact hs
  have h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_249 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h598 (by simpa only [he] using h611)
    exact hs
  have h618 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h614
    simpa only [he] using hs
  have h619 : A 4 4 ∈ ([17] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_250 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h601 h618 h614 h602 (by simpa only [he] using h497)
    exact hs
  have h620 : H 4 4 ∈ ([1] : List Nat) := by
    have he : H 4 4 = (((A 4 4)+(H 4 3))/10) := r.high 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_217 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h619 h602
    simpa only [he] using hs
  have h621 : A 4 5 ∈ ([0,9,10] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_251 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h604 h620 (by simpa only [he] using h575)
    exact hs
  have h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_252 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h595 h597 h492 (by simpa only [he] using h616)
    exact hs
  have h623 : L 3 4 ∈ ([0] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h612 h453 (by simpa only [he] using h619)
    exact hs
  have h624 : A 3 5 ∈ ([0,4,5,9] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_253 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h615 (by simpa only [he] using h623)
    exact hs
  have h625 : H 3 5 ∈ ([0] : List Nat) := by
    have he : H 3 5 = (((A 3 5)+(H 3 4))/10) := r.high 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_254 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h624 h613
    simpa only [he] using hs
  have cases7 : L 10 2=0 ∨ L 10 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h208
  rcases cases7 with hc7_0 | hc7_1
  ·
    have h626 : L 10 2 ∈ ([0] : List Nat) := by simpa using hc7_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_008 A L H r h228 h240 h260 h378 h381 h436 h461 h511 h543 h544 h545 h546 h547 h548 h551 h555 h556 h561 h579 h580 h581 h582 h583 h626
  ·
    have h706 : L 10 2 ∈ ([1] : List Nat) := by simpa using hc7_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_011 A L H r h49 h240 h260 h328 h378 h381 h384 h414 h436 h438 h445 h461 h471 h473 h480 h492 h511 h515 h516 h524 h525 h528 h529 h530 h531 h532 h543 h544 h545 h546 h547 h548 h554 h555 h556 h575 h579 h580 h581 h582 h583 h585 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h706

theorem node_034 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h591 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat))
    (h1168 : L 4 2 ∈ ([1] : List Nat)) : False := by
  have h1169 : A 4 3 ∈ ([12] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_316 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h455 (by simpa only [he] using h1168)
    exact hs
  have h1170 : H 4 3 ∈ ([1] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_066 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h1169 h424
    simpa only [he] using hs
  have h1171 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_317 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1169 h495 h1170 (by simpa only [he] using h497)
    exact hs
  have h1173 : A 3 3 ∈ ([15] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_318 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h1169)
    exact hs
  have h1174 : L 3 3 ∈ ([1] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_319 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h1169)
    exact hs
  have h1175 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_240 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h494 h453 (by simpa only [he] using h1171)
    exact hs
  have h1177 : L 2 3 ∈ ([1] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_320 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h591 h590 (by simpa only [he] using h1173)
    exact hs
  have h1178 : A 2 4 ∈ ([9] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_321 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h591 h590 (by simpa only [he] using h1173)
    exact hs
  have h1179 : A 3 4 ∈ ([13,18] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_322 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h1175 (by simpa only [he] using h1174)
    exact hs
  have h1180 : L 2 4 ∈ ([0] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_323 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1178 (by simpa only [he] using h1179)
    exact hs
  have h1183 : False := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1178 h1180 (by simpa only [he] using h1177)
    exact hs
  exact h1183

theorem node_006 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h524 : A 12 3 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h525 : A 12 4 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat))
    (h528 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h545 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h551 : L 9 2 ∈ ([0] : List Nat))
    (h554 : H 5 4 ∈ ([0] : List Nat))
    (h555 : A 8 3 ∈ ([1] : List Nat))
    (h556 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h558 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h561 : H 7 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h576 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h579 : A 6 4 ∈ ([17] : List Nat))
    (h580 : H 6 4 ∈ ([1] : List Nat))
    (h581 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h582 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h583 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h585 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat))
    (h587 : L 2 2 ∈ ([0] : List Nat)) : False := by
  have h588 : A 2 3 ∈ ([4,5] : List Nat) := by
    have he : L 2 2 = (((A 2 3)+(L 2 3))/10) := r.low 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_222 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h422 (by simpa only [he] using h587)
    exact hs
  have h589 : A 2 3 ∈ ([5] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_223 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h587 h588 h421 (by simpa only [he] using h402)
    exact hs
  have h590 : H 2 3 ∈ ([0] : List Nat) := by
    have he : H 2 3 = (((A 2 3)+(H 2 2))/10) := r.high 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_224 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h589 h421
    simpa only [he] using hs
  have h591 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_225 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h482 h590 (by simpa only [he] using h454)
    exact hs
  have h592 : A 1 3 ∈ ([2] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_226 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h589)
    exact hs
  have h593 : L 1 3 ∈ ([0] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_227 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h589)
    exact hs
  have h594 : A 1 4 ∈ ([2,3,4,7,8,9,12,13,14,17] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_228 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h493 h480 (by simpa only [he] using h591)
    exact hs
  have h595 : A 0 4 ∈ ([12] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_229 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h477 h478 h491 h489 (by simpa only [he] using h592)
    exact hs
  have h596 : A 1 4 ∈ ([2,3,4,7,8,9] : List Nat) := by
    have he : L 1 3 = (((A 1 4)+(L 1 4))/10) := r.low 1 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_230 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h594 (by simpa only [he] using h593)
    exact hs
  have h597 : A 0 5 ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_231 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h595 h492 (by simpa only [he] using h596)
    exact hs
  have h598 : H 1 4 ∈ ([0] : List Nat) := by
    have he : H 1 4 = (((A 1 4)+(H 1 3))/10) := r.high 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_232 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h596 h480
    simpa only [he] using hs
  have cases6 : L 4 2=0 ∨ L 4 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h88
  rcases cases6 with hc6_0 | hc6_1
  ·
    have h599 : L 4 2 ∈ ([0] : List Nat) := by simpa using hc6_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_007 A L H r h49 h208 h228 h240 h260 h328 h378 h381 h384 h401 h405 h414 h423 h424 h436 h438 h445 h453 h454 h455 h461 h471 h473 h480 h492 h494 h495 h497 h511 h515 h516 h524 h525 h528 h529 h530 h531 h532 h543 h544 h545 h546 h547 h548 h551 h554 h555 h556 h558 h561 h575 h576 h579 h580 h581 h582 h583 h585 h589 h590 h591 h595 h596 h597 h598 h599
  ·
    have h1168 : L 4 2 ∈ ([1] : List Nat) := by simpa using hc6_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_034 A L H r h423 h424 h453 h454 h455 h494 h495 h497 h589 h590 h591 h1168

theorem node_035 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h558 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h576 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h1184 : L 2 2 ∈ ([1] : List Nat)) : False := by
  have h1185 : A 2 3 ∈ ([14,15] : List Nat) := by
    have he : L 2 2 = (((A 2 3)+(L 2 3))/10) := r.low 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_324 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h422 (by simpa only [he] using h1184)
    exact hs
  have h1186 : A 2 3 ∈ ([14] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_325 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h1184 h1185 h421 (by simpa only [he] using h402)
    exact hs
  have h1187 : H 2 3 ∈ ([1] : List Nat) := by
    have he : H 2 3 = (((A 2 3)+(H 2 2))/10) := r.high 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_326 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h1186 h421
    simpa only [he] using hs
  have h1188 : A 2 4 ∈ ([4,5,6,14,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_327 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1186 h482 h1187 (by simpa only [he] using h454)
    exact hs
  have h1189 : A 3 3 ∈ ([10,11] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_328 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1186 h482 h1187 (by simpa only [he] using h454)
    simpa only [he] using hs
  have h1190 : A 3 4 ∈ ([4,7,8,9,12,13,14] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_329 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1188 (by simpa only [he] using h494)
    simpa only [he] using hs
  have h1191 : A 4 3 ∈ ([2,3] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_330 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h1189 h423 (by simpa only [he] using h455)
    simpa only [he] using hs
  have h1192 : L 4 2 ∈ ([0] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_331 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h1191
    simpa only [he] using hs
  have h1193 : A 4 3 ∈ ([3] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_234 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h401 h1192 h1191 h424 (by simpa only [he] using h405)
    exact hs
  have h1194 : H 4 3 ∈ ([0] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h1193 h424
    simpa only [he] using hs
  have h1195 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_236 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1193 h495 h1194 (by simpa only [he] using h497)
    exact hs
  have h1196 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_237 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1195 h576 (by simpa only [he] using h575)
    exact hs
  have h1197 : A 1 3 ∈ ([6] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_332 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h1186)
    exact hs
  have h1198 : L 1 3 ∈ ([1] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_333 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h1186)
    exact hs
  have h1199 : A 1 4 ∈ ([2,3,7,8,12,13,17] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_334 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h493 h480 (by simpa only [he] using h1188)
    exact hs
  have h1200 : A 3 3 ∈ ([11] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_335 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h1189 h423 (by simpa only [he] using h1193)
    exact hs
  have h1201 : L 3 3 ∈ ([0] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_336 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h1189 h423 (by simpa only [he] using h1193)
    exact hs
  have h1202 : A 3 4 ∈ ([8,13] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_337 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1190 h453 (by simpa only [he] using h1195)
    exact hs
  have h1203 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_241 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h558 (by simpa only [he] using h1196)
    exact hs
  have h1204 : A 0 4 ∈ ([16] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_338 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h477 h478 h491 h489 (by simpa only [he] using h1197)
    exact hs
  have h1205 : A 1 4 ∈ ([12,13,17] : List Nat) := by
    have he : L 1 3 = (((A 1 4)+(L 1 4))/10) := r.low 1 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_339 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h1199 (by simpa only [he] using h1198)
    exact hs
  have h1206 : A 0 5 ∈ ([4,5,6,14,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_340 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1204 h492 (by simpa only [he] using h1205)
    exact hs
  have h1207 : A 1 4 ∈ ([12,13] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_341 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1204 h492 (by simpa only [he] using h1205)
    simpa only [he] using hs
  have h1208 : H 1 4 ∈ ([1] : List Nat) := by
    have he : H 1 4 = (((A 1 4)+(H 1 3))/10) := r.high 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_342 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1207 h480
    simpa only [he] using hs
  have h1209 : A 2 4 ∈ ([4,5,6] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_343 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1207 h480 (by simpa only [he] using h1188)
    simpa only [he] using hs
  have h1210 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_344 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1186 h1209 h1187 (by simpa only [he] using h1200)
    exact hs
  have h1211 : A 3 4 ∈ ([8] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_345 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h1202 (by simpa only [he] using h1201)
    exact hs
  have h1212 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_346 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1210 (by simpa only [he] using h1211)
    exact hs
  have h1214 : A 4 4 ∈ ([17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1211 h453 (by simpa only [he] using h1195)
    simpa only [he] using hs
  have h1215 : A 3 5 ∈ ([0,4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_247 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1212 (by simpa only [he] using h1203)
    simpa only [he] using hs
  have h1216 : A 1 5 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_347 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1206
    simpa only [he] using hs
  have h1217 : A 1 5 ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_348 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1216 h1208 (by simpa only [he] using h1212)
    exact hs
  have h1218 : L 2 3 ∈ ([0] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_349 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1210
    simpa only [he] using hs
  have h1219 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_350 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1210 h1187
    simpa only [he] using hs
  have h1220 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_351 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1186 h1218 h1210 h1187 (by simpa only [he] using h1200)
    exact hs
  have h1221 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1220 h1212 h1219 (by simpa only [he] using h1211)
    exact hs
  have h1222 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h1214
    simpa only [he] using hs
  have h1223 : A 4 4 ∈ ([17] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_250 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1193 h1222 h1214 h1194 (by simpa only [he] using h497)
    exact hs
  have h1226 : A 3 5 ∈ ([4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_352 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1221 (by simpa only [he] using h1215)
    simpa only [he] using hs
  have h1227 : A 1 5 ∈ ([5,10,15] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_353 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1217 h1208 (by simpa only [he] using h1221)
    exact hs
  have h1228 : A 1 4 ∈ ([13] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_354 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1207 h480 (by simpa only [he] using h1220)
    exact hs
  have h1229 : L 1 4 ∈ ([0] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_355 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1207 h480 (by simpa only [he] using h1220)
    exact hs
  have h1230 : L 3 4 ∈ ([0] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1211 h453 (by simpa only [he] using h1223)
    exact hs
  have h1231 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_356 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1226 (by simpa only [he] using h1230)
    exact hs
  have h1233 : A 1 5 ∈ ([5] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_357 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h1227 (by simpa only [he] using h1229)
    exact hs
  have h1234 : H 1 5 ∈ ([0] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_358 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1233 h1208
    simpa only [he] using hs
  have h1235 : A 2 5 ∈ ([11,12] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_359 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1233 h1208 (by simpa only [he] using h1221)
    simpa only [he] using hs
  have h1236 : A 0 5 ∈ ([5,6,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_360 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1204 h1206 h492 (by simpa only [he] using h1228)
    exact hs
  have h1237 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_361 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1235 (by simpa only [he] using h1231)
    exact hs
  have h1239 : A 0 5 ∈ ([5,15] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_362 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1236 (by simpa only [he] using h1233)
    exact hs
  have h1240 : L 0 5 ∈ ([0] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_363 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1236 (by simpa only [he] using h1233)
    exact hs
  have h1241 : A 0 6 ∈ ([0,9,10] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_364 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1236 (by simpa only [he] using h1233)
    exact hs
  have h1242 : L 2 4 ∈ ([1] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_365 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h1235
    simpa only [he] using hs
  have h1243 : A 2 5 ∈ ([11] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_366 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1220 h1242 h1235 h1219 (by simpa only [he] using h1211)
    exact hs
  have h1244 : H 2 5 ∈ ([1] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_076 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1243 h1219
    simpa only [he] using hs
  have h1245 : L 0 4 ∈ ([1] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_367 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1204 h1239 h492 (by simpa only [he] using h1228)
    exact hs
  have h1246 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_368 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1243 h1237 h1244 (by simpa only [he] using h1231)
    exact hs
  have h1249 : A 0 6 ∈ ([0,9] : List Nat) := by
    have he : L 0 5 = (((A 0 6)+(L 0 6))/10) := r.low 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_369 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h1241 (by simpa only [he] using h1240)
    exact hs
  have h1250 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_370 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1233 h1208 (by simpa only [he] using h1243)
    exact hs
  have h1251 : A 0 5 ∈ ([15] : List Nat) := by
    have he : L 0 4 = (((A 0 5)+(L 0 5))/10) := r.low 0 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_371 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ h1239 h1240 (by simpa only [he] using h1245)
    exact hs
  have h1252 : A 1 6 ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_372 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h1234 (by simpa only [he] using h1246)
    exact hs
  have h1253 : A 1 6 ∈ ([0,1,3,5,6,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_142 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h1252 (by simpa only [he] using h1250)
    exact hs
  have h1254 : H 0 5 ∈ ([1] : List Nat) := by
    have he : H 0 5 = (((A 0 5)+(H 0 4))/10) := r.high 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_373 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1251 h492
    simpa only [he] using hs
  have h1256 : A 0 6 ∈ ([9] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_374 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1251 h1240 h1249 h1254 (by simpa only [he] using h1233)
    exact hs
  have h1257 : H 0 6 ∈ ([1] : List Nat) := by
    have he : H 0 6 = (((A 0 6)+(H 0 5))/10) := r.high 0 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h1256 h1254
    simpa only [he] using hs
  have h1258 : L 0 6 ∈ ([0] : List Nat) := by
    have he : L 0 5 = (((A 0 6)+(L 0 6))/10) := r.low 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h1256 (by simpa only [he] using h1240)
    exact hs
  have h1259 : False := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_375 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h1256 h1258 h1257 (by simpa only [he] using h1253)
    exact hs
  exact h1259

theorem node_005 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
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
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h524 : A 12 3 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h525 : A 12 4 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat))
    (h528 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h529 : A 15 3 ∈ ([9,10,11] : List Nat))
    (h530 : A 14 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h531 : A 16 3 ∈ ([0,1,2,3,9,18] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h535 : A 7 3 ∈ ([10] : List Nat))
    (h536 : A 6 4 ∈ ([7,8,17,18] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h545 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h551 : L 9 2 ∈ ([0] : List Nat))
    (h553 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h554 : H 5 4 ∈ ([0] : List Nat))
    (h555 : A 8 3 ∈ ([1] : List Nat))
    (h556 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h557 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h558 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h560 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h561 : H 7 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat)) : False := by
  have h576 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_213 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h553 (by simpa only [he] using h575)
    exact hs
  have h577 : A 6 4 ∈ ([17,18] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h575 h485 (by simpa only [he] using h536)
    simpa only [he] using hs
  have h578 : L 6 3 ∈ ([1] : List Nat) := by
    have he : L 6 3 = (((A 6 4)+(L 6 4))/10) := r.low 6 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ h577
    simpa only [he] using hs
  have h579 : A 6 4 ∈ ([17] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_216 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h578 h577 h465 (by simpa only [he] using h535)
    exact hs
  have h580 : H 6 4 ∈ ([1] : List Nat) := by
    have he : H 6 4 = (((A 6 4)+(H 6 3))/10) := r.high 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_217 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h579 h465
    simpa only [he] using hs
  have h581 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_129 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h579 h580 (by simpa only [he] using h560)
    exact hs
  have h582 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_130 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h579 h580 (by simpa only [he] using h560)
    simpa only [he] using hs
  have h583 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_131 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h582 h511 (by simpa only [he] using h557)
    simpa only [he] using hs
  have h584 : L 5 4 ∈ ([0] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h575 h485 (by simpa only [he] using h579)
    exact hs
  have h585 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 5 4 = (((A 5 5)+(L 5 5))/10) := r.low 5 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ (by simpa only [he] using h584)
    exact hs
  have cases5 : L 2 2=0 ∨ L 2 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h48
  rcases cases5 with hc5_0 | hc5_1
  ·
    have h587 : L 2 2 ∈ ([0] : List Nat) := by simpa using hc5_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_006 A L H r h49 h88 h208 h228 h240 h260 h328 h378 h381 h384 h397 h401 h402 h405 h414 h418 h421 h422 h423 h424 h436 h438 h445 h450 h453 h454 h455 h461 h471 h473 h477 h478 h480 h482 h489 h491 h492 h493 h494 h495 h497 h511 h515 h516 h524 h525 h528 h529 h530 h531 h532 h543 h544 h545 h546 h547 h548 h551 h554 h555 h556 h558 h561 h575 h576 h579 h580 h581 h582 h583 h585 h587
  ·
    have h1184 : L 2 2 ∈ ([1] : List Nat) := by simpa using hc5_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_035 A L H r h397 h401 h402 h405 h418 h421 h422 h423 h424 h450 h453 h454 h455 h477 h478 h480 h482 h489 h491 h492 h493 h494 h495 h497 h558 h575 h576 h1184

#print axioms node_028
#print axioms node_029
#print axioms node_027
#print axioms node_031
#print axioms node_032
#print axioms node_030
#print axioms node_026
#print axioms node_033
#print axioms node_025
#print axioms node_017
#print axioms node_011
#print axioms node_007
#print axioms node_034
#print axioms node_006
#print axioms node_035
#print axioms node_005
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
