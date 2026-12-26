import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part011

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_199 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h4024 : A 2 3 ∈ ([5] : List Nat))
    (h4025 : H 2 3 ∈ ([0] : List Nat))
    (h4026 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat))
    (h4236 : L 4 2 ∈ ([1] : List Nat)) : False := by
  have h4237 : A 4 3 ∈ ([12] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_316 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h455 (by simpa only [he] using h4236)
    exact hs
  have h4238 : H 4 3 ∈ ([1] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_066 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h4237 h424
    simpa only [he] using hs
  have h4239 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_317 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h4237 h495 h4238 (by simpa only [he] using h497)
    exact hs
  have h4241 : A 3 3 ∈ ([15] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_318 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h4237)
    exact hs
  have h4242 : L 3 3 ∈ ([1] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_319 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h4237)
    exact hs
  have h4243 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_240 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h494 h453 (by simpa only [he] using h4239)
    exact hs
  have h4245 : L 2 3 ∈ ([1] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_320 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4024 h4026 h4025 (by simpa only [he] using h4241)
    exact hs
  have h4246 : A 2 4 ∈ ([9] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_321 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4024 h4026 h4025 (by simpa only [he] using h4241)
    exact hs
  have h4247 : A 3 4 ∈ ([13,18] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_322 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h4243 (by simpa only [he] using h4242)
    exact hs
  have h4248 : L 2 4 ∈ ([0] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_323 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h4246 (by simpa only [he] using h4247)
    exact hs
  have h4251 : False := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h4246 h4248 (by simpa only [he] using h4245)
    exact hs
  exact h4251

theorem node_191 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1332 : H 7 4 ∈ ([1] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat))
    (h3981 : L 13 3 ∈ ([0] : List Nat))
    (h3984 : A 13 2 ∈ ([4] : List Nat))
    (h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat))
    (h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat))
    (h3989 : A 12 4 ∈ ([5,6,7,8,15,16,17,18] : List Nat))
    (h3992 : A 12 5 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h3993 : A 13 4 ∈ ([5,6,9] : List Nat))
    (h3995 : A 14 4 ∈ ([9,10,11,12] : List Nat))
    (h4014 : A 6 4 ∈ ([17] : List Nat))
    (h4015 : H 6 4 ∈ ([1] : List Nat))
    (h4016 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h4017 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h4018 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h4022 : L 2 2 ∈ ([0] : List Nat)) : False := by
  have h4023 : A 2 3 ∈ ([4,5] : List Nat) := by
    have he : L 2 2 = (((A 2 3)+(L 2 3))/10) := r.low 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_222 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h422 (by simpa only [he] using h4022)
    exact hs
  have h4024 : A 2 3 ∈ ([5] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_223 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h4022 h4023 h421 (by simpa only [he] using h402)
    exact hs
  have h4025 : H 2 3 ∈ ([0] : List Nat) := by
    have he : H 2 3 = (((A 2 3)+(H 2 2))/10) := r.high 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_224 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h4024 h421
    simpa only [he] using hs
  have h4026 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_225 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4024 h482 h4025 (by simpa only [he] using h454)
    exact hs
  have cases191 : L 4 2=0 ∨ L 4 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h88
  rcases cases191 with _hc191_0 | hc191_1
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_192 A L H r h208 h228 h240 h260 h378 h381 h436 h438 h461 h473 h511 h1314 h1315 h1316 h1317 h1319 h1322 h1326 h1327 h1332 h3980 h3981 h3984 h3986 h3988 h3989 h3992 h3993 h3995 h4014 h4015 h4016 h4017 h4018
  ·
    have h4236 : L 4 2 ∈ ([1] : List Nat) := by simpa using hc191_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_199 A L H r h423 h424 h453 h454 h455 h494 h495 h497 h4024 h4025 h4026 h4236

theorem node_200 (A L H : Nat → Nat → Nat)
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
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h4010 : A 5 4 ∈ ([8] : List Nat))
    (h4011 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h4252 : L 2 2 ∈ ([1] : List Nat)) : False := by
  have h4253 : A 2 3 ∈ ([14,15] : List Nat) := by
    have he : L 2 2 = (((A 2 3)+(L 2 3))/10) := r.low 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_324 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h422 (by simpa only [he] using h4252)
    exact hs
  have h4254 : A 2 3 ∈ ([14] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_325 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h4252 h4253 h421 (by simpa only [he] using h402)
    exact hs
  have h4255 : H 2 3 ∈ ([1] : List Nat) := by
    have he : H 2 3 = (((A 2 3)+(H 2 2))/10) := r.high 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_326 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h4254 h421
    simpa only [he] using hs
  have h4256 : A 2 4 ∈ ([4,5,6,14,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_327 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4254 h482 h4255 (by simpa only [he] using h454)
    exact hs
  have h4257 : A 3 3 ∈ ([10,11] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_328 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4254 h482 h4255 (by simpa only [he] using h454)
    simpa only [he] using hs
  have h4258 : A 3 4 ∈ ([4,7,8,9,12,13,14] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_329 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h4256 (by simpa only [he] using h494)
    simpa only [he] using hs
  have h4259 : A 4 3 ∈ ([2,3] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_330 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h4257 h423 (by simpa only [he] using h455)
    simpa only [he] using hs
  have h4260 : L 4 2 ∈ ([0] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_331 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h4259
    simpa only [he] using hs
  have h4261 : A 4 3 ∈ ([3] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_234 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h401 h4260 h4259 h424 (by simpa only [he] using h405)
    exact hs
  have h4262 : H 4 3 ∈ ([0] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h4261 h424
    simpa only [he] using hs
  have h4263 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_236 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h4261 h495 h4262 (by simpa only [he] using h497)
    exact hs
  have h4264 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_237 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h4263 h4011 (by simpa only [he] using h4010)
    exact hs
  have h4265 : A 1 3 ∈ ([6] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_332 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h4254)
    exact hs
  have h4266 : L 1 3 ∈ ([1] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_333 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h4254)
    exact hs
  have h4267 : A 1 4 ∈ ([2,3,7,8,12,13,17] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_334 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h493 h480 (by simpa only [he] using h4256)
    exact hs
  have h4268 : A 3 3 ∈ ([11] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_335 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h4257 h423 (by simpa only [he] using h4261)
    exact hs
  have h4269 : L 3 3 ∈ ([0] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_336 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h4257 h423 (by simpa only [he] using h4261)
    exact hs
  have h4270 : A 3 4 ∈ ([8,13] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_337 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h4258 h453 (by simpa only [he] using h4263)
    exact hs
  have h4271 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_241 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1329 (by simpa only [he] using h4264)
    exact hs
  have h4272 : A 0 4 ∈ ([16] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_338 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h477 h478 h491 h489 (by simpa only [he] using h4265)
    exact hs
  have h4273 : A 1 4 ∈ ([12,13,17] : List Nat) := by
    have he : L 1 3 = (((A 1 4)+(L 1 4))/10) := r.low 1 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_339 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h4267 (by simpa only [he] using h4266)
    exact hs
  have h4274 : A 0 5 ∈ ([4,5,6,14,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_340 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h4272 h492 (by simpa only [he] using h4273)
    exact hs
  have h4275 : A 1 4 ∈ ([12,13] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_341 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h4272 h492 (by simpa only [he] using h4273)
    simpa only [he] using hs
  have h4276 : H 1 4 ∈ ([1] : List Nat) := by
    have he : H 1 4 = (((A 1 4)+(H 1 3))/10) := r.high 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_342 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h4275 h480
    simpa only [he] using hs
  have h4277 : A 2 4 ∈ ([4,5,6] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_343 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h4275 h480 (by simpa only [he] using h4256)
    simpa only [he] using hs
  have h4278 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_344 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4254 h4277 h4255 (by simpa only [he] using h4268)
    exact hs
  have h4279 : A 3 4 ∈ ([8] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_345 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h4270 (by simpa only [he] using h4269)
    exact hs
  have h4280 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_346 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h4278 (by simpa only [he] using h4279)
    exact hs
  have h4282 : A 4 4 ∈ ([17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h4279 h453 (by simpa only [he] using h4263)
    simpa only [he] using hs
  have h4283 : A 3 5 ∈ ([0,4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_247 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h4280 (by simpa only [he] using h4271)
    simpa only [he] using hs
  have h4284 : A 1 5 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_347 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h4274
    simpa only [he] using hs
  have h4285 : A 1 5 ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_348 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h4284 h4276 (by simpa only [he] using h4280)
    exact hs
  have h4286 : L 2 3 ∈ ([0] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_349 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h4278
    simpa only [he] using hs
  have h4287 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_350 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4278 h4255
    simpa only [he] using hs
  have h4288 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_351 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h4254 h4286 h4278 h4255 (by simpa only [he] using h4268)
    exact hs
  have h4289 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h4288 h4280 h4287 (by simpa only [he] using h4279)
    exact hs
  have h4290 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h4282
    simpa only [he] using hs
  have h4291 : A 4 4 ∈ ([17] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_250 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h4261 h4290 h4282 h4262 (by simpa only [he] using h497)
    exact hs
  have h4294 : A 3 5 ∈ ([4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_352 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h4289 (by simpa only [he] using h4283)
    simpa only [he] using hs
  have h4295 : A 1 5 ∈ ([5,10,15] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_353 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h4285 h4276 (by simpa only [he] using h4289)
    exact hs
  have h4296 : A 1 4 ∈ ([13] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_354 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h4275 h480 (by simpa only [he] using h4288)
    exact hs
  have h4297 : L 1 4 ∈ ([0] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_355 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h4275 h480 (by simpa only [he] using h4288)
    exact hs
  have h4298 : L 3 4 ∈ ([0] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h4279 h453 (by simpa only [he] using h4291)
    exact hs
  have h4299 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_356 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h4294 (by simpa only [he] using h4298)
    exact hs
  have h4301 : A 1 5 ∈ ([5] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_357 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h4295 (by simpa only [he] using h4297)
    exact hs
  have h4302 : H 1 5 ∈ ([0] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_358 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h4301 h4276
    simpa only [he] using hs
  have h4303 : A 2 5 ∈ ([11,12] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_359 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h4301 h4276 (by simpa only [he] using h4289)
    simpa only [he] using hs
  have h4304 : A 0 5 ∈ ([5,6,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_360 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h4272 h4274 h492 (by simpa only [he] using h4296)
    exact hs
  have h4305 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_361 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h4303 (by simpa only [he] using h4299)
    exact hs
  have h4307 : A 0 5 ∈ ([5,15] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_362 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h4304 (by simpa only [he] using h4301)
    exact hs
  have h4308 : L 0 5 ∈ ([0] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_363 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h4304 (by simpa only [he] using h4301)
    exact hs
  have h4309 : A 0 6 ∈ ([0,9,10] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_364 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h4304 (by simpa only [he] using h4301)
    exact hs
  have h4310 : L 2 4 ∈ ([1] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_365 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h4303
    simpa only [he] using hs
  have h4311 : A 2 5 ∈ ([11] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_366 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h4288 h4310 h4303 h4287 (by simpa only [he] using h4279)
    exact hs
  have h4312 : H 2 5 ∈ ([1] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_076 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h4311 h4287
    simpa only [he] using hs
  have h4313 : L 0 4 ∈ ([1] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_367 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h4272 h4307 h492 (by simpa only [he] using h4296)
    exact hs
  have h4314 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_368 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h4311 h4305 h4312 (by simpa only [he] using h4299)
    exact hs
  have h4317 : A 0 6 ∈ ([0,9] : List Nat) := by
    have he : L 0 5 = (((A 0 6)+(L 0 6))/10) := r.low 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_369 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h4309 (by simpa only [he] using h4308)
    exact hs
  have h4318 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_370 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h4301 h4276 (by simpa only [he] using h4311)
    exact hs
  have h4319 : A 0 5 ∈ ([15] : List Nat) := by
    have he : L 0 4 = (((A 0 5)+(L 0 5))/10) := r.low 0 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_371 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ h4307 h4308 (by simpa only [he] using h4313)
    exact hs
  have h4320 : A 1 6 ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_372 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h4302 (by simpa only [he] using h4314)
    exact hs
  have h4321 : A 1 6 ∈ ([0,1,3,5,6,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_142 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h4320 (by simpa only [he] using h4318)
    exact hs
  have h4322 : H 0 5 ∈ ([1] : List Nat) := by
    have he : H 0 5 = (((A 0 5)+(H 0 4))/10) := r.high 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_373 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h4319 h492
    simpa only [he] using hs
  have h4324 : A 0 6 ∈ ([9] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_374 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h4319 h4308 h4317 h4322 (by simpa only [he] using h4301)
    exact hs
  have h4325 : H 0 6 ∈ ([1] : List Nat) := by
    have he : H 0 6 = (((A 0 6)+(H 0 5))/10) := r.high 0 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h4324 h4322
    simpa only [he] using hs
  have h4326 : L 0 6 ∈ ([0] : List Nat) := by
    have he : L 0 5 = (((A 0 6)+(L 0 6))/10) := r.low 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h4324 (by simpa only [he] using h4308)
    exact hs
  have h4327 : False := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_375 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h4324 h4326 h4325 (by simpa only [he] using h4321)
    exact hs
  exact h4327

theorem node_190 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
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
    (h1306 : A 7 3 ∈ ([10] : List Nat))
    (h1307 : A 6 4 ∈ ([7,8,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1328 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1331 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1332 : H 7 4 ∈ ([1] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat))
    (h3981 : L 13 3 ∈ ([0] : List Nat))
    (h3984 : A 13 2 ∈ ([4] : List Nat))
    (h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat))
    (h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat))
    (h3989 : A 12 4 ∈ ([5,6,7,8,15,16,17,18] : List Nat))
    (h3992 : A 12 5 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h3993 : A 13 4 ∈ ([5,6,9] : List Nat))
    (h3995 : A 14 4 ∈ ([9,10,11,12] : List Nat))
    (h4010 : A 5 4 ∈ ([8] : List Nat)) : False := by
  have h4011 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_213 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h1324 (by simpa only [he] using h4010)
    exact hs
  have h4012 : A 6 4 ∈ ([17,18] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h4010 h485 (by simpa only [he] using h1307)
    simpa only [he] using hs
  have h4013 : L 6 3 ∈ ([1] : List Nat) := by
    have he : L 6 3 = (((A 6 4)+(L 6 4))/10) := r.low 6 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ h4012
    simpa only [he] using hs
  have h4014 : A 6 4 ∈ ([17] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_216 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h4013 h4012 h465 (by simpa only [he] using h1306)
    exact hs
  have h4015 : H 6 4 ∈ ([1] : List Nat) := by
    have he : H 6 4 = (((A 6 4)+(H 6 3))/10) := r.high 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_217 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h4014 h465
    simpa only [he] using hs
  have h4016 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_129 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h4014 h4015 (by simpa only [he] using h1331)
    exact hs
  have h4017 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_130 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h4014 h4015 (by simpa only [he] using h1331)
    simpa only [he] using hs
  have h4018 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_131 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h4017 h511 (by simpa only [he] using h1328)
    simpa only [he] using hs
  have cases190 : L 2 2=0 ∨ L 2 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h48
  rcases cases190 with hc190_0 | hc190_1
  ·
    have h4022 : L 2 2 ∈ ([0] : List Nat) := by simpa using hc190_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_191 A L H r h88 h208 h228 h240 h260 h378 h381 h397 h402 h421 h422 h423 h424 h436 h438 h453 h454 h455 h461 h473 h482 h494 h495 h497 h511 h1314 h1315 h1316 h1317 h1319 h1322 h1326 h1327 h1332 h3980 h3981 h3984 h3986 h3988 h3989 h3992 h3993 h3995 h4014 h4015 h4016 h4017 h4018 h4022
  ·
    have h4252 : L 2 2 ∈ ([1] : List Nat) := by simpa using hc190_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_200 A L H r h397 h401 h402 h405 h418 h421 h422 h423 h424 h450 h453 h454 h455 h477 h478 h480 h482 h489 h491 h492 h493 h494 h495 h497 h1329 h4010 h4011 h4252

theorem node_188 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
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
    (h442 : A 12 3 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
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
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1303 : A 13 4 ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat))
    (h1306 : A 7 3 ∈ ([10] : List Nat))
    (h1307 : A 6 4 ∈ ([7,8,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1318 : A 11 3 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1320 : A 5 4 ∈ ([3,8] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1328 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1331 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1332 : H 7 4 ∈ ([1] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat)) : False := by
  have h3981 : L 13 3 ∈ ([0] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_358 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h3980 (by simpa only [he] using h1289)
    exact hs
  have h3982 : H 13 2 ∈ ([0] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_359 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h3980 (by simpa only [he] using h1289)
    exact hs
  have h3983 : A 13 4 ∈ ([0,1,4,5,6,9] : List Nat) := by
    have he : L 13 3 = (((A 13 4)+(L 13 4))/10) := r.low 13 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_360 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ h1303 (by simpa only [he] using h3981)
    exact hs
  have h3984 : A 13 2 ∈ ([4] : List Nat) := by
    have he : H 13 2 = (((A 13 2)+(H 13 1))/10) := r.high 13 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_361 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h414 h384 (by simpa only [he] using h3982)
    exact hs
  have h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_362 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1319 h442 (by simpa only [he] using h3984)
    exact hs
  have h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_363 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1318 h438 (by simpa only [he] using h3986)
    exact hs
  have h3989 : A 12 4 ∈ ([5,6,7,8,15,16,17,18] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_364 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h3986 (by simpa only [he] using h3980)
    exact hs
  have h3992 : A 12 5 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_365 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h3989 (by simpa only [he] using h3983)
    exact hs
  have h3993 : A 13 4 ∈ ([5,6,9] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_366 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h3989 (by simpa only [he] using h3983)
    simpa only [he] using hs
  have h3995 : A 14 4 ∈ ([9,10,11,12] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_367 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h3993 h473 (by simpa only [he] using h1300)
    simpa only [he] using hs
  have cases188 : A 5 4=3 ∨ A 5 4=8 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1320
  rcases cases188 with hc188_0 | hc188_1
  ·
    have h3997 : A 5 4 ∈ ([3] : List Nat) := by simpa using hc188_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_189 A L H r h455 h495 h497 h1324 h3997
  ·
    have h4010 : A 5 4 ∈ ([8] : List Nat) := by simpa using hc188_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_190 A L H r h48 h88 h208 h228 h240 h260 h378 h381 h397 h401 h402 h405 h418 h421 h422 h423 h424 h436 h438 h450 h453 h454 h455 h461 h465 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h511 h1306 h1307 h1314 h1315 h1316 h1317 h1319 h1322 h1324 h1326 h1327 h1328 h1329 h1331 h1332 h3980 h3981 h3984 h3986 h3988 h3989 h3992 h3993 h3995 h4010

theorem node_038 (A L H : Nat → Nat → Nat)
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
    (h442 : A 12 3 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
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
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1290 : A 13 3 ∈ ([7,8] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1303 : A 13 4 ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat))
    (h1306 : A 7 3 ∈ ([10] : List Nat)) : False := by
  have h1307 : A 6 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_109 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h510 h465 (by simpa only [he] using h1306)
    exact hs
  have h1308 : A 7 4 ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_110 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h1307
    simpa only [he] using hs
  have h1309 : A 8 3 ∈ ([0,1] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_111 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h1306 h502 (by simpa only [he] using h504)
    simpa only [he] using hs
  have h1310 : A 9 2 ∈ ([10,11] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_112 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h1309 h373 (by simpa only [he] using h505)
    simpa only [he] using hs
  have h1311 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_113 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1309 h461 (by simpa only [he] using h506)
    simpa only [he] using hs
  have h1312 : A 10 2 ∈ ([1,2] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_114 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h1310 h374 (by simpa only [he] using h507)
    simpa only [he] using hs
  have h1313 : L 10 1 ∈ ([0] : List Nat) := by
    have he : L 10 1 = (((A 10 2)+(L 10 2))/10) := r.low 10 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ h1312
    simpa only [he] using hs
  have h1314 : A 10 2 ∈ ([2] : List Nat) := by
    have he : A 11 1 = (((A 10 1)+(L 10 1))%10+((A 10 2)+(H 10 1))%10) := r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_115 ⟨A 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).1)⟩ ⟨L 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.1)⟩ ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h200 h1313 h1312 h375 (by simpa only [he] using h220)
    exact hs
  have h1315 : H 10 2 ∈ ([0] : List Nat) := by
    have he : H 10 2 = (((A 10 2)+(H 10 1))/10) := r.high 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h1314 h375
    simpa only [he] using hs
  have h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_116 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h437 h1315 (by simpa only [he] using h412)
    exact hs
  have h1317 : A 11 2 ∈ ([2,6,7] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_117 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h437 h1315 (by simpa only [he] using h412)
    simpa only [he] using hs
  have h1318 : A 11 3 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_292 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h1316
    simpa only [he] using hs
  have h1319 : A 12 2 ∈ ([4,13,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_119 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h378 (by simpa only [he] using h382)
    simpa only [he] using hs
  have h1320 : A 5 4 ∈ ([3,8] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_120 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h513 h485 (by simpa only [he] using h1307)
    exact hs
  have h1321 : A 9 2 ∈ ([11] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_121 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h1310 h374 (by simpa only [he] using h1314)
    exact hs
  have h1322 : L 9 2 ∈ ([0] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h1310 h374 (by simpa only [he] using h1314)
    exact hs
  have h1323 : A 9 3 ∈ ([1,2,4,6,7,9,11] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_122 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1311 h436 (by simpa only [he] using h1316)
    exact hs
  have h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_123 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h514 (by simpa only [he] using h1320)
    exact hs
  have h1325 : H 5 4 ∈ ([0] : List Nat) := by
    have he : H 5 4 = (((A 5 4)+(H 5 3))/10) := r.high 5 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_146 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h1320 h485
    simpa only [he] using hs
  have h1326 : A 8 3 ∈ ([1] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_124 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h1309 h373 (by simpa only [he] using h1321)
    exact hs
  have h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat) := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_125 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h1323 (by simpa only [he] using h1322)
    exact hs
  have h1328 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_126 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h461 (by simpa only [he] using h1327)
    exact hs
  have h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_147 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ (by simpa only [he] using h1324)
    exact hs
  have h1330 : L 7 3 ∈ ([1] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_141 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h1306 h502 (by simpa only [he] using h1326)
    exact hs
  have h1331 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 7 3 = (((A 7 4)+(L 7 4))/10) := r.low 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_127 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ h1308 (by simpa only [he] using h1330)
    exact hs
  have h1332 : H 7 4 ∈ ([1] : List Nat) := by
    have he : H 7 4 = (((A 7 4)+(H 7 3))/10) := r.high 7 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_128 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h1331 h511
    simpa only [he] using hs
  have cases38 : A 13 3=7 ∨ A 13 3=8 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1290
  rcases cases38 with hc38_0 | hc38_1
  ·
    have h1333 : A 13 3 ∈ ([7] : List Nat) := by simpa using hc38_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_039 A L H r h48 h49 h88 h208 h228 h240 h260 h328 h378 h381 h384 h397 h401 h402 h405 h414 h418 h421 h422 h423 h424 h436 h438 h442 h445 h450 h453 h454 h455 h461 h465 h471 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h511 h1289 h1298 h1299 h1300 h1301 h1302 h1303 h1306 h1307 h1314 h1315 h1316 h1317 h1318 h1319 h1320 h1322 h1324 h1325 h1326 h1327 h1328 h1329 h1331 h1333
  ·
    have h3980 : A 13 3 ∈ ([8] : List Nat) := by simpa using hc38_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_188 A L H r h48 h88 h208 h228 h240 h260 h378 h381 h384 h397 h401 h402 h405 h414 h418 h421 h422 h423 h424 h436 h438 h442 h450 h453 h454 h455 h461 h465 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h511 h1289 h1300 h1303 h1306 h1307 h1314 h1315 h1316 h1317 h1318 h1319 h1320 h1322 h1324 h1326 h1327 h1328 h1329 h1331 h1332 h3980

theorem node_201 (A L H : Nat → Nat → Nat)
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
    (h4328 : A 7 3 ∈ ([12] : List Nat)) : False := by
  have h4329 : L 6 3 ∈ ([1] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_271 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h510 h465 (by simpa only [he] using h4328)
    exact hs
  have h4330 : A 6 4 ∈ ([9] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_272 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h510 h465 (by simpa only [he] using h4328)
    exact hs
  have h4331 : H 6 4 ∈ ([0] : List Nat) := by
    have he : H 6 4 = (((A 6 4)+(H 6 3))/10) := r.high 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h4330 h465
    simpa only [he] using hs
  have h4332 : L 7 3 ∈ ([1] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_273 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h4328 h502 (by simpa only [he] using h504)
    exact hs
  have h4333 : A 8 3 ∈ ([5] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_274 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h4328 h502 (by simpa only [he] using h504)
    simpa only [he] using hs
  have h4334 : A 9 2 ∈ ([15] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_275 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h4333 h373 (by simpa only [he] using h505)
    simpa only [he] using hs
  have h4335 : A 9 3 ∈ ([5,6,7,9,10,11,12,14,15] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_276 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h4333 h461 (by simpa only [he] using h506)
    simpa only [he] using hs
  have h4336 : L 9 2 ∈ ([1] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_277 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h4334 h374 (by simpa only [he] using h507)
    exact hs
  have h4337 : A 10 2 ∈ ([11] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_278 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h4334 h374 (by simpa only [he] using h507)
    simpa only [he] using hs
  have h4339 : H 10 2 ∈ ([1] : List Nat) := by
    have he : H 10 2 = (((A 10 2)+(H 10 1))/10) := r.high 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_279 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h4337 h375
    simpa only [he] using hs
  have h4340 : A 10 3 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_280 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h4337 h437 h4339 (by simpa only [he] using h412)
    exact hs
  have h4341 : L 6 4 ∈ ([1] : List Nat) := by
    have he : L 6 3 = (((A 6 4)+(L 6 4))/10) := r.low 6 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ h4330 (by simpa only [he] using h4329)
    exact hs
  have h4344 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 7 3 = (((A 7 4)+(L 7 4))/10) := r.low 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ (by simpa only [he] using h4332)
    exact hs
  have h4345 : A 9 3 ∈ ([9,10,11,12,14,15] : List Nat) := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_281 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h4335 (by simpa only [he] using h4336)
    exact hs
  have h4346 : A 9 3 ∈ ([9,11,12,14] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_282 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h4345 h436 (by simpa only [he] using h4340)
    exact hs
  have h4348 : A 6 5 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 6 4 = (((A 6 5)+(L 6 5))/10) := r.low 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ (by simpa only [he] using h4341)
    exact hs
  have h4350 : A 7 4 ∈ ([9] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_283 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h4330 h4341 h4348 h4331 (by simpa only [he] using h4344)
    simpa only [he] using hs
  have h4353 : L 7 4 ∈ ([1] : List Nat) := by
    have he : L 7 3 = (((A 7 4)+(L 7 4))/10) := r.low 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ h4350 (by simpa only [he] using h4332)
    exact hs
  have h4355 : A 8 4 ∈ ([0] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_284 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h4350 h4353 h511
    simpa only [he] using hs
  have h4356 : False := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_285 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h4333 h4355 h461 (by simpa only [he] using h4346)
    exact hs
  exact h4356

theorem node_037 (A L H : Nat → Nat → Nat)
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
    (h1289 : A 14 3 ∈ ([16] : List Nat)) : False := by
  have h1290 : A 13 3 ∈ ([7,8] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_286 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h470 (by simpa only [he] using h1289)
    exact hs
  have h1291 : A 15 2 ∈ ([6] : List Nat) := by
    have he : A 15 2 = (((A 14 2)+(L 14 2))%10+((A 14 3)+(H 14 2))%10) := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_287 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h387 h413 h1289 h388 (by simpa only [he] using h441)
    simpa only [he] using hs
  have h1292 : A 15 3 ∈ ([6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_288 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h1289 h471 (by simpa only [he] using h472)
    simpa only [he] using hs
  have h1293 : A 16 2 ∈ ([13,14] : List Nat) := by
    have he : A 16 2 = (((A 15 2)+(L 15 2))%10+((A 15 2)+(H 15 1))%10) := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_199 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h1291 h389 (by simpa only [he] using h391)
    simpa only [he] using hs
  have h1294 : L 16 1 ∈ ([1] : List Nat) := by
    have he : L 16 1 = (((A 16 2)+(L 16 2))/10) := r.low 16 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_200 ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨L 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).2.1)⟩ h1293
    simpa only [he] using hs
  have h1295 : A 16 2 ∈ ([13] : List Nat) := by
    have he : A 17 1 = (((A 16 1)+(L 16 1))%10+((A 16 2)+(H 16 1))%10) := r.even 16 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_289 ⟨A 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).1)⟩ ⟨L 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.1)⟩ ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨H 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.2)⟩ h320 h1294 h1293 h390 (by simpa only [he] using h340)
    exact hs
  have h1298 : L 15 2 ∈ ([0] : List Nat) := by
    have he : A 16 2 = (((A 15 2)+(L 15 2))%10+((A 15 2)+(H 15 1))%10) := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_205 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h1291 h389 (by simpa only [he] using h1295)
    exact hs
  have h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat) := by
    have he : L 15 2 = (((A 15 3)+(L 15 3))/10) := r.low 15 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_290 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ h1292 (by simpa only [he] using h1298)
    exact hs
  have h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_291 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h1289 h471 (by simpa only [he] using h1299)
    exact hs
  have h1301 : H 15 3 ∈ ([0] : List Nat) := by
    have he : H 15 3 = (((A 15 3)+(H 15 2))/10) := r.high 15 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_108 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h1299 h445
    simpa only [he] using hs
  have h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 16 3 = (((A 15 3)+(L 15 3))%10+((A 15 3)+(H 15 2))%10) := r.odd 15 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_109 ⟨A 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).1)⟩ ⟨L 15 3,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 3).2.1)⟩ ⟨H 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.2)⟩ h1299 h445
    simpa only [he] using hs
  have h1303 : A 13 4 ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_130 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h473 (by simpa only [he] using h1300)
    exact hs
  have cases37 : A 7 3=10 ∨ A 7 3=12 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h503
  rcases cases37 with hc37_0 | hc37_1
  ·
    have h1306 : A 7 3 ∈ ([10] : List Nat) := by simpa using hc37_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_038 A L H r h48 h49 h88 h200 h208 h220 h228 h240 h260 h328 h372 h373 h374 h375 h378 h381 h382 h384 h397 h401 h402 h405 h407 h412 h414 h418 h421 h422 h423 h424 h436 h437 h438 h442 h445 h450 h453 h454 h455 h461 h465 h471 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h502 h504 h505 h506 h507 h510 h511 h513 h514 h1289 h1290 h1298 h1299 h1300 h1301 h1302 h1303 h1306
  ·
    have h4328 : A 7 3 ∈ ([12] : List Nat) := by simpa using hc37_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_201 A L H r h372 h373 h374 h375 h407 h412 h436 h437 h461 h465 h496 h502 h504 h505 h506 h507 h510 h511 h4328

theorem node_001 (A L H : Nat → Nat → Nat)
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
    (h366 : A 6 2 ∈ ([7] : List Nat))
    (h367 : H 6 2 ∈ ([0] : List Nat))
    (h369 : H 7 1 ∈ ([0] : List Nat))
    (h372 : A 8 2 ∈ ([9] : List Nat))
    (h373 : H 8 2 ∈ ([1] : List Nat))
    (h374 : H 9 1 ∈ ([0] : List Nat))
    (h375 : H 10 1 ∈ ([1] : List Nat))
    (h376 : A 10 2 ∈ ([1,2,11,12] : List Nat))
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
    (h408 : A 7 2 ∈ ([9,14] : List Nat))
    (h412 : A 11 2 ∈ ([1,2,6,7] : List Nat))
    (h413 : L 14 2 ∈ ([1] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h427 : H 5 2 ∈ ([0] : List Nat))
    (h430 : A 8 3 ∈ ([0,1,5,6] : List Nat))
    (h431 : A 9 2 ∈ ([10,11,15,16] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h437 : A 10 3 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h440 : A 14 3 ∈ ([11,16] : List Nat))
    (h441 : A 15 2 ∈ ([1,6] : List Nat))
    (h442 : A 12 3 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h460 : A 7 3 ∈ ([9,10,12,13] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h463 : L 6 2 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h466 : A 6 4 ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat))
    (h469 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16] : List Nat))
    (h470 : A 13 3 ∈ ([5,7,8] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h472 : A 15 3 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h486 : A 5 3 ∈ ([11,13] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat)) : False := by
  have h497 : A 5 3 ∈ ([11] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_136 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h486 h427 (by simpa only [he] using h496)
    exact hs
  have h498 : L 5 3 ∈ ([0] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_137 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h486 h427 (by simpa only [he] using h496)
    exact hs
  have h499 : A 7 2 ∈ ([9] : List Nat) := by
    have he : A 7 2 = (((A 6 2)+(L 6 2))%10+((A 6 3)+(H 6 2))%10) := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_138 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h366 h463 h496 h367 (by simpa only [he] using h408)
    simpa only [he] using hs
  have h500 : A 6 4 ∈ ([6,7,8,9,16,17,18] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_084 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h466 h465 (by simpa only [he] using h460)
    exact hs
  have h501 : A 7 3 ∈ ([9,10,12] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_085 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h466 h465 (by simpa only [he] using h460)
    simpa only [he] using hs
  have h502 : H 7 2 ∈ ([0] : List Nat) := by
    have he : H 7 2 = (((A 7 2)+(H 7 1))/10) := r.high 7 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨H 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).2.2)⟩ h499 h369
    simpa only [he] using hs
  have h503 : A 7 3 ∈ ([10,12] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_086 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h501 h502 (by simpa only [he] using h430)
    exact hs
  have h504 : A 8 3 ∈ ([0,1,5] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_087 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h501 h502 (by simpa only [he] using h430)
    simpa only [he] using hs
  have h505 : A 9 2 ∈ ([10,11,15] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_088 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h504 h373 (by simpa only [he] using h431)
    simpa only [he] using hs
  have h506 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_089 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h504 h461 (by simpa only [he] using h469)
    simpa only [he] using hs
  have h507 : A 10 2 ∈ ([1,2,11] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_090 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h505 h374 (by simpa only [he] using h376)
    simpa only [he] using hs
  have h508 : A 5 4 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 5 3 = (((A 5 4)+(L 5 4))/10) := r.low 5 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ (by simpa only [he] using h498)
    exact hs
  have h509 : A 5 4 ∈ ([2,3,4,7,8,9] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_091 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h508 h485 (by simpa only [he] using h500)
    exact hs
  have h510 : A 6 4 ∈ ([7,8,9,17,18] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_092 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h500 h465 (by simpa only [he] using h503)
    exact hs
  have h511 : H 7 3 ∈ ([1] : List Nat) := by
    have he : H 7 3 = (((A 7 3)+(H 7 2))/10) := r.high 7 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_093 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h503 h502
    simpa only [he] using hs
  have h512 : A 4 5 ∈ ([0,1,2,3,4,6,7,8,9,10,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_094 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 (by simpa only [he] using h509)
    exact hs
  have h513 : A 5 4 ∈ ([3,4,8,9] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_095 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h509 h485 (by simpa only [he] using h510)
    exact hs
  have h514 : A 4 5 ∈ ([0,1,2,3,4,7,8,9,10,11,12,13,14,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_096 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h512 (by simpa only [he] using h513)
    exact hs
  have cases1 : A 14 3=11 ∨ A 14 3=16 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h440
  rcases cases1 with hc1_0 | hc1_1
  ·
    have h515 : A 14 3 ∈ ([11] : List Nat) := by simpa using hc1_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_002 A L H r h48 h49 h88 h200 h208 h220 h228 h240 h260 h320 h328 h340 h372 h373 h374 h375 h378 h381 h382 h384 h387 h388 h389 h390 h391 h397 h401 h402 h405 h407 h412 h413 h414 h418 h421 h422 h423 h424 h436 h437 h438 h441 h442 h445 h450 h453 h454 h455 h461 h465 h470 h471 h472 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h502 h503 h504 h505 h506 h507 h510 h511 h513 h514 h515
  ·
    have h1289 : A 14 3 ∈ ([16] : List Nat) := by simpa using hc1_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_037 A L H r h48 h49 h88 h200 h208 h220 h228 h240 h260 h320 h328 h340 h372 h373 h374 h375 h378 h381 h382 h384 h387 h388 h389 h390 h391 h397 h401 h402 h405 h407 h412 h413 h414 h418 h421 h422 h423 h424 h436 h437 h438 h441 h442 h445 h450 h453 h454 h455 h461 h465 h470 h471 h472 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h502 h503 h504 h505 h506 h507 h510 h511 h513 h514 h1289

theorem node_202 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h427 : H 5 2 ∈ ([0] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h460 : A 7 3 ∈ ([9,10,12,13] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h466 : A 6 4 ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h486 : A 5 3 ∈ ([11,13] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h4357 : A 6 3 ∈ ([7] : List Nat)) : False := by
  have h4358 : A 5 3 ∈ ([13] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_492 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h486 h427 (by simpa only [he] using h4357)
    exact hs
  have h4359 : L 5 3 ∈ ([1] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_493 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h486 h427 (by simpa only [he] using h4357)
    exact hs
  have h4361 : A 6 4 ∈ ([1,2,3,4,5,6,11,12,13,14,15,16] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_384 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h4357 h466 h465 (by simpa only [he] using h460)
    exact hs
  have h4366 : A 4 3 ∈ ([3] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_495 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h495 (by simpa only [he] using h4358)
    exact hs
  have h4367 : L 4 3 ∈ ([1] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_496 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h495 (by simpa only [he] using h4358)
    exact hs
  have h4368 : A 4 4 ∈ ([8,9,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_497 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h495 (by simpa only [he] using h4358)
    exact hs
  have h4369 : A 5 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 5 3 = (((A 5 4)+(L 5 4))/10) := r.low 5 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ (by simpa only [he] using h4359)
    exact hs
  have h4370 : A 5 4 ∈ ([10,11,12,15,16,17] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_385 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h4369 h485 (by simpa only [he] using h4361)
    exact hs
  have h4376 : H 4 3 ∈ ([0] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h4366 h424
    simpa only [he] using hs
  have h4377 : A 4 4 ∈ ([9] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_500 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h4366 h4367 h4368 h4376 (by simpa only [he] using h4358)
    exact hs
  have h4378 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h4377 (by simpa only [he] using h4367)
    exact hs
  have h4381 : H 4 4 ∈ ([0] : List Nat) := by
    have he : H 4 4 = (((A 4 4)+(H 4 3))/10) := r.high 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h4377 h4376
    simpa only [he] using hs
  have h4382 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_386 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h4377 h4378 h4381 (by simpa only [he] using h4370)
    exact hs
  exact h4382

theorem node_000 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h0 : A 0 1 ∈ ([13] : List Nat))
    (h20 : A 1 1 ∈ ([6] : List Nat))
    (h40 : A 2 1 ∈ ([14] : List Nat))
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h60 : A 3 1 ∈ ([9] : List Nat))
    (h80 : A 4 1 ∈ ([0] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h100 : A 5 1 ∈ ([0] : List Nat))
    (h120 : A 6 1 ∈ ([0] : List Nat))
    (h127 : L 6 1 ∈ ([0] : List Nat))
    (h140 : A 7 1 ∈ ([7] : List Nat))
    (h160 : A 8 1 ∈ ([15] : List Nat))
    (h180 : A 9 1 ∈ ([5] : List Nat))
    (h200 : A 10 1 ∈ ([11] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h220 : A 11 1 ∈ ([4] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h280 : A 14 1 ∈ ([5] : List Nat))
    (h300 : A 15 1 ∈ ([15] : List Nat))
    (h320 : A 16 1 ∈ ([11] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h340 : A 17 1 ∈ ([6] : List Nat)) : False := by
  have h346 : H 0 1 ∈ ([1] : List Nat) := by
    have he : H 0 1 = (((A 0 1)+(H 0 0))/10) := r.high 0 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_000 ⟨A 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).1)⟩ ⟨H 0 0,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 0).2.2)⟩ h0
    simpa only [he] using hs
  have h347 : A 0 2 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 1 1 = (((A 0 1)+(L 0 1))%10+((A 0 2)+(H 0 1))%10) := r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_001 ⟨A 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).1)⟩ ⟨L 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.1)⟩ ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨H 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.2)⟩ h0 h346 (by simpa only [he] using h20)
    exact hs
  have h348 : A 1 2 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he : A 1 2 = (((A 0 2)+(L 0 2))%10+((A 0 3)+(H 0 2))%10) := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_002 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h347
    simpa only [he] using hs
  have h349 : H 1 1 ∈ ([0] : List Nat) := by
    have he : H 1 1 = (((A 1 1)+(H 1 0))/10) := r.high 1 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_003 ⟨A 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).1)⟩ ⟨H 1 0,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 0).2.2)⟩ h20
    simpa only [he] using hs
  have h350 : L 1 1 ∈ ([1] : List Nat) := by
    have he : A 2 1 = (((A 1 1)+(L 1 1))%10+((A 1 1)+(H 1 0))%10) := r.odd 1 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_004 ⟨A 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).1)⟩ ⟨L 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.1)⟩ ⟨H 1 0,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 0).2.2)⟩ h20 (by simpa only [he] using h40)
    exact hs
  have h352 : H 2 1 ∈ ([1] : List Nat) := by
    have he : H 2 1 = (((A 2 1)+(H 2 0))/10) := r.high 2 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_005 ⟨A 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).1)⟩ ⟨H 2 0,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 0).2.2)⟩ h40
    simpa only [he] using hs
  have h353 : A 2 2 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 3 1 = (((A 2 1)+(L 2 1))%10+((A 2 2)+(H 2 1))%10) := r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_006 ⟨A 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).1)⟩ ⟨L 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.1)⟩ ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨H 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.2)⟩ h40 h352 (by simpa only [he] using h60)
    exact hs
  have h354 : A 3 2 ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_078 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h353
    simpa only [he] using hs
  have h355 : L 3 1 ∈ ([1] : List Nat) := by
    have he : A 4 1 = (((A 3 1)+(L 3 1))%10+((A 3 1)+(H 3 0))%10) := r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_007 ⟨A 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).1)⟩ ⟨L 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.1)⟩ ⟨H 3 0,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 0).2.2)⟩ h60 (by simpa only [he] using h80)
    exact hs
  have h356 : H 3 0 ∈ ([1] : List Nat) := by
    have he : A 4 1 = (((A 3 1)+(L 3 1))%10+((A 3 1)+(H 3 0))%10) := r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_008 ⟨A 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).1)⟩ ⟨L 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.1)⟩ ⟨H 3 0,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 0).2.2)⟩ h60 (by simpa only [he] using h80)
    exact hs
  have h357 : H 4 1 ∈ ([0] : List Nat) := by
    have he : H 4 1 = (((A 4 1)+(H 4 0))/10) := r.high 4 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_009 ⟨A 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).1)⟩ ⟨H 4 0,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 0).2.2)⟩ h80
    simpa only [he] using hs
  have h358 : L 4 1 ∈ ([0] : List Nat) := by
    have he : A 5 1 = (((A 4 1)+(L 4 1))%10+((A 4 2)+(H 4 1))%10) := r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_010 ⟨A 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).1)⟩ ⟨L 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.1)⟩ ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨H 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.2)⟩ h80 h357 (by simpa only [he] using h100)
    exact hs
  have h359 : A 4 2 ∈ ([0,10] : List Nat) := by
    have he : A 5 1 = (((A 4 1)+(L 4 1))%10+((A 4 2)+(H 4 1))%10) := r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_011 ⟨A 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).1)⟩ ⟨L 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.1)⟩ ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨H 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.2)⟩ h80 h357 (by simpa only [he] using h100)
    exact hs
  have h360 : A 5 2 ∈ ([0,1,2,3,4,5,6,7,8,9,10] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_012 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h359
    simpa only [he] using hs
  have h361 : H 5 1 ∈ ([0] : List Nat) := by
    have he : H 5 1 = (((A 5 1)+(H 5 0))/10) := r.high 5 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_009 ⟨A 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).1)⟩ ⟨H 5 0,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 0).2.2)⟩ h100
    simpa only [he] using hs
  have h362 : L 5 1 ∈ ([0] : List Nat) := by
    have he : A 6 1 = (((A 5 1)+(L 5 1))%10+((A 5 1)+(H 5 0))%10) := r.odd 5 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_013 ⟨A 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).1)⟩ ⟨L 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.1)⟩ ⟨H 5 0,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 0).2.2)⟩ h100 (by simpa only [he] using h120)
    exact hs
  have h364 : A 6 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 6 1 = (((A 6 2)+(L 6 2))/10) := r.low 6 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ (by simpa only [he] using h127)
    exact hs
  have h365 : H 6 1 ∈ ([0] : List Nat) := by
    have he : H 6 1 = (((A 6 1)+(H 6 0))/10) := r.high 6 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_009 ⟨A 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).1)⟩ ⟨H 6 0,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 0).2.2)⟩ h120
    simpa only [he] using hs
  have h366 : A 6 2 ∈ ([7] : List Nat) := by
    have he : A 7 1 = (((A 6 1)+(L 6 1))%10+((A 6 2)+(H 6 1))%10) := r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_018 ⟨A 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).1)⟩ ⟨L 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).2.1)⟩ ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨H 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).2.2)⟩ h120 h127 h364 h365 (by simpa only [he] using h140)
    exact hs
  have h367 : H 6 2 ∈ ([0] : List Nat) := by
    have he : H 6 2 = (((A 6 2)+(H 6 1))/10) := r.high 6 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_019 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨H 6 1,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 1).2.2)⟩ h366 h365
    simpa only [he] using hs
  have h368 : A 7 2 ∈ ([7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 7 2 = (((A 6 2)+(L 6 2))%10+((A 6 3)+(H 6 2))%10) := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_020 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h366 h367
    simpa only [he] using hs
  have h369 : H 7 1 ∈ ([0] : List Nat) := by
    have he : H 7 1 = (((A 7 1)+(H 7 0))/10) := r.high 7 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_014 ⟨A 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).1)⟩ ⟨H 7 0,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 0).2.2)⟩ h140
    simpa only [he] using hs
  have h370 : H 8 1 ∈ ([1] : List Nat) := by
    have he : H 8 1 = (((A 8 1)+(H 8 0))/10) := r.high 8 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_015 ⟨A 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).1)⟩ ⟨H 8 0,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 0).2.2)⟩ h160
    simpa only [he] using hs
  have h371 : L 8 1 ∈ ([0] : List Nat) := by
    have he : A 9 1 = (((A 8 1)+(L 8 1))%10+((A 8 2)+(H 8 1))%10) := r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_016 ⟨A 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).1)⟩ ⟨L 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.1)⟩ ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨H 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.2)⟩ h160 h370 (by simpa only [he] using h180)
    exact hs
  have h372 : A 8 2 ∈ ([9] : List Nat) := by
    have he : A 9 1 = (((A 8 1)+(L 8 1))%10+((A 8 2)+(H 8 1))%10) := r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_017 ⟨A 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).1)⟩ ⟨L 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.1)⟩ ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨H 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.2)⟩ h160 h370 (by simpa only [he] using h180)
    exact hs
  have h373 : H 8 2 ∈ ([1] : List Nat) := by
    have he : H 8 2 = (((A 8 2)+(H 8 1))/10) := r.high 8 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨H 8 1,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 1).2.2)⟩ h372 h370
    simpa only [he] using hs
  have h374 : H 9 1 ∈ ([0] : List Nat) := by
    have he : H 9 1 = (((A 9 1)+(H 9 0))/10) := r.high 9 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_018 ⟨A 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).1)⟩ ⟨H 9 0,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 0).2.2)⟩ h180
    simpa only [he] using hs
  have h375 : H 10 1 ∈ ([1] : List Nat) := by
    have he : H 10 1 = (((A 10 1)+(H 10 0))/10) := r.high 10 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_019 ⟨A 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).1)⟩ ⟨H 10 0,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 0).2.2)⟩ h200
    simpa only [he] using hs
  have h376 : A 10 2 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 11 1 = (((A 10 1)+(L 10 1))%10+((A 10 2)+(H 10 1))%10) := r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_020 ⟨A 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).1)⟩ ⟨L 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.1)⟩ ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨H 10 1,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 1).2.2)⟩ h200 h375 (by simpa only [he] using h220)
    exact hs
  have h377 : A 11 2 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_002 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h376
    simpa only [he] using hs
  have h378 : H 11 1 ∈ ([0] : List Nat) := by
    have he : H 11 1 = (((A 11 1)+(H 11 0))/10) := r.high 11 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_021 ⟨A 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).1)⟩ ⟨H 11 0,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 0).2.2)⟩ h220
    simpa only [he] using hs
  have h379 : L 11 1 ∈ ([0] : List Nat) := by
    have he : A 12 1 = (((A 11 1)+(L 11 1))%10+((A 11 1)+(H 11 0))%10) := r.odd 11 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_022 ⟨A 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).1)⟩ ⟨L 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.1)⟩ ⟨H 11 0,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 0).2.2)⟩ h220 (by simpa only [he] using h240)
    exact hs
  have h381 : H 12 1 ∈ ([0] : List Nat) := by
    have he : H 12 1 = (((A 12 1)+(H 12 0))/10) := r.high 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_023 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨H 12 0,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 0).2.2)⟩ h240
    simpa only [he] using hs
  have h382 : A 12 2 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_024 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h381 (by simpa only [he] using h260)
    exact hs
  have h383 : A 13 2 ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_078 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h382
    simpa only [he] using hs
  have h384 : H 13 1 ∈ ([1] : List Nat) := by
    have he : H 13 1 = (((A 13 1)+(H 13 0))/10) := r.high 13 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_025 ⟨A 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).1)⟩ ⟨H 13 0,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 0).2.2)⟩ h260
    simpa only [he] using hs
  have h385 : H 14 1 ∈ ([0] : List Nat) := by
    have he : H 14 1 = (((A 14 1)+(H 14 0))/10) := r.high 14 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_018 ⟨A 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).1)⟩ ⟨H 14 0,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 0).2.2)⟩ h280
    simpa only [he] using hs
  have h386 : L 14 1 ∈ ([1] : List Nat) := by
    have he : A 15 1 = (((A 14 1)+(L 14 1))%10+((A 14 2)+(H 14 1))%10) := r.even 14 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_026 ⟨A 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).1)⟩ ⟨L 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.1)⟩ ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨H 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.2)⟩ h280 h385 (by simpa only [he] using h300)
    exact hs
  have h387 : A 14 2 ∈ ([9] : List Nat) := by
    have he : A 15 1 = (((A 14 1)+(L 14 1))%10+((A 14 2)+(H 14 1))%10) := r.even 14 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_027 ⟨A 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).1)⟩ ⟨L 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.1)⟩ ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨H 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.2)⟩ h280 h385 (by simpa only [he] using h300)
    exact hs
  have h388 : H 14 2 ∈ ([0] : List Nat) := by
    have he : H 14 2 = (((A 14 2)+(H 14 1))/10) := r.high 14 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨H 14 1,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 1).2.2)⟩ h387 h385
    simpa only [he] using hs
  have h389 : H 15 1 ∈ ([1] : List Nat) := by
    have he : H 15 1 = (((A 15 1)+(H 15 0))/10) := r.high 15 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_015 ⟨A 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).1)⟩ ⟨H 15 0,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 0).2.2)⟩ h300
    simpa only [he] using hs
  have h390 : H 16 1 ∈ ([1] : List Nat) := by
    have he : H 16 1 = (((A 16 1)+(H 16 0))/10) := r.high 16 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_019 ⟨A 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).1)⟩ ⟨H 16 0,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 0).2.2)⟩ h320
    simpa only [he] using hs
  have h391 : A 16 2 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 17 1 = (((A 16 1)+(L 16 1))%10+((A 16 2)+(H 16 1))%10) := r.even 16 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_028 ⟨A 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).1)⟩ ⟨L 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.1)⟩ ⟨A 16 2,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).1)⟩ ⟨H 16 1,Nat.lt_succ_of_le ((r.bounds 16 (by decide) 1).2.2)⟩ h320 h390 (by simpa only [he] using h340)
    exact hs
  have h393 : A 1 2 ∈ ([9,10,11,12] : List Nat) := by
    have he : L 1 1 = (((A 1 2)+(L 1 2))/10) := r.low 1 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_029 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ h348 (by simpa only [he] using h350)
    exact hs
  have h394 : A 1 2 ∈ ([11,12] : List Nat) := by
    have he : A 2 2 = (((A 1 2)+(L 1 2))%10+((A 1 2)+(H 1 1))%10) := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_030 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h393 h349 (by simpa only [he] using h353)
    exact hs
  have h395 : A 2 2 ∈ ([3,4] : List Nat) := by
    have he : A 2 2 = (((A 1 2)+(L 1 2))%10+((A 1 2)+(H 1 1))%10) := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_031 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h393 h349 (by simpa only [he] using h353)
    simpa only [he] using hs
  have h396 : L 2 1 ∈ ([0] : List Nat) := by
    have he : L 2 1 = (((A 2 2)+(L 2 2))/10) := r.low 2 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_189 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ h395
    simpa only [he] using hs
  have h397 : A 2 2 ∈ ([4] : List Nat) := by
    have he : A 3 1 = (((A 2 1)+(L 2 1))%10+((A 2 2)+(H 2 1))%10) := r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_032 ⟨A 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).1)⟩ ⟨L 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.1)⟩ ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨H 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.2)⟩ h40 h396 h395 h352 (by simpa only [he] using h60)
    exact hs
  have h398 : A 3 2 ∈ ([4,5,6,7,8,9,10,11,12,13,14] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_033 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 (by simpa only [he] using h354)
    simpa only [he] using hs
  have h399 : A 3 2 ∈ ([9,10,11,12,13,14] : List Nat) := by
    have he : L 3 1 = (((A 3 2)+(L 3 2))/10) := r.low 3 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_010 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ h398 (by simpa only [he] using h355)
    exact hs
  have h400 : H 3 1 ∈ ([1] : List Nat) := by
    have he : H 3 1 = (((A 3 1)+(H 3 0))/10) := r.high 3 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).1)⟩ ⟨H 3 0,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 0).2.2)⟩ h60 h356
    simpa only [he] using hs
  have h401 : A 4 2 ∈ ([0] : List Nat) := by
    have he : L 4 1 = (((A 4 2)+(L 4 2))/10) := r.low 4 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_034 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ h359 (by simpa only [he] using h358)
    exact hs
  have h402 : A 3 2 ∈ ([9] : List Nat) := by
    have he : A 4 2 = (((A 3 2)+(L 3 2))%10+((A 3 2)+(H 3 1))%10) := r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_045 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h399 h400 (by simpa only [he] using h401)
    exact hs
  have h403 : L 3 2 ∈ ([1] : List Nat) := by
    have he : A 4 2 = (((A 3 2)+(L 3 2))%10+((A 3 2)+(H 3 1))%10) := r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_046 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨L 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h399 h400 (by simpa only [he] using h401)
    exact hs
  have h404 : A 5 2 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 5 1 = (((A 5 2)+(L 5 2))/10) := r.low 5 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_013 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨L 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.1)⟩ h360 (by simpa only [he] using h362)
    exact hs
  have h405 : A 5 2 ∈ ([3] : List Nat) := by
    have he : A 6 2 = (((A 5 2)+(L 5 2))%10+((A 5 2)+(H 5 1))%10) := r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_047 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨L 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.1)⟩ ⟨H 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.2)⟩ h404 h361 (by simpa only [he] using h366)
    exact hs
  have h406 : L 5 2 ∈ ([1] : List Nat) := by
    have he : A 6 2 = (((A 5 2)+(L 5 2))%10+((A 5 2)+(H 5 1))%10) := r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_048 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨L 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.1)⟩ ⟨H 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.2)⟩ h404 h361 (by simpa only [he] using h366)
    exact hs
  have h407 : L 8 2 ∈ ([0] : List Nat) := by
    have he : L 8 1 = (((A 8 2)+(L 8 2))/10) := r.low 8 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ h372 (by simpa only [he] using h371)
    exact hs
  have h408 : A 7 2 ∈ ([9,14] : List Nat) := by
    have he : A 8 2 = (((A 7 2)+(L 7 2))%10+((A 7 2)+(H 7 1))%10) := r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_035 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨L 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.1)⟩ ⟨H 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).2.2)⟩ h368 h369 (by simpa only [he] using h372)
    exact hs
  have h409 : L 7 2 ∈ ([1] : List Nat) := by
    have he : A 8 2 = (((A 7 2)+(L 7 2))%10+((A 7 2)+(H 7 1))%10) := r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_036 ⟨A 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).1)⟩ ⟨L 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.1)⟩ ⟨H 7 1,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 1).2.2)⟩ h368 h369 (by simpa only [he] using h372)
    exact hs
  have h410 : A 9 2 ∈ ([0,1,5,6,10,11,15,16] : List Nat) := by
    have he : A 10 2 = (((A 9 2)+(L 9 2))%10+((A 9 2)+(H 9 1))%10) := r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_037 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨L 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h374 (by simpa only [he] using h376)
    exact hs
  have h411 : A 11 2 ∈ ([1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 11 1 = (((A 11 2)+(L 11 2))/10) := r.low 11 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_038 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ h377 (by simpa only [he] using h379)
    exact hs
  have h412 : A 11 2 ∈ ([1,2,6,7] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_039 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h411 h378 (by simpa only [he] using h382)
    exact hs
  have h413 : L 14 2 ∈ ([1] : List Nat) := by
    have he : L 14 1 = (((A 14 2)+(L 14 2))/10) := r.low 14 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ h387 (by simpa only [he] using h386)
    exact hs
  have h414 : A 13 2 ∈ ([4,9,14] : List Nat) := by
    have he : A 14 2 = (((A 13 2)+(L 13 2))%10+((A 13 2)+(H 13 1))%10) := r.odd 13 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_040 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨L 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h383 h384 (by simpa only [he] using h387)
    exact hs
  have h415 : L 13 2 ∈ ([0] : List Nat) := by
    have he : A 14 2 = (((A 13 2)+(L 13 2))%10+((A 13 2)+(H 13 1))%10) := r.odd 13 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_041 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨L 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h383 h384 (by simpa only [he] using h387)
    exact hs
  have h416 : A 15 2 ∈ ([1,6,11,16] : List Nat) := by
    have he : A 16 2 = (((A 15 2)+(L 15 2))%10+((A 15 2)+(H 15 1))%10) := r.odd 15 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_042 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨L 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).2.1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h389 (by simpa only [he] using h391)
    exact hs
  have h417 : A 0 3 ∈ ([7,8,9,17,18] : List Nat) := by
    have he : A 1 2 = (((A 0 2)+(L 0 2))%10+((A 0 3)+(H 0 2))%10) := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_043 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h347 (by simpa only [he] using h394)
    exact hs
  have h418 : H 1 2 ∈ ([1] : List Nat) := by
    have he : H 1 2 = (((A 1 2)+(H 1 1))/10) := r.high 1 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_044 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h394 h349
    simpa only [he] using hs
  have h419 : A 1 2 ∈ ([12] : List Nat) := by
    have he : A 2 2 = (((A 1 2)+(L 1 2))%10+((A 1 2)+(H 1 1))%10) := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_045 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h394 h349 (by simpa only [he] using h397)
    exact hs
  have h420 : L 1 2 ∈ ([0] : List Nat) := by
    have he : A 2 2 = (((A 1 2)+(L 1 2))%10+((A 1 2)+(H 1 1))%10) := r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_046 ⟨A 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).1)⟩ ⟨L 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.1)⟩ ⟨H 1 1,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 1).2.2)⟩ h394 h349 (by simpa only [he] using h397)
    exact hs
  have h421 : H 2 2 ∈ ([0] : List Nat) := by
    have he : H 2 2 = (((A 2 2)+(H 2 1))/10) := r.high 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_008 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨H 2 1,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 1).2.2)⟩ h397 h352
    simpa only [he] using hs
  have h422 : A 2 3 ∈ ([4,5,14,15] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_047 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h421 (by simpa only [he] using h402)
    exact hs
  have h423 : H 3 2 ∈ ([1] : List Nat) := by
    have he : H 3 2 = (((A 3 2)+(H 3 1))/10) := r.high 3 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).1)⟩ ⟨H 3 1,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 1).2.2)⟩ h402 h400
    simpa only [he] using hs
  have h424 : H 4 2 ∈ ([0] : List Nat) := by
    have he : H 4 2 = (((A 4 2)+(H 4 1))/10) := r.high 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_015 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨H 4 1,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 1).2.2)⟩ h401 h357
    simpa only [he] using hs
  have h425 : A 3 3 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 2 = (((A 3 3)+(L 3 3))/10) := r.low 3 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ (by simpa only [he] using h403)
    exact hs
  have h426 : A 4 3 ∈ ([2,3,12,13] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_071 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h401 h424 (by simpa only [he] using h405)
    exact hs
  have h427 : H 5 2 ∈ ([0] : List Nat) := by
    have he : H 5 2 = (((A 5 2)+(H 5 1))/10) := r.high 5 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).1)⟩ ⟨H 5 1,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 1).2.2)⟩ h405 h361
    simpa only [he] using hs
  have h428 : A 5 3 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 5 2 = (((A 5 3)+(L 5 3))/10) := r.low 5 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ (by simpa only [he] using h406)
    exact hs
  have h429 : A 8 3 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 8 2 = (((A 8 3)+(L 8 3))/10) := r.low 8 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ (by simpa only [he] using h407)
    exact hs
  have h430 : A 8 3 ∈ ([0,1,5,6] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_048 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h429 h373 (by simpa only [he] using h410)
    exact hs
  have h431 : A 9 2 ∈ ([10,11,15,16] : List Nat) := by
    have he : A 9 2 = (((A 8 2)+(L 8 2))%10+((A 8 3)+(H 8 2))%10) := r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_049 ⟨A 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).1)⟩ ⟨L 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.1)⟩ ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h372 h407 h429 h373 (by simpa only [he] using h410)
    simpa only [he] using hs
  have h432 : A 6 3 ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
    have he : A 7 2 = (((A 6 2)+(L 6 2))%10+((A 6 3)+(H 6 2))%10) := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_050 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h366 h367 (by simpa only [he] using h408)
    exact hs
  have h434 : A 7 3 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 7 2 = (((A 7 3)+(L 7 3))/10) := r.low 7 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ (by simpa only [he] using h409)
    exact hs
  have h436 : H 9 2 ∈ ([1] : List Nat) := by
    have he : H 9 2 = (((A 9 2)+(H 9 1))/10) := r.high 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_051 ⟨A 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).1)⟩ ⟨H 9 1,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 1).2.2)⟩ h431 h374
    simpa only [he] using hs
  have h437 : A 10 3 ∈ ([0,1,2,3,4,5,6,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_052 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h376 (by simpa only [he] using h412)
    exact hs
  have h438 : H 11 2 ∈ ([0] : List Nat) := by
    have he : H 11 2 = (((A 11 2)+(H 11 1))/10) := r.high 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_053 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h412 h378
    simpa only [he] using hs
  have h439 : A 14 3 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 14 2 = (((A 14 3)+(L 14 3))/10) := r.low 14 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ (by simpa only [he] using h413)
    exact hs
  have h440 : A 14 3 ∈ ([11,16] : List Nat) := by
    have he : A 15 2 = (((A 14 2)+(L 14 2))%10+((A 14 3)+(H 14 2))%10) := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_054 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h387 h413 h439 h388 (by simpa only [he] using h416)
    exact hs
  have h441 : A 15 2 ∈ ([1,6] : List Nat) := by
    have he : A 15 2 = (((A 14 2)+(L 14 2))%10+((A 14 3)+(H 14 2))%10) := r.even 14 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_055 ⟨A 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).1)⟩ ⟨L 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.1)⟩ ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h387 h413 h439 h388 (by simpa only [he] using h416)
    simpa only [he] using hs
  have h442 : A 12 3 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_056 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h382 (by simpa only [he] using h414)
    exact hs
  have h443 : A 13 3 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 13 2 = (((A 13 3)+(L 13 3))/10) := r.low 13 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ (by simpa only [he] using h415)
    exact hs
  have h445 : H 15 2 ∈ ([0] : List Nat) := by
    have he : H 15 2 = (((A 15 2)+(H 15 1))/10) := r.high 15 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_126 ⟨A 15 2,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 2).1)⟩ ⟨H 15 1,Nat.lt_succ_of_le ((r.bounds 15 (by decide) 1).2.2)⟩ h441 h389
    simpa only [he] using hs
  have h446 : A 0 2 ∈ ([2,12] : List Nat) := by
    have he : A 1 2 = (((A 0 2)+(L 0 2))%10+((A 0 3)+(H 0 2))%10) := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_057 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h347 h417 (by simpa only [he] using h419)
    exact hs
  have h447 : L 0 2 ∈ ([1] : List Nat) := by
    have he : A 1 2 = (((A 0 2)+(L 0 2))%10+((A 0 3)+(H 0 2))%10) := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_058 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h347 h417 (by simpa only [he] using h419)
    exact hs
  have h448 : A 0 3 ∈ ([8,9,18] : List Nat) := by
    have he : A 1 2 = (((A 0 2)+(L 0 2))%10+((A 0 3)+(H 0 2))%10) := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_059 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h347 h417 (by simpa only [he] using h419)
    exact hs
  have h449 : A 1 3 ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_060 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h418 (by simpa only [he] using h422)
    exact hs
  have h450 : A 1 3 ∈ ([1,2,6,7] : List Nat) := by
    have he : L 1 2 = (((A 1 3)+(L 1 3))/10) := r.low 1 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_061 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ h449 (by simpa only [he] using h420)
    exact hs
  have h451 : A 2 4 ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_062 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h422 (by simpa only [he] using h425)
    exact hs
  have h452 : A 3 3 ∈ ([9,10,11,12,13,14,15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_063 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h422 (by simpa only [he] using h425)
    simpa only [he] using hs
  have h453 : H 3 3 ∈ ([1] : List Nat) := by
    have he : H 3 3 = (((A 3 3)+(H 3 2))/10) := r.high 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_088 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h452 h423
    simpa only [he] using hs
  have h454 : A 3 3 ∈ ([10,11,15] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_089 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h452 h423 (by simpa only [he] using h426)
    exact hs
  have h455 : A 4 3 ∈ ([2,3,12] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_090 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h452 h423 (by simpa only [he] using h426)
    simpa only [he] using hs
  have h456 : A 4 4 ∈ ([4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_091 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 (by simpa only [he] using h428)
    exact hs
  have h457 : A 5 3 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_092 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 (by simpa only [he] using h428)
    simpa only [he] using hs
  have h458 : A 5 3 ∈ ([10,11,13] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_093 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h457 h427 (by simpa only [he] using h432)
    exact hs
  have h459 : A 6 3 ∈ ([1,2,6,7] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_094 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h457 h427 (by simpa only [he] using h432)
    simpa only [he] using hs
  have h460 : A 7 3 ∈ ([9,10,12,13] : List Nat) := by
    have he : A 8 3 = (((A 7 3)+(L 7 3))%10+((A 7 3)+(H 7 2))%10) := r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_064 ⟨A 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).1)⟩ ⟨L 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.1)⟩ ⟨H 7 2,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 2).2.2)⟩ h434 (by simpa only [he] using h430)
    exact hs
  have h461 : H 8 3 ∈ ([0] : List Nat) := by
    have he : H 8 3 = (((A 8 3)+(H 8 2))/10) := r.high 8 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_065 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨H 8 2,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 2).2.2)⟩ h430 h373
    simpa only [he] using hs
  have h462 : A 9 3 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_066 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h430 h461
    simpa only [he] using hs
  have h463 : L 6 2 ∈ ([0] : List Nat) := by
    have he : L 6 2 = (((A 6 3)+(L 6 3))/10) := r.low 6 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_095 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ h459
    simpa only [he] using hs
  have h464 : A 6 3 ∈ ([2,7] : List Nat) := by
    have he : A 7 2 = (((A 6 2)+(L 6 2))%10+((A 6 3)+(H 6 2))%10) := r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_096 ⟨A 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).1)⟩ ⟨L 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.1)⟩ ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h366 h463 h459 h367 (by simpa only [he] using h408)
    exact hs
  have h465 : H 6 3 ∈ ([0] : List Nat) := by
    have he : H 6 3 = (((A 6 3)+(H 6 2))/10) := r.high 6 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_121 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨H 6 2,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 2).2.2)⟩ h464 h367
    simpa only [he] using hs
  have h466 : A 6 4 ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_067 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h464 h465 (by simpa only [he] using h460)
    exact hs
  have h469 : A 9 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_068 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h462 h436 (by simpa only [he] using h437)
    exact hs
  have h470 : A 13 3 ∈ ([5,7,8] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_069 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h443 (by simpa only [he] using h440)
    exact hs
  have h471 : H 14 3 ∈ ([1] : List Nat) := by
    have he : H 14 3 = (((A 14 3)+(H 14 2))/10) := r.high 14 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_070 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨H 14 2,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 2).2.2)⟩ h440 h388
    simpa only [he] using hs
  have h472 : A 15 3 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 15 3 = (((A 14 3)+(L 14 3))%10+((A 14 4)+(H 14 3))%10) := r.even 14 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_071 ⟨A 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).1)⟩ ⟨L 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.1)⟩ ⟨A 14 4,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 4).1)⟩ ⟨H 14 3,Nat.lt_succ_of_le ((r.bounds 14 (by decide) 3).2.2)⟩ h440 h471
    simpa only [he] using hs
  have h473 : H 13 3 ∈ ([0] : List Nat) := by
    have he : H 13 3 = (((A 13 3)+(H 13 2))/10) := r.high 13 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_072 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h470
    simpa only [he] using hs
  have h475 : L 0 1 ∈ ([0] : List Nat) := by
    have he : A 1 1 = (((A 0 1)+(L 0 1))%10+((A 0 2)+(H 0 1))%10) := r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_073 ⟨A 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).1)⟩ ⟨L 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.1)⟩ ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨H 0 1,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 1).2.2)⟩ h0 h446 h346 (by simpa only [he] using h20)
    exact hs
  have h476 : A 0 3 ∈ ([9,18] : List Nat) := by
    have he : L 0 2 = (((A 0 3)+(L 0 3))/10) := r.low 0 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_074 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ h448 (by simpa only [he] using h447)
    exact hs
  have h477 : A 0 3 ∈ ([9] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_075 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h476 (by simpa only [he] using h450)
    exact hs
  have h478 : L 0 3 ∈ ([1] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_076 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h476 (by simpa only [he] using h450)
    exact hs
  have h479 : A 0 4 ∈ ([0,1,2,5,6,7,10,11,12,15,16,17] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_077 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h476 (by simpa only [he] using h450)
    exact hs
  have h480 : H 1 3 ∈ ([0] : List Nat) := by
    have he : H 1 3 = (((A 1 3)+(H 1 2))/10) := r.high 1 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_114 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418
    simpa only [he] using hs
  have h481 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_078 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h480 (by simpa only [he] using h451)
    exact hs
  have h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_116 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h422 h451 (by simpa only [he] using h454)
    exact hs
  have h483 : A 3 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_117 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h453 (by simpa only [he] using h456)
    exact hs
  have h484 : A 4 4 ∈ ([5,6,7,8,9,15,16,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_118 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h456 (by simpa only [he] using h458)
    exact hs
  have h485 : H 5 3 ∈ ([1] : List Nat) := by
    have he : H 5 3 = (((A 5 3)+(H 5 2))/10) := r.high 5 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_119 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h458 h427
    simpa only [he] using hs
  have h486 : A 5 3 ∈ ([11,13] : List Nat) := by
    have he : A 6 3 = (((A 5 3)+(L 5 3))%10+((A 5 3)+(H 5 2))%10) := r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_120 ⟨A 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).1)⟩ ⟨L 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.1)⟩ ⟨H 5 2,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 2).2.2)⟩ h458 h427 (by simpa only [he] using h464)
    exact hs
  have h487 : A 0 2 ∈ ([2] : List Nat) := by
    have he : L 0 1 = (((A 0 2)+(L 0 2))/10) := r.low 0 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_079 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ h446 h447 (by simpa only [he] using h475)
    exact hs
  have h488 : H 0 2 ∈ ([0] : List Nat) := by
    have he : A 1 2 = (((A 0 2)+(L 0 2))%10+((A 0 3)+(H 0 2))%10) := r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_080 ⟨A 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).1)⟩ ⟨L 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.1)⟩ ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h487 h447 h477 (by simpa only [he] using h419)
    exact hs
  have h489 : H 0 3 ∈ ([0] : List Nat) := by
    have he : H 0 3 = (((A 0 3)+(H 0 2))/10) := r.high 0 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨H 0 2,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 2).2.2)⟩ h477 h488
    simpa only [he] using hs
  have h490 : A 0 4 ∈ ([1,2,6,7,11,12,16,17] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_081 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h477 h478 h479 h489 (by simpa only [he] using h450)
    exact hs
  have h491 : A 0 4 ∈ ([11,12,16,17] : List Nat) := by
    have he : L 0 3 = (((A 0 4)+(L 0 4))/10) := r.low 0 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_082 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ h490 (by simpa only [he] using h478)
    exact hs
  have h492 : H 0 4 ∈ ([1] : List Nat) := by
    have he : H 0 4 = (((A 0 4)+(H 0 3))/10) := r.high 0 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_112 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h491 h489
    simpa only [he] using hs
  have h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_083 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h491 h492 (by simpa only [he] using h481)
    simpa only [he] using hs
  have h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_131 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h483 h453 (by simpa only [he] using h484)
    exact hs
  have h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_132 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h484 (by simpa only [he] using h486)
    exact hs
  have cases0 : A 6 3=2 ∨ A 6 3=7 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h464
  rcases cases0 with hc0_0 | hc0_1
  ·
    have h496 : A 6 3 ∈ ([2] : List Nat) := by simpa using hc0_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_001 A L H r h48 h49 h88 h200 h208 h220 h228 h240 h260 h320 h328 h340 h366 h367 h369 h372 h373 h374 h375 h376 h378 h381 h382 h384 h387 h388 h389 h390 h391 h397 h401 h402 h405 h407 h408 h412 h413 h414 h418 h421 h422 h423 h424 h427 h430 h431 h436 h437 h438 h440 h441 h442 h445 h450 h453 h454 h455 h460 h461 h463 h465 h466 h469 h470 h471 h472 h473 h477 h478 h480 h482 h485 h486 h489 h491 h492 h493 h494 h495 h496
  ·
    have h4357 : A 6 3 ∈ ([7] : List Nat) := by simpa using hc0_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_202 A L H r h424 h427 h455 h460 h465 h466 h485 h486 h495 h4357

#print axioms node_199
#print axioms node_191
#print axioms node_200
#print axioms node_190
#print axioms node_188
#print axioms node_038
#print axioms node_201
#print axioms node_037
#print axioms node_001
#print axioms node_202
#print axioms node_000
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
