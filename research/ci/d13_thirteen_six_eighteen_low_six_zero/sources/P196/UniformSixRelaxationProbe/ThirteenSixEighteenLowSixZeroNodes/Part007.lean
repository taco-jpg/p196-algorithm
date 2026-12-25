import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part006

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_133 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h2954 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h2955 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h2956 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h2958 : H 4 5 ∈ ([1] : List Nat))
    (h2965 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h2966 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h2956 h1401 (by simpa only [he] using h2965)
    exact hs
  have h2967 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h2956 h1401 (by simpa only [he] using h2965)
    exact hs
  have h2968 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h2965 h1408 (by simpa only [he] using h1363)
    exact hs
  have h2969 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h2965 h2958 (by simpa only [he] using h1543)
    exact hs
  have h2970 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h2954 h2955 (by simpa only [he] using h2966)
    exact hs
  have h2971 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h2966 h2967 (by simpa only [he] using h1411)
    exact hs
  have h2972 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h2967)
    exact hs
  have h2973 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h2965 (by simpa only [he] using h2968)
    exact hs
  have h2974 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h2969 (by simpa only [he] using h2973)
    exact hs
  have h2975 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h2965 h2973 h2974 h2958 (by simpa only [he] using h1543)
    exact hs
  have h2976 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h2954 h2970 (by simpa only [he] using h2971)
    exact hs
  have h2978 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h2976 (by simpa only [he] using h2972)
    simpa only [he] using hs
  have h2979 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h2978 h1413 (by simpa only [he] using h2975)
    exact hs
  have h2980 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h2978 h1413 (by simpa only [he] using h2975)
    exact hs
  have h2986 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h2979 h2980 (by simpa only [he] using h2967)
    exact hs
  exact h2986

theorem node_134 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h2987 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h2990 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h2987
    simpa only [he] using hs
  have h2991 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h2990 h2987 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h2991

theorem node_132 (A L H : Nat → Nat → Nat)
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
    (h2950 : L 2 3 ∈ ([0] : List Nat)) : False := by
  have h2951 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h2950)
    exact hs
  have h2952 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h2950 h2951 h1378 (by simpa only [he] using h1393)
    exact hs
  have h2953 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h2952 h1378
    simpa only [he] using hs
  have h2954 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h2952 h1399 h2953 (by simpa only [he] using h1400)
    exact hs
  have h2955 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h2954 (by simpa only [he] using h1412)
    exact hs
  have h2956 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h2954 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h2957 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h2956 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h2958 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h2957 h1408
    simpa only [he] using hs
  have cases132 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h2957
  rcases cases132 with hc132_0 | hc132_1
  ·
    have h2965 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc132_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_133 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h2954 h2955 h2956 h2958 h2965
  ·
    have h2987 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc132_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_134 A L H r h1363 h1407 h1408 h2987

theorem node_136 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h2998 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h3000 : H 4 5 ∈ ([1] : List Nat))
    (h3011 : A 2 5 ∈ ([2] : List Nat))
    (h3012 : H 2 5 ∈ ([0] : List Nat))
    (h3023 : L 2 5 ∈ ([1] : List Nat))
    (h3024 : A 2 6 ∈ ([11,12,16] : List Nat))
    (h3025 : H 2 6 ∈ ([1] : List Nat))
    (h3027 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h3030 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h3031 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h2998 h1401 (by simpa only [he] using h3030)
    exact hs
  have h3032 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h2998 h1401 (by simpa only [he] using h3030)
    exact hs
  have h3033 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3030 h1408 (by simpa only [he] using h1363)
    exact hs
  have h3034 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3030 h3000 (by simpa only [he] using h1543)
    exact hs
  have h3035 : A 2 6 ∈ ([11,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3011 h3023 h3024 h3012 (by simpa only [he] using h3031)
    exact hs
  have h3036 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3031 h3032 (by simpa only [he] using h1411)
    exact hs
  have h3037 : A 3 6 ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3027 (by simpa only [he] using h3032)
    exact hs
  have h3038 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3030 (by simpa only [he] using h3033)
    exact hs
  have h3039 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3037 h1413 (by simpa only [he] using h3034)
    simpa only [he] using hs
  have h3040 : A 4 6 ∈ ([9,10,11,12,13,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h3039 (by simpa only [he] using h3038)
    exact hs
  have h3041 : A 4 6 ∈ ([10,11,12,13,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3030 h3038 h3040 h3000 (by simpa only [he] using h1543)
    exact hs
  have h3043 : A 2 6 ∈ ([11] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3011 h3023 h3035 h3012 (by simpa only [he] using h3036)
    exact hs
  have h3045 : A 3 6 ∈ ([9,10,11] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3043 h3025 (by simpa only [he] using h3037)
    simpa only [he] using hs
  have h3046 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3045 h1413 (by simpa only [he] using h3041)
    exact hs
  have h3047 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3045 h1413 (by simpa only [he] using h3041)
    exact hs
  have h3057 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3046 h3047 (by simpa only [he] using h3032)
    exact hs
  exact h3057

theorem node_137 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h3058 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h3061 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3058
    simpa only [he] using hs
  have h3062 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3061 h3058 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h3062

theorem node_135 (A L H : Nat → Nat → Nat)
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
    (h2992 : L 2 3 ∈ ([1] : List Nat)) : False := by
  have h2993 : A 2 4 ∈ ([15,16] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h2992)
    exact hs
  have h2994 : A 2 4 ∈ ([15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h2992 h2993 h1378 (by simpa only [he] using h1393)
    exact hs
  have h2995 : H 2 4 ∈ ([1] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h2994 h1378
    simpa only [he] using hs
  have h2996 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h2994 h1399 h2995 (by simpa only [he] using h1400)
    exact hs
  have h2997 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h2996 (by simpa only [he] using h1412)
    exact hs
  have h2998 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h2996 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h2999 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h2998 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h3000 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h2999 h1408
    simpa only [he] using hs
  have h3001 : A 1 4 ∈ ([7] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h2994)
    exact hs
  have h3002 : L 1 4 ∈ ([1] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h2994)
    exact hs
  have h3003 : A 0 5 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1383 h1410 h492 (by simpa only [he] using h3001)
    exact hs
  have h3004 : A 1 5 ∈ ([10,11,15,16] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h1405 (by simpa only [he] using h3002)
    exact hs
  have h3005 : A 0 6 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3003 (by simpa only [he] using h3004)
    exact hs
  have h3006 : A 1 5 ∈ ([10,11] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3003 (by simpa only [he] using h3004)
    simpa only [he] using hs
  have h3007 : H 1 5 ∈ ([1] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3006 h1386
    simpa only [he] using hs
  have h3008 : A 2 5 ∈ ([1,2] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3006 h1386 (by simpa only [he] using h2996)
    simpa only [he] using hs
  have h3009 : A 1 6 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h3005
    simpa only [he] using hs
  have h3010 : L 2 4 ∈ ([0] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h3008
    simpa only [he] using hs
  have h3011 : A 2 5 ∈ ([2] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h2994 h3010 h3008 h2995 (by simpa only [he] using h1400)
    exact hs
  have h3012 : H 2 5 ∈ ([0] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3011 h2995
    simpa only [he] using hs
  have h3013 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3011 h2997 h3012 (by simpa only [he] using h2998)
    exact hs
  have h3015 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3006 h1386 (by simpa only [he] using h3011)
    exact hs
  have h3016 : A 1 6 ∈ ([5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3009 h3007 (by simpa only [he] using h3013)
    exact hs
  have h3017 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3013
    simpa only [he] using hs
  have h3019 : A 1 6 ∈ ([5,6,7,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h3016 (by simpa only [he] using h3015)
    exact hs
  have h3022 : A 2 6 ∈ ([11,12,13,16,17] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3019 h3007 (by simpa only [he] using h3013)
    simpa only [he] using hs
  have h3023 : L 2 5 ∈ ([1] : List Nat) := by
    have he : L 2 5 = (((A 2 6)+(L 2 6))/10) := r.low 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ h3022
    simpa only [he] using hs
  have h3024 : A 2 6 ∈ ([11,12,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3011 h3023 h3022 h3012 (by simpa only [he] using h2998)
    exact hs
  have h3025 : H 2 6 ∈ ([1] : List Nat) := by
    have he : H 2 6 = (((A 2 6)+(H 2 5))/10) := r.high 2 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3024 h3012
    simpa only [he] using hs
  have h3027 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3024 h3025 (by simpa only [he] using h3017)
    simpa only [he] using hs
  have cases135 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h2999
  rcases cases135 with hc135_0 | hc135_1
  ·
    have h3030 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc135_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_136 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h2998 h3000 h3011 h3012 h3023 h3024 h3025 h3027 h3030
  ·
    have h3058 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc135_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_137 A L H r h1363 h1407 h1408 h3058

theorem node_131 (A L H : Nat → Nat → Nat)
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
  have cases131 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases131 with hc131_0 | hc131_1
  ·
    have h2950 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc131_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_132 A L H r h1363 h1377 h1378 h1393 h1397 h1399 h1400 h1401 h1407 h1408 h1409 h1411 h1412 h1413 h1543 h2950
  ·
    have h2992 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc131_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_135 A L H r h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h2992

theorem node_140 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h3070 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h3071 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h3072 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h3074 : H 4 5 ∈ ([1] : List Nat))
    (h3081 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h3082 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3072 h1401 (by simpa only [he] using h3081)
    exact hs
  have h3083 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3072 h1401 (by simpa only [he] using h3081)
    exact hs
  have h3084 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3081 h1408 (by simpa only [he] using h1363)
    exact hs
  have h3085 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3081 h3074 (by simpa only [he] using h1543)
    exact hs
  have h3086 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3070 h3071 (by simpa only [he] using h3082)
    exact hs
  have h3087 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3082 h3083 (by simpa only [he] using h1411)
    exact hs
  have h3088 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h3083)
    exact hs
  have h3089 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3081 (by simpa only [he] using h3084)
    exact hs
  have h3090 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h3085 (by simpa only [he] using h3089)
    exact hs
  have h3091 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3081 h3089 h3090 h3074 (by simpa only [he] using h1543)
    exact hs
  have h3092 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3070 h3086 (by simpa only [he] using h3087)
    exact hs
  have h3094 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3092 (by simpa only [he] using h3088)
    simpa only [he] using hs
  have h3095 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3094 h1413 (by simpa only [he] using h3091)
    exact hs
  have h3096 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3094 h1413 (by simpa only [he] using h3091)
    exact hs
  have h3102 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3095 h3096 (by simpa only [he] using h3083)
    exact hs
  exact h3102

theorem node_141 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h3103 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h3106 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3103
    simpa only [he] using hs
  have h3107 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3106 h3103 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h3107

theorem node_139 (A L H : Nat → Nat → Nat)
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
    (h3066 : L 2 3 ∈ ([0] : List Nat)) : False := by
  have h3067 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h3066)
    exact hs
  have h3068 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h3066 h3067 h1378 (by simpa only [he] using h1393)
    exact hs
  have h3069 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3068 h1378
    simpa only [he] using hs
  have h3070 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3068 h1399 h3069 (by simpa only [he] using h1400)
    exact hs
  have h3071 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3070 (by simpa only [he] using h1412)
    exact hs
  have h3072 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3070 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h3073 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3072 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h3074 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h3073 h1408
    simpa only [he] using hs
  have cases139 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h3073
  rcases cases139 with hc139_0 | hc139_1
  ·
    have h3081 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc139_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_140 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h3070 h3071 h3072 h3074 h3081
  ·
    have h3103 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc139_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_141 A L H r h1363 h1407 h1408 h3103

theorem node_143 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h3114 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h3116 : H 4 5 ∈ ([1] : List Nat))
    (h3127 : A 2 5 ∈ ([2] : List Nat))
    (h3128 : H 2 5 ∈ ([0] : List Nat))
    (h3139 : L 2 5 ∈ ([1] : List Nat))
    (h3140 : A 2 6 ∈ ([11,12,16] : List Nat))
    (h3141 : H 2 6 ∈ ([1] : List Nat))
    (h3143 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h3146 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h3147 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3114 h1401 (by simpa only [he] using h3146)
    exact hs
  have h3148 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3114 h1401 (by simpa only [he] using h3146)
    exact hs
  have h3149 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3146 h1408 (by simpa only [he] using h1363)
    exact hs
  have h3150 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3146 h3116 (by simpa only [he] using h1543)
    exact hs
  have h3151 : A 2 6 ∈ ([11,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3127 h3139 h3140 h3128 (by simpa only [he] using h3147)
    exact hs
  have h3152 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3147 h3148 (by simpa only [he] using h1411)
    exact hs
  have h3153 : A 3 6 ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3143 (by simpa only [he] using h3148)
    exact hs
  have h3154 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3146 (by simpa only [he] using h3149)
    exact hs
  have h3155 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3153 h1413 (by simpa only [he] using h3150)
    simpa only [he] using hs
  have h3156 : A 4 6 ∈ ([9,10,11,12,13,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h3155 (by simpa only [he] using h3154)
    exact hs
  have h3157 : A 4 6 ∈ ([10,11,12,13,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3146 h3154 h3156 h3116 (by simpa only [he] using h1543)
    exact hs
  have h3159 : A 2 6 ∈ ([11] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3127 h3139 h3151 h3128 (by simpa only [he] using h3152)
    exact hs
  have h3161 : A 3 6 ∈ ([9,10,11] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3159 h3141 (by simpa only [he] using h3153)
    simpa only [he] using hs
  have h3162 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3161 h1413 (by simpa only [he] using h3157)
    exact hs
  have h3163 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3161 h1413 (by simpa only [he] using h3157)
    exact hs
  have h3173 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3162 h3163 (by simpa only [he] using h3148)
    exact hs
  exact h3173

theorem node_144 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h3174 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h3177 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3174
    simpa only [he] using hs
  have h3178 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3177 h3174 h1408 (by simpa only [he] using h1363)
    exact hs
  exact h3178

theorem node_142 (A L H : Nat → Nat → Nat)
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
    (h3108 : L 2 3 ∈ ([1] : List Nat)) : False := by
  have h3109 : A 2 4 ∈ ([15,16] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h1397 (by simpa only [he] using h3108)
    exact hs
  have h3110 : A 2 4 ∈ ([15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h3108 h3109 h1378 (by simpa only [he] using h1393)
    exact hs
  have h3111 : H 2 4 ∈ ([1] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3110 h1378
    simpa only [he] using hs
  have h3112 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3110 h1399 h3111 (by simpa only [he] using h1400)
    exact hs
  have h3113 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3112 (by simpa only [he] using h1412)
    exact hs
  have h3114 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3112 (by simpa only [he] using h1412)
    simpa only [he] using hs
  have h3115 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3114 h1401 (by simpa only [he] using h1409)
    simpa only [he] using hs
  have h3116 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h3115 h1408
    simpa only [he] using hs
  have h3117 : A 1 4 ∈ ([7] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h3110)
    exact hs
  have h3118 : L 1 4 ∈ ([1] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1404 h480 (by simpa only [he] using h3110)
    exact hs
  have h3119 : A 0 5 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1383 h1410 h492 (by simpa only [he] using h3117)
    exact hs
  have h3120 : A 1 5 ∈ ([10,11,15,16] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h1405 (by simpa only [he] using h3118)
    exact hs
  have h3121 : A 0 6 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3119 (by simpa only [he] using h3120)
    exact hs
  have h3122 : A 1 5 ∈ ([10,11] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3119 (by simpa only [he] using h3120)
    simpa only [he] using hs
  have h3123 : H 1 5 ∈ ([1] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3122 h1386
    simpa only [he] using hs
  have h3124 : A 2 5 ∈ ([1,2] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3122 h1386 (by simpa only [he] using h3112)
    simpa only [he] using hs
  have h3125 : A 1 6 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h3121
    simpa only [he] using hs
  have h3126 : L 2 4 ∈ ([0] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h3124
    simpa only [he] using hs
  have h3127 : A 2 5 ∈ ([2] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3110 h3126 h3124 h3111 (by simpa only [he] using h1400)
    exact hs
  have h3128 : H 2 5 ∈ ([0] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3127 h3111
    simpa only [he] using hs
  have h3129 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3127 h3113 h3128 (by simpa only [he] using h3114)
    exact hs
  have h3131 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3122 h1386 (by simpa only [he] using h3127)
    exact hs
  have h3132 : A 1 6 ∈ ([5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3125 h3123 (by simpa only [he] using h3129)
    exact hs
  have h3133 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3129
    simpa only [he] using hs
  have h3135 : A 1 6 ∈ ([5,6,7,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h3132 (by simpa only [he] using h3131)
    exact hs
  have h3138 : A 2 6 ∈ ([11,12,13,16,17] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3135 h3123 (by simpa only [he] using h3129)
    simpa only [he] using hs
  have h3139 : L 2 5 ∈ ([1] : List Nat) := by
    have he : L 2 5 = (((A 2 6)+(L 2 6))/10) := r.low 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ h3138
    simpa only [he] using hs
  have h3140 : A 2 6 ∈ ([11,12,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3127 h3139 h3138 h3128 (by simpa only [he] using h3114)
    exact hs
  have h3141 : H 2 6 ∈ ([1] : List Nat) := by
    have he : H 2 6 = (((A 2 6)+(H 2 5))/10) := r.high 2 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3140 h3128
    simpa only [he] using hs
  have h3143 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3140 h3141 (by simpa only [he] using h3133)
    simpa only [he] using hs
  have cases142 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h3115
  rcases cases142 with hc142_0 | hc142_1
  ·
    have h3146 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc142_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_143 A L H r h1363 h1401 h1407 h1408 h1411 h1413 h1543 h3114 h3116 h3127 h3128 h3139 h3140 h3141 h3143 h3146
  ·
    have h3174 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc142_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_144 A L H r h1363 h1407 h1408 h3174

theorem node_138 (A L H : Nat → Nat → Nat)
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
  have cases138 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases138 with hc138_0 | hc138_1
  ·
    have h3066 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc138_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_139 A L H r h1363 h1377 h1378 h1393 h1397 h1399 h1400 h1401 h1407 h1408 h1409 h1411 h1412 h1413 h1543 h3066
  ·
    have h3108 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc138_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_142 A L H r h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543 h3108

theorem node_130 (A L H : Nat → Nat → Nat)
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
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h2916 : A 13 6 ∈ ([4,9] : List Nat)) : False := by
  have cases130 : A 13 6=4 ∨ A 13 6=9 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h2916
  rcases cases130 with _hc130_0 | _hc130_1
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_131 A L H r h49 h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543
  ·
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_138 A L H r h49 h480 h492 h1363 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1543

theorem node_148 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1401 : H 3 4 ∈ ([0] : List Nat))
    (h1407 : A 4 4 ∈ ([17] : List Nat))
    (h1408 : H 4 4 ∈ ([1] : List Nat))
    (h1411 : L 3 4 ∈ ([0] : List Nat))
    (h1413 : H 3 5 ∈ ([0] : List Nat))
    (h1543 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h3194 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h3195 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h3196 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h3198 : H 4 5 ∈ ([1] : List Nat))
    (h3205 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h3206 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3196 h1401 (by simpa only [he] using h3205)
    exact hs
  have h3207 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h3196 h1401 (by simpa only [he] using h3205)
    exact hs
  have h3208 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h3205 h1408 (by simpa only [he] using h1363)
    exact hs
  have h3209 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3205 h3198 (by simpa only [he] using h1543)
    exact hs
  have h3210 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3194 h3195 (by simpa only [he] using h3206)
    exact hs
  have h3211 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3206 h3207 (by simpa only [he] using h1411)
    exact hs
  have h3212 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h3207)
    exact hs
  have h3213 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h3205 (by simpa only [he] using h3208)
    exact hs
  have h3214 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h3209 (by simpa only [he] using h3213)
    exact hs
  have h3215 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h3205 h3213 h3214 h3198 (by simpa only [he] using h1543)
    exact hs
  have h3216 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3194 h3210 (by simpa only [he] using h3211)
    exact hs
  have h3218 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h3216 (by simpa only [he] using h3212)
    simpa only [he] using hs
  have h3219 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3218 h1413 (by simpa only [he] using h3215)
    exact hs
  have h3220 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h3218 h1413 (by simpa only [he] using h3215)
    exact hs
  have h3226 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h3219 h3220 (by simpa only [he] using h3207)
    exact hs
  exact h3226

#print axioms node_133
#print axioms node_134
#print axioms node_132
#print axioms node_136
#print axioms node_137
#print axioms node_135
#print axioms node_131
#print axioms node_140
#print axioms node_141
#print axioms node_139
#print axioms node_143
#print axioms node_144
#print axioms node_142
#print axioms node_138
#print axioms node_130
#print axioms node_148
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
