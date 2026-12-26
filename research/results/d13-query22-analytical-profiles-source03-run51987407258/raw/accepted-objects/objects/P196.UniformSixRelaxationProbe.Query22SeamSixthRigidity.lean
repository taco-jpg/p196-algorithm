import P196.UniformSixRelaxationProbe.Query22SixthDepthRigidity

/-! A necessary sixth-depth seam profile between the two observed Query22 laps.
The same arrays satisfy every law. No hidden temporal seam or selected witness
is assumed. The first observed lap supplies row11, and the next supplies rows12..14. -/
namespace UniformSixRelaxationProbe.Query22SeamSixthRigidity
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
open Query22TwoLapTwentyFourRules

/-- Generic odd-to-even seam calculation, with all source rows in range. -/
theorem seam_sixth_profile_at
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i p : Nat) (hi : i ≤ 21) (ho : i % 2 = 1) (hp : p ≤ 1)
    (a05 : a i 5 = 4) (l05 : l i 5 = 0)
    (a14 : a (i + 1) 4 = 0)
    (a15 : a (i + 1) 5 = 9) (l15 : l (i + 1) 5 = 1)
    (a25 : a (i + 2) 5 = 2 + 5 * p) :
    a (i + 1) 6 = 12 + 5 * p ∧
    a i 6 = 6 + 2 * p ∧ l i 6 = p := by
  have hi0 : i ≤ 22 := by omega
  have hi1 : i + 1 ≤ 22 := by omega
  have he1 : (i + 1) % 2 = 0 := by omega
  have b04 := (r.bounds i hi0 4).2.2
  have b06 := r.bounds i hi0 6
  have b13 := (r.bounds (i + 1) hi1 3).2.2
  have b16 := r.bounds (i + 1) hi1 6
  have h05 : h i 5 = (a i 5 + h i 4) / 10 :=
    r.high i hi0 5 (by decide) (by decide)
  have h14 : h (i + 1) 4 = (a (i + 1) 4 + h (i + 1) 3) / 10 :=
    r.high (i + 1) hi1 4 (by decide) (by decide)
  have h15 : h (i + 1) 5 = (a (i + 1) 5 + h (i + 1) 4) / 10 :=
    r.high (i + 1) hi1 5 (by decide) (by decide)
  have q05 : l i 5 = (a i 6 + l i 6) / 10 :=
    r.low i hi0 5 (by decide) (by decide)
  have q15 : l (i + 1) 5 = (a (i + 1) 6 + l (i + 1) 6) / 10 :=
    r.low (i + 1) hi1 5 (by decide) (by decide)
  have t06 : a (i + 1) 6 =
      (a i 6 + l i 6) % 10 + (a i 6 + h i 5) % 10 :=
    r.odd i hi ho 6 (by decide) (by decide)
  have t15 : a (i + 2) 5 =
      (a (i + 1) 5 + l (i + 1) 5) % 10 +
      (a (i + 1) 6 + h (i + 1) 5) % 10 := by
    simpa only [Nat.add_assoc] using
      r.even (i + 1) hi1 he1 5 (by decide) (by decide)
  have hh05 : h i 5 = 0 := by omega
  have hh14 : h (i + 1) 4 = 0 := by omega
  have hh15 : h (i + 1) 5 = 0 := by omega
  have a16 : a (i + 1) 6 = 12 + 5 * p := by omega
  have a06linear : a (i + 1) 6 = 2 * a i 6 + l i 6 := by omega
  exact ⟨a16, by omega, by omega⟩

theorem seam_sixth_profile
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    a 12 6 = 12 + 5 * l 14 4 ∧
    a 11 6 = 6 + 2 * l 14 4 ∧ l 11 6 = l 14 4 := by
  obtain ⟨fc,_⟩ :=
    Query22FourthDepthNecessity.fourth_depth_forced a l h r hv hl
  rcases fc with ⟨_,_,_,_,_,_,_,_,_,_,_,_,a12,_⟩
  obtain ⟨ev,od⟩ :=
    Query22FifthDepthProfile.fifth_depth_profile a l h r hv hl
  rcases ev with ⟨_,_,_,_,_,_,anchor,_,_,_,_⟩
  rcases od with ⟨_,_,_,_,_,bridge,left13,_,_,_⟩
  have a11 :=
    (Query22SixthDepthRigidity.sixth_depth_rigidity a l h r hv hl).2.2.2
  exact seam_sixth_profile_at a l h r 11 (l 14 4)
    (by decide) (by decide) (r.bounds 14 (by decide) 4).2.1
    a11 bridge.2 a12 anchor.1 anchor.2.2 left13.1

theorem seam_sixth_options
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    (a 11 6 = 6 ∧ l 11 6 = 0) ∨
    (a 11 6 = 8 ∧ l 11 6 = 1) := by
  have profile := seam_sixth_profile a l h r hv hl
  have bit := (r.bounds 14 (by decide) 4).2.1
  rcases (show l 14 4 = 0 ∨ l 14 4 = 1 by omega) with hz | ho
  · left
    constructor <;> omega
  · right
    constructor <;> omega

#print axioms UniformSixRelaxationProbe.Query22SeamSixthRigidity.seam_sixth_profile_at
#print axioms UniformSixRelaxationProbe.Query22SeamSixthRigidity.seam_sixth_profile
#print axioms UniformSixRelaxationProbe.Query22SeamSixthRigidity.seam_sixth_options
end UniformSixRelaxationProbe.Query22SeamSixthRigidity
