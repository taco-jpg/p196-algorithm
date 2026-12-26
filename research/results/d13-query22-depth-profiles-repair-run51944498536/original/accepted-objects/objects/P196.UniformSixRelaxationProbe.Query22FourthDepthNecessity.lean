import P196.UniformSixRelaxationProbe.Query22TwoLapFiniteModel

/-! Algebraic fourth-depth necessity for the exact Query22 two observed laps.
The proof uses the SAME arrays, not a model's particular hidden values.
Row 23 has no outgoing transition and is deliberately absent from the conclusion.
Source-only candidate; no new finite search or native invocation. -/
namespace UniformSixRelaxationProbe.Query22FourthDepthNecessity
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

open Query22TwoLapTwentyFourRules

private theorem even4 (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i p : Nat) (hi : i ≤ 22) (he : i % 2 = 0)
    (hc :
      (a i 3 = 17 ∧ l i 3 = 0 ∧ a (i+1) 3 = 8 ∧ p = 0) ∨
      (a i 3 = 17 ∧ l i 3 = 1 ∧ a (i+1) 3 = 12 ∧ p = 13) ∨
      (a i 3 = 5 ∧ l i 3 = 1 ∧ a (i+1) 3 = 9 ∧ p = 13) ∨
      (a i 3 = 0 ∧ l i 3 = 0 ∧ a (i+1) 3 = 0 ∧ p = 0) ∨
      (a i 3 = 0 ∧ l i 3 = 0 ∧ a (i+1) 3 = 8 ∧ p = 8)) :
    a i 4 = p := by
  obtain ⟨ha4,hl4,_⟩ := r.bounds i hi 4
  obtain ⟨_,_,hh2⟩ := r.bounds i hi 2
  have hh : h i 3 = (a i 3 + h i 2) / 10 :=
    r.high i hi 3 (by decide) (by decide)
  have hl : l i 3 = (a i 4 + l i 4) / 10 :=
    r.low i hi 3 (by decide) (by decide)
  have ht : a (i+1) 3 = (a i 3 + l i 3) % 10 + (a i 4 + h i 3) % 10 :=
    r.even i hi he 3 (by decide) (by decide)
  rcases hc with hc | hc | hc | hc | hc
  all_goals
    rcases hc with ⟨h3,hl3,hn,hp⟩
    omega

private theorem odd4 (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i p q : Nat) (hi : i ≤ 21) (ho : i % 2 = 1)
    (hc :
      (a i 3 = 8 ∧ l i 3 = 1 ∧ a (i+1) 4 = 0 ∧ p = 10 ∧ q = 0) ∨
      (a i 3 = 8 ∧ l i 3 = 0 ∧ a (i+1) 4 = 13 ∧ p = 6 ∧ q = 1) ∨
      (a i 3 = 12 ∧ l i 3 = 0 ∧ a (i+1) 4 = 13 ∧ p = 6 ∧ q = 0) ∨
      (a i 2 = 10 ∧ a i 3 = 9 ∧ l i 3 = 1 ∧ a (i+1) 4 = 0 ∧ p = 9 ∧ q = 1) ∨
      (a i 3 = 0 ∧ l i 3 = 0 ∧ a (i+1) 4 = 8 ∧ p = 4 ∧ q = 0)) :
    a i 4 = p ∧ l i 4 = q := by
  obtain ⟨ha4,hl4,_⟩ := r.bounds i (by omega) 4
  obtain ⟨_,_,hh1⟩ := r.bounds i (by omega) 1
  obtain ⟨_,_,hh2⟩ := r.bounds i (by omega) 2
  have hhigh2 : h i 2 = (a i 2 + h i 1) / 10 :=
    r.high i (by omega) 2 (by decide) (by decide)
  have hhigh3 : h i 3 = (a i 3 + h i 2) / 10 :=
    r.high i (by omega) 3 (by decide) (by decide)
  have hlow : l i 3 = (a i 4 + l i 4) / 10 :=
    r.low i (by omega) 3 (by decide) (by decide)
  have ht : a (i+1) 4 = (a i 4 + l i 4) % 10 + (a i 4 + h i 3) % 10 :=
    r.odd i hi ho 4 (by decide) (by decide)
  rcases hc with hc | hc | hc | hc | hc
  · rcases hc with ⟨h3,hl3,hn,hp,hq⟩
    constructor <;> omega
  · rcases hc with ⟨h3,hl3,hn,hp,hq⟩
    constructor <;> omega
  · rcases hc with ⟨h3,hl3,hn,hp,hq⟩
    constructor <;> omega
  · rcases hc with ⟨h2,h3,hl3,hn,hp,hq⟩
    constructor <;> omega
  · rcases hc with ⟨h3,hl3,hn,hp,hq⟩
    constructor <;> omega

def FourthCoefficients (a : Nat → Nat → Nat) : Prop :=
  a 0 4=0 ∧ a 1 4=10 ∧ a 2 4=0 ∧ a 3 4=6 ∧ a 4 4=13 ∧
  a 5 4=6 ∧ a 6 4=13 ∧ a 7 4=9 ∧ a 8 4=0 ∧ a 9 4=4 ∧
  a 10 4=8 ∧ a 11 4=10 ∧ a 12 4=0 ∧ a 13 4=10 ∧ a 14 4=0 ∧
  a 15 4=6 ∧ a 16 4=13 ∧ a 17 4=6 ∧ a 18 4=13 ∧ a 19 4=9 ∧
  a 20 4=0 ∧ a 21 4=4 ∧ a 22 4=8

def FourthOddInlets (l : Nat → Nat → Nat) : Prop :=
  l 1 4=0 ∧ l 3 4=1 ∧ l 5 4=0 ∧ l 7 4=1 ∧ l 9 4=0 ∧ l 11 4=0 ∧
  l 13 4=0 ∧ l 15 4=1 ∧ l 17 4=0 ∧ l 19 4=1 ∧ l 21 4=0

theorem fourth_depth_forced (a l h : Nat → Nat → Nat)
    (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    FourthCoefficients a ∧ FourthOddInlets l := by
  unfold Query22TwoLapFiniteModel.Values at hv
  rcases hv with ⟨_,_,v0, _,_,v1, _,_,v2, _,_,v3, _,_,v4, _,_,v5,
    _,_,v6, _,z7,v7, _,_,v8, _,_,v9, _,_,v10, _,_,v11,
    _,_,v12, _,_,v13, _,_,v14, _,_,v15, _,_,v16, _,_,v17,
    _,_,v18, _,z19,v19, _,_,v20, _,_,v21, _,_,v22, _,_,v23⟩
  unfold Query22TwoLapFiniteModel.Inlets at hl
  rcases hl with ⟨_,_,l0, _,_,l1, _,_,l2, _,_,l3, _,_,l4, _,_,l5,
    _,_,l6, _,_,l7, _,_,l8, _,_,l9, _,_,l10, _,_,l11,
    _,_,l12, _,_,l13, _,_,l14, _,_,l15, _,_,l16, _,_,l17,
    _,_,l18, _,_,l19, _,_,l20, _,_,l21, _,_,l22⟩
  have h0 := even4 a l h r 0 0 (by decide) (by decide) (Or.inl ⟨v0,l0,v1,rfl⟩)
  have h2 := even4 a l h r 2 0 (by decide) (by decide) (Or.inl ⟨v2,l2,v3,rfl⟩)
  have h4 := even4 a l h r 4 13 (by decide) (by decide) (Or.inr (Or.inl ⟨v4,l4,v5,rfl⟩))
  have h6 := even4 a l h r 6 13 (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨v6,l6,v7,rfl⟩)))
  have h8 := even4 a l h r 8 0 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v8,l8,v9,rfl⟩))))
  have h10 := even4 a l h r 10 8 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨v10,l10,v11,rfl⟩))))
  have h12 := even4 a l h r 12 0 (by decide) (by decide) (Or.inl ⟨v12,l12,v13,rfl⟩)
  have h14 := even4 a l h r 14 0 (by decide) (by decide) (Or.inl ⟨v14,l14,v15,rfl⟩)
  have h16 := even4 a l h r 16 13 (by decide) (by decide) (Or.inr (Or.inl ⟨v16,l16,v17,rfl⟩))
  have h18 := even4 a l h r 18 13 (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨v18,l18,v19,rfl⟩)))
  have h20 := even4 a l h r 20 0 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v20,l20,v21,rfl⟩))))
  have h22 := even4 a l h r 22 8 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨v22,l22,v23,rfl⟩))))
  have h1 := odd4 a l h r 1 10 0 (by decide) (by decide) (Or.inl ⟨v1,l1,h2,rfl,rfl⟩)
  have h3 := odd4 a l h r 3 6 1 (by decide) (by decide) (Or.inr (Or.inl ⟨v3,l3,h4,rfl,rfl⟩))
  have h5 := odd4 a l h r 5 6 0 (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨v5,l5,h6,rfl,rfl⟩)))
  have h7 := odd4 a l h r 7 9 1 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨z7,v7,l7,h8,rfl,rfl⟩))))
  have h9 := odd4 a l h r 9 4 0 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨v9,l9,h10,rfl,rfl⟩))))
  have h11 := odd4 a l h r 11 10 0 (by decide) (by decide) (Or.inl ⟨v11,l11,h12,rfl,rfl⟩)
  have h13 := odd4 a l h r 13 10 0 (by decide) (by decide) (Or.inl ⟨v13,l13,h14,rfl,rfl⟩)
  have h15 := odd4 a l h r 15 6 1 (by decide) (by decide) (Or.inr (Or.inl ⟨v15,l15,h16,rfl,rfl⟩))
  have h17 := odd4 a l h r 17 6 0 (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨v17,l17,h18,rfl,rfl⟩)))
  have h19 := odd4 a l h r 19 9 1 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨z19,v19,l19,h20,rfl,rfl⟩))))
  have h21 := odd4 a l h r 21 4 0 (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨v21,l21,h22,rfl,rfl⟩))))
  exact ⟨⟨h0,h1.1,h2,h3.1,h4,h5.1,h6,h7.1,h8,h9.1,h10,h11.1,
    h12,h13.1,h14,h15.1,h16,h17.1,h18,h19.1,h20,h21.1,h22⟩,
    ⟨h1.2,h3.2,h5.2,h7.2,h9.2,h11.2,h13.2,h15.2,h17.2,h19.2,h21.2⟩⟩

#print axioms UniformSixRelaxationProbe.Query22FourthDepthNecessity.fourth_depth_forced
end UniformSixRelaxationProbe.Query22FourthDepthNecessity
