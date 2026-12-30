import P196.SeamPeriod76.PhysicalNormalizationBridge.OriginalFacts

/-! Local premises for the existing narrowed-domain arithmetic.
The actual source window is20..34, with target widths through35.
No76-phase closing edge is assumed. -/
namespace N152LocalDomains

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def WindowAccepted (Q : Nat → List Nat) : Prop :=
  ∀ t, 20 ≤ t ∧ t ≤ 34 → mwedgeOK 10 (edge Q t) = true

def WindowWidth (Q : Nat → List Nat) : Prop :=
  ∀ t, 20 ≤ t ∧ t ≤ 35 → (Q t).length = 18

/-- Values outside the used window only supply unused width premises. -/
def completed (Q : Nat → List Nat) (t : Nat) : List Nat :=
  if 20 ≤ t ∧ t ≤ 35 then Q t else List.replicate 18 0

theorem completed_width (Q : Nat → List Nat) (hQ : WindowWidth Q) :
    ∀ t, t < 76 → (completed Q t).length = 18 := by
  intro t _
  unfold completed
  split
  · exact hQ t (by assumption)
  · simp

theorem completed_edge (Q : Nat → List Nat) (t : Nat)
    (ht : 20 ≤ t ∧ t ≤ 34) : edge (completed Q) t = edge Q t := by
  have h0 : t < 76 := by omega
  have h1 : t + 1 < 76 := by omega
  have hw0 : 20 ≤ t ∧ t ≤ 35 := by omega
  have hw1 : 20 ≤ t + 1 ∧ t + 1 ≤ 35 := by omega
  simp only [edge, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    completed, if_pos hw0, if_pos hw1]

theorem completed_accepted (Q : Nat → List Nat) (hE : WindowAccepted Q) :
    WindowAccepted (completed Q) := by
  intro t ht
  rw [completed_edge Q t ht]
  exact hE t ht

/-- Every used imported valuation coordinate reads a source in20..34. -/
theorem completed_fullVal (Q : Nat → List Nat) (j : Nat)
    (hj : j ∈ unionIDs) :
    fullVal (completed Q) j = fullVal Q j := by
  obtain ⟨l, hl, ht0, ht1, hc, hi⟩ := union_location_valid hj
  simp only [fullVal, hl, coefficientAt, lowAt, highAt,
    completed_edge Q l.phase ⟨ht0, ht1⟩]

theorem local_coefficient_bounds (Q : Nat → List Nat)
    (hE : WindowAccepted Q) {j : Nat} (hj : j ∈ unionCoefficientIDs) :
    0 ≤ fullVal Q j ∧ fullVal Q j ≤ 18 := by
  obtain ⟨l, hl, ht0, ht1, hc, hi⟩ :=
    union_location_valid (coefficient_subset_union j hj)
  cases hkind : l.kind with
  | p =>
    simpa only [fullVal, hl, hkind] using
      coefficientAt_bounds Q l.phase l.column (hE l.phase ⟨ht0, ht1⟩)
  | a =>
    have h := lowAt_bounds Q l.phase l.column (hE l.phase ⟨ht0, ht1⟩)
    simp only [fullVal, hl, hkind]
    omega
  | b =>
    have h := highAt_bounds Q l.phase l.column (hE l.phase ⟨ht0, ht1⟩)
    simp only [fullVal, hl, hkind]
    omega

/-- Imported coordinate equalities avoid reevaluating the old finite kind table. -/
theorem local_carry_bounds (Q : Nat → List Nat)
    (hE : WindowAccepted Q) {j : Nat} (hj : j ∈ unionCarryIDs) :
    0 ≤ fullVal Q j ∧ fullVal Q j ≤ 1 := by
  simp only [unionCarryIDs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [fullVal_3611] using lowAt_bounds Q 20 41 (hE 20 (by decide))
  · simpa only [fullVal_3612] using lowAt_bounds Q 20 42 (hE 20 (by decide))
  · simpa only [fullVal_3613] using lowAt_bounds Q 20 43 (hE 20 (by decide))
  · simpa only [fullVal_3666] using highAt_bounds Q 20 40 (hE 20 (by decide))
  · simpa only [fullVal_3667] using highAt_bounds Q 20 41 (hE 20 (by decide))
  · simpa only [fullVal_3668] using highAt_bounds Q 20 42 (hE 20 (by decide))
  · simpa only [fullVal_3669] using highAt_bounds Q 20 43 (hE 20 (by decide))
  · simpa only [fullVal_3718] using lowAt_bounds Q 21 38 (hE 21 (by decide))
  · simpa only [fullVal_3719] using lowAt_bounds Q 21 39 (hE 21 (by decide))
  · simpa only [fullVal_3720] using lowAt_bounds Q 21 40 (hE 21 (by decide))
  · simpa only [fullVal_3721] using lowAt_bounds Q 21 41 (hE 21 (by decide))
  · simpa only [fullVal_3722] using lowAt_bounds Q 21 42 (hE 21 (by decide))
  · simpa only [fullVal_3723] using lowAt_bounds Q 21 43 (hE 21 (by decide))
  · simpa only [fullVal_3775] using highAt_bounds Q 21 39 (hE 21 (by decide))
  · simpa only [fullVal_3776] using highAt_bounds Q 21 40 (hE 21 (by decide))
  · simpa only [fullVal_3777] using highAt_bounds Q 21 41 (hE 21 (by decide))
  · simpa only [fullVal_3778] using highAt_bounds Q 21 42 (hE 21 (by decide))
  · simpa only [fullVal_3779] using highAt_bounds Q 21 43 (hE 21 (by decide))
  · simpa only [fullVal_3832] using lowAt_bounds Q 22 42 (hE 22 (by decide))
  · simpa only [fullVal_3833] using lowAt_bounds Q 22 43 (hE 22 (by decide))
  · simpa only [fullVal_3887] using highAt_bounds Q 22 41 (hE 22 (by decide))
  · simpa only [fullVal_3888] using highAt_bounds Q 22 42 (hE 22 (by decide))
  · simpa only [fullVal_3889] using highAt_bounds Q 22 43 (hE 22 (by decide))
  · simpa only [fullVal_3942] using lowAt_bounds Q 23 42 (hE 23 (by decide))
  · simpa only [fullVal_3943] using lowAt_bounds Q 23 43 (hE 23 (by decide))
  · simpa only [fullVal_3944] using lowAt_bounds Q 23 44 (hE 23 (by decide))
  · simpa only [fullVal_3998] using highAt_bounds Q 23 42 (hE 23 (by decide))
  · simpa only [fullVal_3999] using highAt_bounds Q 23 43 (hE 23 (by decide))
  · simpa only [fullVal_4000] using highAt_bounds Q 23 44 (hE 23 (by decide))
  · simpa only [fullVal_4052] using lowAt_bounds Q 24 42 (hE 24 (by decide))
  · simpa only [fullVal_4053] using lowAt_bounds Q 24 43 (hE 24 (by decide))
  · simpa only [fullVal_4054] using lowAt_bounds Q 24 44 (hE 24 (by decide))
  · simpa only [fullVal_4107] using highAt_bounds Q 24 41 (hE 24 (by decide))
  · simpa only [fullVal_4108] using highAt_bounds Q 24 42 (hE 24 (by decide))
  · simpa only [fullVal_4109] using highAt_bounds Q 24 43 (hE 24 (by decide))
  · simpa only [fullVal_4110] using highAt_bounds Q 24 44 (hE 24 (by decide))
  · simpa only [fullVal_4160] using lowAt_bounds Q 25 39 (hE 25 (by decide))
  · simpa only [fullVal_4161] using lowAt_bounds Q 25 40 (hE 25 (by decide))
  · simpa only [fullVal_4162] using lowAt_bounds Q 25 41 (hE 25 (by decide))
  · simpa only [fullVal_4163] using lowAt_bounds Q 25 42 (hE 25 (by decide))
  · simpa only [fullVal_4164] using lowAt_bounds Q 25 43 (hE 25 (by decide))
  · simpa only [fullVal_4165] using lowAt_bounds Q 25 44 (hE 25 (by decide))
  · simpa only [fullVal_4217] using highAt_bounds Q 25 40 (hE 25 (by decide))
  · simpa only [fullVal_4218] using highAt_bounds Q 25 41 (hE 25 (by decide))
  · simpa only [fullVal_4219] using highAt_bounds Q 25 42 (hE 25 (by decide))
  · simpa only [fullVal_4220] using highAt_bounds Q 25 43 (hE 25 (by decide))
  · simpa only [fullVal_4221] using highAt_bounds Q 25 44 (hE 25 (by decide))
  · simpa only [fullVal_4271] using lowAt_bounds Q 26 40 (hE 26 (by decide))
  · simpa only [fullVal_4272] using lowAt_bounds Q 26 41 (hE 26 (by decide))
  · simpa only [fullVal_4273] using lowAt_bounds Q 26 42 (hE 26 (by decide))
  · simpa only [fullVal_4274] using lowAt_bounds Q 26 43 (hE 26 (by decide))
  · simpa only [fullVal_4275] using lowAt_bounds Q 26 44 (hE 26 (by decide))
  · simpa only [fullVal_4326] using highAt_bounds Q 26 39 (hE 26 (by decide))
  · simpa only [fullVal_4327] using highAt_bounds Q 26 40 (hE 26 (by decide))
  · simpa only [fullVal_4328] using highAt_bounds Q 26 41 (hE 26 (by decide))
  · simpa only [fullVal_4329] using highAt_bounds Q 26 42 (hE 26 (by decide))
  · simpa only [fullVal_4330] using highAt_bounds Q 26 43 (hE 26 (by decide))
  · simpa only [fullVal_4331] using highAt_bounds Q 26 44 (hE 26 (by decide))
  · simpa only [fullVal_4380] using lowAt_bounds Q 27 39 (hE 27 (by decide))
  · simpa only [fullVal_4381] using lowAt_bounds Q 27 40 (hE 27 (by decide))
  · simpa only [fullVal_4382] using lowAt_bounds Q 27 41 (hE 27 (by decide))
  · simpa only [fullVal_4383] using lowAt_bounds Q 27 42 (hE 27 (by decide))
  · simpa only [fullVal_4384] using lowAt_bounds Q 27 43 (hE 27 (by decide))
  · simpa only [fullVal_4385] using lowAt_bounds Q 27 44 (hE 27 (by decide))
  · simpa only [fullVal_4436] using highAt_bounds Q 27 39 (hE 27 (by decide))
  · simpa only [fullVal_4437] using highAt_bounds Q 27 40 (hE 27 (by decide))
  · simpa only [fullVal_4438] using highAt_bounds Q 27 41 (hE 27 (by decide))
  · simpa only [fullVal_4439] using highAt_bounds Q 27 42 (hE 27 (by decide))
  · simpa only [fullVal_4440] using highAt_bounds Q 27 43 (hE 27 (by decide))
  · simpa only [fullVal_4441] using highAt_bounds Q 27 44 (hE 27 (by decide))
  · simpa only [fullVal_4489] using lowAt_bounds Q 28 38 (hE 28 (by decide))
  · simpa only [fullVal_4490] using lowAt_bounds Q 28 39 (hE 28 (by decide))
  · simpa only [fullVal_4491] using lowAt_bounds Q 28 40 (hE 28 (by decide))
  · simpa only [fullVal_4492] using lowAt_bounds Q 28 41 (hE 28 (by decide))
  · simpa only [fullVal_4493] using lowAt_bounds Q 28 42 (hE 28 (by decide))
  · simpa only [fullVal_4494] using lowAt_bounds Q 28 43 (hE 28 (by decide))
  · simpa only [fullVal_4495] using lowAt_bounds Q 28 44 (hE 28 (by decide))
  · simpa only [fullVal_4545] using highAt_bounds Q 28 38 (hE 28 (by decide))
  · simpa only [fullVal_4546] using highAt_bounds Q 28 39 (hE 28 (by decide))
  · simpa only [fullVal_4547] using highAt_bounds Q 28 40 (hE 28 (by decide))
  · simpa only [fullVal_4548] using highAt_bounds Q 28 41 (hE 28 (by decide))
  · simpa only [fullVal_4549] using highAt_bounds Q 28 42 (hE 28 (by decide))
  · simpa only [fullVal_4550] using highAt_bounds Q 28 43 (hE 28 (by decide))
  · simpa only [fullVal_4551] using highAt_bounds Q 28 44 (hE 28 (by decide))
  · simpa only [fullVal_4601] using lowAt_bounds Q 29 40 (hE 29 (by decide))
  · simpa only [fullVal_4602] using lowAt_bounds Q 29 41 (hE 29 (by decide))
  · simpa only [fullVal_4603] using lowAt_bounds Q 29 42 (hE 29 (by decide))
  · simpa only [fullVal_4604] using lowAt_bounds Q 29 43 (hE 29 (by decide))
  · simpa only [fullVal_4605] using lowAt_bounds Q 29 44 (hE 29 (by decide))
  · simpa only [fullVal_4657] using highAt_bounds Q 29 40 (hE 29 (by decide))
  · simpa only [fullVal_4658] using highAt_bounds Q 29 41 (hE 29 (by decide))
  · simpa only [fullVal_4659] using highAt_bounds Q 29 42 (hE 29 (by decide))
  · simpa only [fullVal_4660] using highAt_bounds Q 29 43 (hE 29 (by decide))
  · simpa only [fullVal_4661] using highAt_bounds Q 29 44 (hE 29 (by decide))
  · simpa only [fullVal_4711] using lowAt_bounds Q 30 40 (hE 30 (by decide))
  · simpa only [fullVal_4712] using lowAt_bounds Q 30 41 (hE 30 (by decide))
  · simpa only [fullVal_4713] using lowAt_bounds Q 30 42 (hE 30 (by decide))
  · simpa only [fullVal_4714] using lowAt_bounds Q 30 43 (hE 30 (by decide))
  · simpa only [fullVal_4715] using lowAt_bounds Q 30 44 (hE 30 (by decide))
  · simpa only [fullVal_4766] using highAt_bounds Q 30 39 (hE 30 (by decide))
  · simpa only [fullVal_4767] using highAt_bounds Q 30 40 (hE 30 (by decide))
  · simpa only [fullVal_4768] using highAt_bounds Q 30 41 (hE 30 (by decide))
  · simpa only [fullVal_4769] using highAt_bounds Q 30 42 (hE 30 (by decide))
  · simpa only [fullVal_4770] using highAt_bounds Q 30 43 (hE 30 (by decide))
  · simpa only [fullVal_4771] using highAt_bounds Q 30 44 (hE 30 (by decide))
  · simpa only [fullVal_4822] using lowAt_bounds Q 31 41 (hE 31 (by decide))
  · simpa only [fullVal_4823] using lowAt_bounds Q 31 42 (hE 31 (by decide))
  · simpa only [fullVal_4824] using lowAt_bounds Q 31 43 (hE 31 (by decide))
  · simpa only [fullVal_4825] using lowAt_bounds Q 31 44 (hE 31 (by decide))
  · simpa only [fullVal_4826] using lowAt_bounds Q 31 45 (hE 31 (by decide))
  · simpa only [fullVal_4879] using highAt_bounds Q 31 42 (hE 31 (by decide))
  · simpa only [fullVal_4880] using highAt_bounds Q 31 43 (hE 31 (by decide))
  · simpa only [fullVal_4881] using highAt_bounds Q 31 44 (hE 31 (by decide))
  · simpa only [fullVal_4882] using highAt_bounds Q 31 45 (hE 31 (by decide))
  · simpa only [fullVal_4934] using lowAt_bounds Q 32 43 (hE 32 (by decide))
  · simpa only [fullVal_4935] using lowAt_bounds Q 32 44 (hE 32 (by decide))
  · simpa only [fullVal_4936] using lowAt_bounds Q 32 45 (hE 32 (by decide))
  · simpa only [fullVal_4989] using highAt_bounds Q 32 42 (hE 32 (by decide))
  · simpa only [fullVal_4990] using highAt_bounds Q 32 43 (hE 32 (by decide))
  · simpa only [fullVal_4991] using highAt_bounds Q 32 44 (hE 32 (by decide))
  · simpa only [fullVal_4992] using highAt_bounds Q 32 45 (hE 32 (by decide))
  · simpa only [fullVal_5045] using lowAt_bounds Q 33 43 (hE 33 (by decide))
  · simpa only [fullVal_5046] using lowAt_bounds Q 33 44 (hE 33 (by decide))
  · simpa only [fullVal_5047] using lowAt_bounds Q 33 45 (hE 33 (by decide))
  · simpa only [fullVal_5101] using highAt_bounds Q 33 43 (hE 33 (by decide))
  · simpa only [fullVal_5102] using highAt_bounds Q 33 44 (hE 33 (by decide))
  · simpa only [fullVal_5103] using highAt_bounds Q 33 45 (hE 33 (by decide))
  · simpa only [fullVal_5155] using lowAt_bounds Q 34 43 (hE 34 (by decide))
  · simpa only [fullVal_5156] using lowAt_bounds Q 34 44 (hE 34 (by decide))
  · simpa only [fullVal_5157] using lowAt_bounds Q 34 45 (hE 34 (by decide))
  · simpa only [fullVal_5211] using highAt_bounds Q 34 43 (hE 34 (by decide))
  · simpa only [fullVal_5212] using highAt_bounds Q 34 44 (hE 34 (by decide))
  · simpa only [fullVal_5213] using highAt_bounds Q 34 45 (hE 34 (by decide))

end N152LocalDomains

#print axioms N152LocalDomains.completed_edge
#print axioms N152LocalDomains.completed_fullVal
#print axioms N152LocalDomains.local_coefficient_bounds
#print axioms N152LocalDomains.local_carry_bounds
