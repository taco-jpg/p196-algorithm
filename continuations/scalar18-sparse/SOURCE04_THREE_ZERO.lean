import P196.UniformSixRelaxationProbe.EvenFourSixEighteenExclusion

/-! Five observed zero inlets suffice for the original eighteen-row exclusion.
The original coefficient word, Rules, and scalar exclusion are reused.
All new arguments use the same functions A, L, and H. -/
namespace UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets

open EvenFourSixEighteenTurn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def FiveZeroInlets (L : Nat → Nat → Nat) : Prop :=
  L 2 1 = 0 ∧ L 6 1 = 0 ∧ L 10 1 = 0 ∧ L 12 1 = 0 ∧ L 14 1 = 0

private theorem visible_inlets (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) :
    L 1 1 = 1 ∧ L 3 1 = 1 ∧ L 4 1 = 0 ∧ L 5 1 = 0 ∧
    L 8 1 = 0 ∧ L 11 1 = 0 ∧ L 13 1 = 1 ∧ L 15 1 = 1 ∧
    L 16 1 = 0 := by
  have a1 : A 1 1 = 6 := values ⟨1, by decide⟩
  have a2 : A 2 1 = 14 := values ⟨2, by decide⟩
  have a3 : A 3 1 = 9 := values ⟨3, by decide⟩
  have a4 : A 4 1 = 0 := values ⟨4, by decide⟩
  have a5 : A 5 1 = 0 := values ⟨5, by decide⟩
  have a6 : A 6 1 = 0 := values ⟨6, by decide⟩
  have a8 : A 8 1 = 15 := values ⟨8, by decide⟩
  have a9 : A 9 1 = 5 := values ⟨9, by decide⟩
  have a11 : A 11 1 = 4 := values ⟨11, by decide⟩
  have a12 : A 12 1 = 8 := values ⟨12, by decide⟩
  have a13 : A 13 1 = 16 := values ⟨13, by decide⟩
  have a14 : A 14 1 = 14 := values ⟨14, by decide⟩
  have a15 : A 15 1 = 10 := values ⟨15, by decide⟩
  have a16 : A 16 1 = 2 := values ⟨16, by decide⟩
  have a17 : A 17 1 = 2 := values ⟨17, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := (r.bounds 1 (by decide) 1).2.1
    have hh := (r.bounds 1 (by decide) 0).2.2
    have he : A 2 1 = (A 1 1 + L 1 1) % 10 + (A 1 1 + H 1 0) % 10 :=
      r.odd 1 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a1, a2] at he
    omega
  · have hl := (r.bounds 3 (by decide) 1).2.1
    have hh := (r.bounds 3 (by decide) 0).2.2
    have he : A 4 1 = (A 3 1 + L 3 1) % 10 + (A 3 1 + H 3 0) % 10 :=
      r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a3, a4] at he
    omega
  · have hl := (r.bounds 4 (by decide) 1).2.1
    have he : A 5 1 = (A 4 1 + L 4 1) % 10 + (A 4 2 + H 4 1) % 10 :=
      r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a4, a5] at he
    omega
  · have hl := (r.bounds 5 (by decide) 1).2.1
    have hh := (r.bounds 5 (by decide) 0).2.2
    have he : A 6 1 = (A 5 1 + L 5 1) % 10 + (A 5 1 + H 5 0) % 10 :=
      r.odd 5 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a5, a6] at he
    omega
  · have hl := (r.bounds 8 (by decide) 1).2.1
    have he : A 9 1 = (A 8 1 + L 8 1) % 10 + (A 8 2 + H 8 1) % 10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a8, a9] at he
    omega
  · have hl := (r.bounds 11 (by decide) 1).2.1
    have hh := (r.bounds 11 (by decide) 0).2.2
    have he : A 12 1 = (A 11 1 + L 11 1) % 10 + (A 11 1 + H 11 0) % 10 :=
      r.odd 11 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a11, a12] at he
    omega
  · have hl := (r.bounds 13 (by decide) 1).2.1
    have hh := (r.bounds 13 (by decide) 0).2.2
    have he : A 14 1 = (A 13 1 + L 13 1) % 10 + (A 13 1 + H 13 0) % 10 :=
      r.odd 13 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a13, a14] at he
    omega
  · have hl := (r.bounds 15 (by decide) 1).2.1
    have hh := (r.bounds 15 (by decide) 0).2.2
    have he : A 16 1 = (A 15 1 + L 15 1) % 10 + (A 15 1 + H 15 0) % 10 :=
      r.odd 15 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a15, a16] at he
    omega
  · have hl := (r.bounds 16 (by decide) 1).2.1
    have he : A 17 1 = (A 16 1 + L 16 1) % 10 + (A 16 2 + H 16 1) % 10 :=
      r.even 16 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a16, a17] at he
    omega

private theorem first_inlet (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (l1 : L 1 1 = 1) :
    L 0 1 = 0 := by
  have a0 : A 0 1 = 4 := values ⟨0, by decide⟩
  have a1 : A 1 1 = 6 := values ⟨1, by decide⟩
  have a2 : A 2 1 = 14 := values ⟨2, by decide⟩
  have a3 : A 3 1 = 9 := values ⟨3, by decide⟩
  have h0 : H 0 1 = 0 := by
    have he : H 0 1 = (A 0 1 + H 0 0) / 10 :=
      r.high 0 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 0 (by decide) 0).2.2
    rw [a0] at he
    omega
  have h1 : H 1 1 = 0 := by
    have he : H 1 1 = (A 1 1 + H 1 0) / 10 :=
      r.high 1 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 1 (by decide) 0).2.2
    rw [a1] at he
    omega
  have h2 : H 2 1 = 1 := by
    have he : H 2 1 = (A 2 1 + H 2 0) / 10 :=
      r.high 2 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 2 (by decide) 0).2.2
    rw [a2] at he
    omega
  have lb0 := (r.bounds 0 (by decide) 1).2.1
  have vb0 := (r.bounds 0 (by decide) 2).1
  have jb0 := (r.bounds 0 (by decide) 2).2.1
  have jb1 := (r.bounds 1 (by decide) 2).2.1
  have jb2 := (r.bounds 2 (by decide) 2).2.1
  have lb2 := (r.bounds 2 (by decide) 1).2.1
  have cases0 : L 0 1 = 0 ∨ L 0 1 = 1 := by omega
  rcases cases0 with l0 | l0
  · exact l0
  · have v0 : A 0 2 = 11 := by
      have he : A 1 1 = (A 0 1 + L 0 1) % 10 + (A 0 2 + H 0 1) % 10 :=
        r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
      have hl : L 0 1 = (A 0 2 + L 0 2) / 10 :=
        r.low 0 (by decide) 1 (by decide) (by decide)
      rw [a0, a1, l0, h0] at he
      rw [l0] at hl
      omega
    have e0 : A 1 2 = (A 0 2 + L 0 2) % 10 + (A 0 3 + H 0 2) % 10 :=
      r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v0] at e0
    have v1upper : A 1 2 ≤ 11 := by omega
    have low1 : L 1 1 = (A 1 2 + L 1 2) / 10 :=
      r.low 1 (by decide) 1 (by decide) (by decide)
    rw [l1] at low1
    have v1lower : 9 ≤ A 1 2 := by omega
    have e1 : A 2 2 = (A 1 2 + L 1 2) % 10 + (A 1 2 + H 1 1) % 10 :=
      r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    rw [h1] at e1
    have v2 : A 2 2 ≤ 3 ∨ A 2 2 = 9 := by
      have cases1 : A 1 2 = 9 ∨ A 1 2 = 10 ∨ A 1 2 = 11 := by omega
      rcases cases1 with hv | hv | hv
      · right
        rw [hv] at low1 e1
        omega
      · left
        rw [hv] at e1
        omega
      · left
        rw [hv] at e1
        omega
    have e2 : A 3 1 = (A 2 1 + L 2 1) % 10 + (A 2 2 + H 2 1) % 10 :=
      r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a2, a3, h2] at e2
    rcases v2 with v2 | v2
    · have low2 : L 2 1 = (A 2 2 + L 2 2) / 10 :=
        r.low 2 (by decide) 1 (by decide) (by decide)
      have l2 : L 2 1 = 0 := by omega
      rw [l2] at e2
      omega
    · rw [v2] at e2
      omega

private theorem seventh_inlet (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (l8 : L 8 1 = 0) :
    L 7 1 = 1 := by
  have a6 : A 6 1 = 0 := values ⟨6, by decide⟩
  have a7 : A 7 1 = 7 := values ⟨7, by decide⟩
  have a8 : A 8 1 = 15 := values ⟨8, by decide⟩
  have a9 : A 9 1 = 5 := values ⟨9, by decide⟩
  have h6 : H 6 1 = 0 := by
    have he : H 6 1 = (A 6 1 + H 6 0) / 10 :=
      r.high 6 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 6 (by decide) 0).2.2
    rw [a6] at he
    omega
  have h7 : H 7 1 = 0 := by
    have he : H 7 1 = (A 7 1 + H 7 0) / 10 :=
      r.high 7 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 7 (by decide) 0).2.2
    rw [a7] at he
    omega
  have h8 : H 8 1 = 1 := by
    have he : H 8 1 = (A 8 1 + H 8 0) / 10 :=
      r.high 8 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 8 (by decide) 0).2.2
    rw [a8] at he
    omega
  have vb8 := (r.bounds 8 (by decide) 2).1
  have v8 : A 8 2 = 9 := by
    have he : A 9 1 = (A 8 1 + L 8 1) % 10 + (A 8 2 + H 8 1) % 10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a8, a9, l8, h8] at he
    omega
  have vb6 := (r.bounds 6 (by decide) 2).1
  have jb6 := (r.bounds 6 (by decide) 2).2.1
  have lb6 := (r.bounds 6 (by decide) 1).2.1
  have v6 : A 6 2 = 7 ∨ A 6 2 = 16 := by
    have he : A 7 1 = (A 6 1 + L 6 1) % 10 + (A 6 2 + H 6 1) % 10 :=
      r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 6 1 = (A 6 2 + L 6 2) / 10 :=
      r.low 6 (by decide) 1 (by decide) (by decide)
    rw [a6, a7, h6] at he
    have cases6 : L 6 1 = 0 ∨ L 6 1 = 1 := by omega
    rcases cases6 with l6 | l6
    · left
      rw [l6] at he hl
      omega
    · right
      rw [l6] at he hl
      omega
  have v7lower : 6 ≤ A 7 2 := by
    have he : A 7 2 = (A 6 2 + L 6 2) % 10 + (A 6 3 + H 6 2) % 10 :=
      r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    rcases v6 with hv | hv
    · rw [hv] at he
      omega
    · rw [hv] at he
      omega
  have lb7 := (r.bounds 7 (by decide) 1).2.1
  have cases7 : L 7 1 = 0 ∨ L 7 1 = 1 := by omega
  rcases cases7 with l7 | l7
  · have hl : L 7 1 = (A 7 2 + L 7 2) / 10 :=
      r.low 7 (by decide) 1 (by decide) (by decide)
    have he : A 8 2 = (A 7 2 + L 7 2) % 10 + (A 7 2 + H 7 1) % 10 :=
      r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    rw [l7] at hl
    rw [v8, h7] at he
    omega
  · exact l7

private theorem ninth_inlet (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (l8 : L 8 1 = 0) :
    L 9 1 = 1 := by
  have a8 : A 8 1 = 15 := values ⟨8, by decide⟩
  have a9 : A 9 1 = 5 := values ⟨9, by decide⟩
  have a10 : A 10 1 = 11 := values ⟨10, by decide⟩
  have a11 : A 11 1 = 4 := values ⟨11, by decide⟩
  have h8 : H 8 1 = 1 := by
    have he : H 8 1 = (A 8 1 + H 8 0) / 10 :=
      r.high 8 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 8 (by decide) 0).2.2
    rw [a8] at he
    omega
  have h9 : H 9 1 = 0 := by
    have he : H 9 1 = (A 9 1 + H 9 0) / 10 :=
      r.high 9 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 9 (by decide) 0).2.2
    rw [a9] at he
    omega
  have h10 : H 10 1 = 1 := by
    have he : H 10 1 = (A 10 1 + H 10 0) / 10 :=
      r.high 10 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 10 (by decide) 0).2.2
    rw [a10] at he
    omega
  have vb8 := (r.bounds 8 (by decide) 2).1
  have v8 : A 8 2 = 9 := by
    have he : A 9 1 = (A 8 1 + L 8 1) % 10 + (A 8 2 + H 8 1) % 10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a8, a9, l8, h8] at he
    omega
  have jb8 := (r.bounds 8 (by decide) 2).2.1
  have j8 : L 8 2 = 0 := by
    have hl : L 8 1 = (A 8 2 + L 8 2) / 10 :=
      r.low 8 (by decide) 1 (by decide) (by decide)
    rw [l8, v8] at hl
    omega
  have v9lower : 9 ≤ A 9 2 := by
    have he : A 9 2 = (A 8 2 + L 8 2) % 10 + (A 8 3 + H 8 2) % 10 :=
      r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v8, j8] at he
    omega
  have lb9 := (r.bounds 9 (by decide) 1).2.1
  have lb10 := (r.bounds 10 (by decide) 1).2.1
  have cases9 : L 9 1 = 0 ∨ L 9 1 = 1 := by omega
  rcases cases9 with l9 | l9
  · have low9 : L 9 1 = (A 9 2 + L 9 2) / 10 :=
      r.low 9 (by decide) 1 (by decide) (by decide)
    rw [l9] at low9
    have v9 : A 9 2 = 9 := by omega
    have j9 : L 9 2 = 0 := by omega
    have v10 : A 10 2 = 18 := by
      have he : A 10 2 = (A 9 2 + L 9 2) % 10 + (A 9 2 + H 9 1) % 10 :=
        r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
      rw [v9, j9, h9] at he
      omega
    have he : A 11 1 = (A 10 1 + L 10 1) % 10 + (A 10 2 + H 10 1) % 10 :=
      r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a10, a11, v10, h10] at he
    omega
  · exact l9

/-- Twelve original source inlets follow from the values and the same Rules. -/
theorem values_force_twelve_inlets (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) :
    L 0 1 = 0 ∧ L 1 1 = 1 ∧ L 3 1 = 1 ∧ L 4 1 = 0 ∧
    L 5 1 = 0 ∧ L 7 1 = 1 ∧ L 8 1 = 0 ∧ L 9 1 = 1 ∧
    L 11 1 = 0 ∧ L 13 1 = 1 ∧ L 15 1 = 1 ∧ L 16 1 = 0 := by
  rcases visible_inlets A L H r values with
    ⟨l1, l3, l4, l5, l8, l11, l13, l15, l16⟩
  exact ⟨first_inlet A L H r values l1, l1, l3, l4, l5,
    seventh_inlet A L H r values l8, l8,
    ninth_inlet A L H r values l8, l11, l13, l15, l16⟩

/-- Only the five displayed zero inlets must be supplied as observations. -/
theorem sparse_inlets_force_full (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (zeros : FiveZeroInlets L) :
    Inlets L := by
  rcases values_force_twelve_inlets A L H r values with
    ⟨l0, l1, l3, l4, l5, l7, l8, l9, l11, l13, l15, l16⟩
  rcases zeros with ⟨l2, l6, l10, l12, l14⟩
  intro i
  rcases i with ⟨i, hi⟩
  have index_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by
    omega
  rcases index_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6
  · exact l7
  · exact l8
  · exact l9
  · exact l10
  · exact l11
  · exact l12
  · exact l13
  · exact l14
  · exact l15
  · exact l16

/-- The original scalar certificate excludes the weaker five-inlet pattern. -/
theorem stencil_excluded_sparse (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (zeros : FiveZeroInlets L) :
    False :=
  stencil_excluded A L H r values (sparse_inlets_force_full A L H r values zeros)

#print axioms values_force_twelve_inlets
#print axioms sparse_inlets_force_full
#print axioms stencil_excluded_sparse


/-- Four displayed zero inlets retained as observations. -/
def FourZeroInlets (L : Nat → Nat → Nat) : Prop :=
  L 6 1 = 0 ∧ L 10 1 = 0 ∧ L 12 1 = 0 ∧ L 14 1 = 0

private theorem second_inlet (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A)
    (l0 : L 0 1 = 0) (l1 : L 1 1 = 1) :
    L 2 1 = 0 := by
  have a0 : A 0 1 = 4 := values ⟨0, by decide⟩
  have a1 : A 1 1 = 6 := values ⟨1, by decide⟩
  have a2 : A 2 1 = 14 := values ⟨2, by decide⟩
  have a3 : A 3 1 = 9 := values ⟨3, by decide⟩
  have h0 : H 0 1 = 0 := by
    have he : H 0 1 = (A 0 1 + H 0 0) / 10 :=
      r.high 0 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 0 (by decide) 0).2.2
    rw [a0] at he
    omega
  have h1 : H 1 1 = 0 := by
    have he : H 1 1 = (A 1 1 + H 1 0) / 10 :=
      r.high 1 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 1 (by decide) 0).2.2
    rw [a1] at he
    omega
  have h2 : H 2 1 = 1 := by
    have he : H 2 1 = (A 2 1 + H 2 0) / 10 :=
      r.high 2 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 2 (by decide) 0).2.2
    rw [a2] at he
    omega
  have jb0 := (r.bounds 0 (by decide) 2).2.1
  have jb1 := (r.bounds 1 (by decide) 2).2.1
  have jb2 := (r.bounds 2 (by decide) 2).2.1
  have lb2 := (r.bounds 2 (by decide) 1).2.1
  have v0 : A 0 2 = 2 := by
    have he : A 1 1 = (A 0 1 + L 0 1) % 10 + (A 0 2 + H 0 1) % 10 :=
      r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 0 1 = (A 0 2 + L 0 2) / 10 :=
      r.low 0 (by decide) 1 (by decide) (by decide)
    rw [a0, a1, l0, h0] at he
    rw [l0] at hl
    omega
  have v1upper : A 1 2 ≤ 12 := by
    have he : A 1 2 = (A 0 2 + L 0 2) % 10 + (A 0 3 + H 0 2) % 10 :=
      r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    rw [v0] at he
    omega
  have low1 : L 1 1 = (A 1 2 + L 1 2) / 10 :=
    r.low 1 (by decide) 1 (by decide) (by decide)
  rw [l1] at low1
  have v1lower : 9 ≤ A 1 2 := by omega
  have v2upper : A 2 2 ≤ 9 := by
    have he : A 2 2 = (A 1 2 + L 1 2) % 10 + (A 1 2 + H 1 1) % 10 :=
      r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    rw [h1] at he
    have value_cases : A 1 2 = 9 ∨ A 1 2 = 10 ∨
        A 1 2 = 11 ∨ A 1 2 = 12 := by omega
    rcases value_cases with hv | hv | hv | hv
    · rw [hv] at low1 he
      omega
    · rw [hv] at he
      omega
    · rw [hv] at he
      omega
    · rw [hv] at he
      omega
  have inlet_cases : L 2 1 = 0 ∨ L 2 1 = 1 := by omega
  rcases inlet_cases with l2 | l2
  · exact l2
  · have hl : L 2 1 = (A 2 2 + L 2 2) / 10 :=
      r.low 2 (by decide) 1 (by decide) (by decide)
    rw [l2] at hl
    have v2lower : 9 ≤ A 2 2 := by omega
    have v2 : A 2 2 = 9 := by omega
    have he : A 3 1 = (A 2 1 + L 2 1) % 10 + (A 2 2 + H 2 1) % 10 :=
      r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    rw [a2, a3, l2, h2, v2] at he
    omega

/-- Thirteen source inlets follow from the full word and the same Rules. -/
theorem values_force_thirteen_inlets (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) :
    L 0 1 = 0 ∧ L 1 1 = 1 ∧ L 2 1 = 0 ∧ L 3 1 = 1 ∧
    L 4 1 = 0 ∧ L 5 1 = 0 ∧ L 7 1 = 1 ∧ L 8 1 = 0 ∧
    L 9 1 = 1 ∧ L 11 1 = 0 ∧ L 13 1 = 1 ∧ L 15 1 = 1 ∧
    L 16 1 = 0 := by
  rcases values_force_twelve_inlets A L H r values with
    ⟨l0, l1, l3, l4, l5, l7, l8, l9, l11, l13, l15, l16⟩
  exact ⟨l0, l1, second_inlet A L H r values l0 l1,
    l3, l4, l5, l7, l8, l9, l11, l13, l15, l16⟩

/-- Four zero observations recover the full original inlet predicate. -/
theorem four_sparse_inlets_force_full (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (zeros : FourZeroInlets L) :
    Inlets L := by
  have forced := values_force_thirteen_inlets A L H r values
  have l2 : L 2 1 = 0 := forced.2.2.1
  rcases zeros with ⟨l6, l10, l12, l14⟩
  exact sparse_inlets_force_full A L H r values ⟨l2, l6, l10, l12, l14⟩

/-- The original scalar certificate excludes the four-inlet pattern. -/
theorem stencil_excluded_four_sparse (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (zeros : FourZeroInlets L) :
    False :=
  stencil_excluded A L H r values
    (four_sparse_inlets_force_full A L H r values zeros)

#print axioms values_force_thirteen_inlets
#print axioms four_sparse_inlets_force_full
#print axioms stencil_excluded_four_sparse


/-- Three zero observations retained after the conditional inward argument. -/
def ThreeZeroInlets (L : Nat → Nat → Nat) : Prop :=
  L 6 1 = 0 ∧ L 12 1 = 0 ∧ L 14 1 = 0

private theorem low_six_prefix_values (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (l6 : L 6 1 = 0) :
    A 4 2 = 0 ∧ A 5 2 = 3 ∧ L 5 2 = 1 ∧ A 6 2 = 7 ∧
    (A 7 2 = 9 ∨ A 7 2 = 14) ∧ L 7 2 = 1 ∧
    A 8 2 = 9 ∧ L 8 2 = 0 ∧ H 4 2 = 0 ∧ H 5 2 = 0 ∧
    H 6 2 = 0 ∧ H 7 1 = 0 ∧ H 8 2 = 1 := by
  rcases values_force_thirteen_inlets A L H r values with
    ⟨l0, l1, l2, l3, l4, l5, l7, l8, l9, l11, l13, l15, l16⟩
  have a4 : A 4 1 = 0 := values ⟨4, by decide⟩
  have a5 : A 5 1 = 0 := values ⟨5, by decide⟩
  have a6 : A 6 1 = 0 := values ⟨6, by decide⟩
  have a7 : A 7 1 = 7 := values ⟨7, by decide⟩
  have a8 : A 8 1 = 15 := values ⟨8, by decide⟩
  have a9 : A 9 1 = 5 := values ⟨9, by decide⟩
  have h4 : H 4 1 = 0 := by
    have he : H 4 1 = (A 4 1 + H 4 0) / 10 :=
      r.high 4 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 4 (by decide) 0).2.2
    rw [a4] at he
    omega
  have h5 : H 5 1 = 0 := by
    have he : H 5 1 = (A 5 1 + H 5 0) / 10 :=
      r.high 5 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 5 (by decide) 0).2.2
    rw [a5] at he
    omega
  have h6 : H 6 1 = 0 := by
    have he : H 6 1 = (A 6 1 + H 6 0) / 10 :=
      r.high 6 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 6 (by decide) 0).2.2
    rw [a6] at he
    omega
  have h7 : H 7 1 = 0 := by
    have he : H 7 1 = (A 7 1 + H 7 0) / 10 :=
      r.high 7 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 7 (by decide) 0).2.2
    rw [a7] at he
    omega
  have h8 : H 8 1 = 1 := by
    have he : H 8 1 = (A 8 1 + H 8 0) / 10 :=
      r.high 8 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 8 (by decide) 0).2.2
    rw [a8] at he
    omega
  have v4 : A 4 2 = 0 := by
    have he : A 5 1 = (A 4 1 + L 4 1) % 10 + (A 4 2 + H 4 1) % 10 :=
      r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 4 1 = (A 4 2 + L 4 2) / 10 :=
      r.low 4 (by decide) 1 (by decide) (by decide)
    rw [a4, a5, l4, h4] at he
    rw [l4] at hl
    omega
  have v6 : A 6 2 = 7 := by
    have he : A 7 1 = (A 6 1 + L 6 1) % 10 + (A 6 2 + H 6 1) % 10 :=
      r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 6 1 = (A 6 2 + L 6 2) / 10 :=
      r.low 6 (by decide) 1 (by decide) (by decide)
    rw [a6, a7, l6, h6] at he
    rw [l6] at hl
    omega
  have e5 : A 6 2 = (A 5 2 + L 5 2) % 10 + (A 5 2 + H 5 1) % 10 :=
    r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
  have q5 : L 5 1 = (A 5 2 + L 5 2) / 10 :=
    r.low 5 (by decide) 1 (by decide) (by decide)
  have bk5 := (r.bounds 5 (by decide) 2).2.1
  rw [v6, h5] at e5
  rw [l5] at q5
  have v5 : A 5 2 = 3 := by omega
  have k5 : L 5 2 = 1 := by omega
  have v8 : A 8 2 = 9 := by
    have he : A 9 1 = (A 8 1 + L 8 1) % 10 + (A 8 2 + H 8 1) % 10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 8 (by decide) 2).1
    rw [a8, a9, l8, h8] at he
    omega
  have k8 : L 8 2 = 0 := by
    have hl : L 8 1 = (A 8 2 + L 8 2) / 10 :=
      r.low 8 (by decide) 1 (by decide) (by decide)
    rw [l8, v8] at hl
    omega
  have e7 : A 8 2 = (A 7 2 + L 7 2) % 10 + (A 7 2 + H 7 1) % 10 :=
    r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
  have q7 : L 7 1 = (A 7 2 + L 7 2) / 10 :=
    r.low 7 (by decide) 1 (by decide) (by decide)
  have bv7 := (r.bounds 7 (by decide) 2).1
  have bk7 := (r.bounds 7 (by decide) 2).2.1
  rw [v8, h7] at e7
  rw [l7] at q7
  have v7 : A 7 2 = 9 ∨ A 7 2 = 14 := by omega
  have k7 : L 7 2 = 1 := by omega
  have h42 : H 4 2 = 0 := by
    have he : H 4 2 = (A 4 2 + H 4 1) / 10 :=
      r.high 4 (by decide) 2 (by decide) (by decide)
    rw [v4, h4] at he
    omega
  have h52 : H 5 2 = 0 := by
    have he : H 5 2 = (A 5 2 + H 5 1) / 10 :=
      r.high 5 (by decide) 2 (by decide) (by decide)
    rw [v5, h5] at he
    omega
  have h62 : H 6 2 = 0 := by
    have he : H 6 2 = (A 6 2 + H 6 1) / 10 :=
      r.high 6 (by decide) 2 (by decide) (by decide)
    rw [v6, h6] at he
    omega
  have h82 : H 8 2 = 1 := by
    have he : H 8 2 = (A 8 2 + H 8 1) / 10 :=
      r.high 8 (by decide) 2 (by decide) (by decide)
    rw [v8, h8] at he
    omega
  exact ⟨v4, v5, k5, v6, v7, k7, v8, k8, h42, h52, h62, h7, h82⟩

private theorem low_six_prefix_deep (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (l6 : L 6 1 = 0) :
    A 7 2 = 9 ∧ L 7 2 = 1 ∧ A 8 2 = 9 ∧ L 8 2 = 0 ∧
    A 6 3 = 2 ∧ H 6 2 = 0 ∧ H 7 2 = 0 ∧ H 8 2 = 1 := by
  rcases low_six_prefix_values A L H r values l6 with
    ⟨v4, v5, k5, v6, v7cases, k7, v8, k8, h42, h52, h62, h7, h82⟩
  have bk4 := (r.bounds 4 (by decide) 2).2.1
  have bn4 := (r.bounds 4 (by decide) 3).1
  have bj4 := (r.bounds 4 (by decide) 3).2.1
  have bn5 := (r.bounds 5 (by decide) 3).1
  have bj5 := (r.bounds 5 (by decide) 3).2.1
  have bk6 := (r.bounds 6 (by decide) 2).2.1
  have bn6 := (r.bounds 6 (by decide) 3).1
  have bj6 := (r.bounds 6 (by decide) 3).2.1
  have bj7 := (r.bounds 7 (by decide) 3).2.1
  have n4cases : A 4 3 = 3 ∨ A 4 3 = 12 := by
    have he : A 5 2 = (A 4 2 + L 4 2) % 10 + (A 4 3 + H 4 2) % 10 :=
      r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 4 2 = (A 4 3 + L 4 3) / 10 :=
      r.low 4 (by decide) 2 (by decide) (by decide)
    rw [v4, v5, h42] at he
    omega
  have n5upper : A 5 3 ≤ 13 := by
    have he : A 5 3 = (A 4 3 + L 4 3) % 10 + (A 4 4 + H 4 3) % 10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    rcases n4cases with hn | hn
    · rw [hn] at he
      omega
    · rw [hn] at he
      omega
  have v7 : A 7 2 = 9 := by
    rcases v7cases with hv | hv
    · exact hv
    · have n6cases : A 6 3 = 7 ∨ A 6 3 = 16 := by
        have he : A 7 2 = (A 6 2 + L 6 2) % 10 + (A 6 3 + H 6 2) % 10 :=
          r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
        have hl : L 6 2 = (A 6 3 + L 6 3) / 10 :=
          r.low 6 (by decide) 2 (by decide) (by decide)
        rw [v6, hv, h62] at he
        omega
      have e5 : A 6 3 = (A 5 3 + L 5 3) % 10 + (A 5 3 + H 5 2) % 10 :=
        r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
      have q5 : L 5 2 = (A 5 3 + L 5 3) / 10 :=
        r.low 5 (by decide) 2 (by decide) (by decide)
      rw [h52] at e5
      rw [k5] at q5
      have n6 : A 6 3 = 7 := by
        rcases n6cases with hn | hn
        · exact hn
        · rw [hn] at e5
          omega
      rw [n6] at e5
      have n5 : A 5 3 = 13 := by omega
      have j5 : L 5 3 = 1 := by omega
      have n4 : A 4 3 = 3 := by
        rcases n4cases with hn | hn
        · exact hn
        · have he : A 5 3 = (A 4 3 + L 4 3) % 10 + (A 4 4 + H 4 3) % 10 :=
            r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
          rw [hn, n5] at he
          omega
      have h43 : H 4 3 = 0 := by
        have he : H 4 3 = (A 4 3 + H 4 2) / 10 :=
          r.high 4 (by decide) 3 (by decide) (by decide)
        rw [n4, h42] at he
        omega
      have e4 : A 5 3 = (A 4 3 + L 4 3) % 10 + (A 4 4 + H 4 3) % 10 :=
        r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
      have q4 : L 4 3 = (A 4 4 + L 4 4) / 10 :=
        r.low 4 (by decide) 3 (by decide) (by decide)
      have bp4 := (r.bounds 4 (by decide) 4).1
      have bm4 := (r.bounds 4 (by decide) 4).2.1
      rw [n4, n5, h43] at e4
      have j4 : L 4 3 = 1 := by omega
      have p4 : A 4 4 = 9 := by omega
      have m4 : L 4 4 = 1 := by omega
      have h44 : H 4 4 = 0 := by
        have he : H 4 4 = (A 4 4 + H 4 3) / 10 :=
          r.high 4 (by decide) 4 (by decide) (by decide)
        rw [p4, h43] at he
        omega
      have p5upper : A 5 4 ≤ 9 := by
        have he : A 5 4 = (A 4 4 + L 4 4) % 10 + (A 4 5 + H 4 4) % 10 :=
          r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
        rw [p4, m4, h44] at he
        omega
      have q5p : L 5 3 = (A 5 4 + L 5 4) / 10 :=
        r.low 5 (by decide) 3 (by decide) (by decide)
      have bm5 := (r.bounds 5 (by decide) 4).2.1
      rw [j5] at q5p
      have p5 : A 5 4 = 9 := by omega
      have m5 : L 5 4 = 1 := by omega
      have h53 : H 5 3 = 1 := by
        have he : H 5 3 = (A 5 3 + H 5 2) / 10 :=
          r.high 5 (by decide) 3 (by decide) (by decide)
        rw [n5, h52] at he
        omega
      have p6 : A 6 4 = 0 := by
        have he : A 6 4 = (A 5 4 + L 5 4) % 10 + (A 5 4 + H 5 3) % 10 :=
          r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
        rw [p5, m5, h53] at he
        omega
      have h63 : H 6 3 = 0 := by
        have he : H 6 3 = (A 6 3 + H 6 2) / 10 :=
          r.high 6 (by decide) 3 (by decide) (by decide)
        rw [n6, h62] at he
        omega
      have e6 : A 7 3 = (A 6 3 + L 6 3) % 10 + (A 6 4 + H 6 3) % 10 :=
        r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
      have q7 : L 7 2 = (A 7 3 + L 7 3) / 10 :=
        r.low 7 (by decide) 2 (by decide) (by decide)
      rw [n6, p6, h63] at e6
      rw [k7] at q7
      omega
  have n6cases : A 6 3 = 2 ∨ A 6 3 = 11 := by
    have he : A 7 2 = (A 6 2 + L 6 2) % 10 + (A 6 3 + H 6 2) % 10 :=
      r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 6 2 = (A 6 3 + L 6 3) / 10 :=
      r.low 6 (by decide) 2 (by decide) (by decide)
    rw [v6, v7, h62] at he
    omega
  have n6 : A 6 3 = 2 := by
    rcases n6cases with hn | hn
    · exact hn
    · have he : A 6 3 = (A 5 3 + L 5 3) % 10 + (A 5 3 + H 5 2) % 10 :=
        r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
      have hl : L 5 2 = (A 5 3 + L 5 3) / 10 :=
        r.low 5 (by decide) 2 (by decide) (by decide)
      rw [hn, h52] at he
      rw [k5] at hl
      omega
  have h72 : H 7 2 = 0 := by
    have he : H 7 2 = (A 7 2 + H 7 1) / 10 :=
      r.high 7 (by decide) 2 (by decide) (by decide)
    rw [v7, h7] at he
    omega
  exact ⟨v7, k7, v8, k8, n6, h62, h72, h82⟩

/-- The zero inlet at source row6 forces the row10 inlet on the same inward columns. -/
theorem low_six_forces_low_ten (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (l6 : L 6 1 = 0) :
    L 10 1 = 0 := by
  rcases low_six_prefix_deep A L H r values l6 with
    ⟨v7, k7, v8, k8, n6, h62, h72, h82⟩
  rcases values_force_thirteen_inlets A L H r values with
    ⟨l0, l1, l2, l3, l4, l5, l7, l8, l9, l11, l13, l15, l16⟩
  have a9 : A 9 1 = 5 := values ⟨9, by decide⟩
  have a10 : A 10 1 = 11 := values ⟨10, by decide⟩
  have a11 : A 11 1 = 4 := values ⟨11, by decide⟩
  have h9 : H 9 1 = 0 := by
    have he : H 9 1 = (A 9 1 + H 9 0) / 10 :=
      r.high 9 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 9 (by decide) 0).2.2
    rw [a9] at he
    omega
  have h10 : H 10 1 = 1 := by
    have he : H 10 1 = (A 10 1 + H 10 0) / 10 :=
      r.high 10 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 10 (by decide) 0).2.2
    rw [a10] at he
    omega
  have bl10 := (r.bounds 10 (by decide) 1).2.1
  have inlet_cases : L 10 1 = 0 ∨ L 10 1 = 1 := by omega
  rcases inlet_cases with l10 | l10
  · exact l10
  · have v10 : A 10 2 = 11 := by
      have he : A 11 1 = (A 10 1 + L 10 1) % 10 + (A 10 2 + H 10 1) % 10 :=
        r.even 10 (by decide) (by decide) 1 (by decide) (by decide)
      have hl : L 10 1 = (A 10 2 + L 10 2) / 10 :=
        r.low 10 (by decide) 1 (by decide) (by decide)
      have bv := (r.bounds 10 (by decide) 2).1
      have bk := (r.bounds 10 (by decide) 2).2.1
      rw [a10, a11, l10, h10] at he
      rw [l10] at hl
      omega
    have e9 : A 10 2 = (A 9 2 + L 9 2) % 10 + (A 9 2 + H 9 1) % 10 :=
      r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)
    have q9 : L 9 1 = (A 9 2 + L 9 2) / 10 :=
      r.low 9 (by decide) 1 (by decide) (by decide)
    have bv9 := (r.bounds 9 (by decide) 2).1
    have bk9 := (r.bounds 9 (by decide) 2).2.1
    rw [v10, h9] at e9
    rw [l9] at q9
    have v9 : A 9 2 = 15 := by omega
    have k9 : L 9 2 = 1 := by omega
    have n8 : A 8 3 = 5 := by
      have he : A 9 2 = (A 8 2 + L 8 2) % 10 + (A 8 3 + H 8 2) % 10 :=
        r.even 8 (by decide) (by decide) 2 (by decide) (by decide)
      have hl : L 8 2 = (A 8 3 + L 8 3) / 10 :=
        r.low 8 (by decide) 2 (by decide) (by decide)
      rw [v8, k8, v9, h82] at he
      rw [k8] at hl
      omega
    have e7 : A 8 3 = (A 7 3 + L 7 3) % 10 + (A 7 3 + H 7 2) % 10 :=
      r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)
    have q7 : L 7 2 = (A 7 3 + L 7 3) / 10 :=
      r.low 7 (by decide) 2 (by decide) (by decide)
    have bn7 := (r.bounds 7 (by decide) 3).1
    have bj7 := (r.bounds 7 (by decide) 3).2.1
    rw [n8, h72] at e7
    rw [k7] at q7
    have n7 : A 7 3 = 12 := by omega
    have j7 : L 7 3 = 1 := by omega
    have h63 : H 6 3 = 0 := by
      have he : H 6 3 = (A 6 3 + H 6 2) / 10 :=
        r.high 6 (by decide) 3 (by decide) (by decide)
      rw [n6, h62] at he
      omega
    have e6 : A 7 3 = (A 6 3 + L 6 3) % 10 + (A 6 4 + H 6 3) % 10 :=
      r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have q6 : L 6 3 = (A 6 4 + L 6 4) / 10 :=
      r.low 6 (by decide) 3 (by decide) (by decide)
    have bj6 := (r.bounds 6 (by decide) 3).2.1
    have bp6 := (r.bounds 6 (by decide) 4).1
    have bm6 := (r.bounds 6 (by decide) 4).2.1
    rw [n6, n7, h63] at e6
    have j6 : L 6 3 = 1 := by omega
    have p6 : A 6 4 = 9 := by omega
    have m6 : L 6 4 = 1 := by omega
    have h64 : H 6 4 = 0 := by
      have he : H 6 4 = (A 6 4 + H 6 3) / 10 :=
        r.high 6 (by decide) 4 (by decide) (by decide)
      rw [p6, h63] at he
      omega
    have p7upper : A 7 4 ≤ 9 := by
      have he : A 7 4 = (A 6 4 + L 6 4) % 10 + (A 6 5 + H 6 4) % 10 :=
        r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
      rw [p6, m6, h64] at he
      omega
    have q7p : L 7 3 = (A 7 4 + L 7 4) / 10 :=
      r.low 7 (by decide) 3 (by decide) (by decide)
    have bm7 := (r.bounds 7 (by decide) 4).2.1
    rw [j7] at q7p
    have p7 : A 7 4 = 9 := by omega
    have m7 : L 7 4 = 1 := by omega
    have h73 : H 7 3 = 1 := by
      have he : H 7 3 = (A 7 3 + H 7 2) / 10 :=
        r.high 7 (by decide) 3 (by decide) (by decide)
      rw [n7, h72] at he
      omega
    have p8 : A 8 4 = 0 := by
      have he : A 8 4 = (A 7 4 + L 7 4) % 10 + (A 7 4 + H 7 3) % 10 :=
        r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
      rw [p7, m7, h73] at he
      omega
    have h83 : H 8 3 = 0 := by
      have he : H 8 3 = (A 8 3 + H 8 2) / 10 :=
        r.high 8 (by decide) 3 (by decide) (by decide)
      rw [n8, h82] at he
      omega
    have e8 : A 9 3 = (A 8 3 + L 8 3) % 10 + (A 8 4 + H 8 3) % 10 :=
      r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have q9n : L 9 2 = (A 9 3 + L 9 3) / 10 :=
      r.low 9 (by decide) 2 (by decide) (by decide)
    have bj8 := (r.bounds 8 (by decide) 3).2.1
    have bj9 := (r.bounds 9 (by decide) 3).2.1
    rw [n8, p8, h83] at e8
    rw [k9] at q9n
    omega

/-- Three zero observations recover the original seventeen source inlets. -/
theorem three_sparse_inlets_force_full (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (zeros : ThreeZeroInlets L) :
    Inlets L := by
  rcases zeros with ⟨l6, l12, l14⟩
  exact four_sparse_inlets_force_full A L H r values
    ⟨l6, low_six_forces_low_ten A L H r values l6, l12, l14⟩

/-- The original scalar exclusion also excludes the three-inlet pattern. -/
theorem stencil_excluded_three_sparse (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (zeros : ThreeZeroInlets L) :
    False :=
  stencil_excluded A L H r values
    (three_sparse_inlets_force_full A L H r values zeros)

#print axioms low_six_forces_low_ten
#print axioms three_sparse_inlets_force_full
#print axioms stencil_excluded_three_sparse

end UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets
