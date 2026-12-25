import P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules

/-! SOURCE ONLY; independent review and native acceptance pending.
The four observed coefficients 13,6,14,9 force both initially retained
low inlets at rows 0 and 2. The same Rules and the same A,L,H are used.
This needs no assumption on low6, no full eighteen-row Values predicate,
no hidden return, no new stencil search, and no physical realization. -/
namespace UniformSixRelaxationProbe.ThirteenSixFourteenNinePrefix

open EvenFourSixEighteenTurn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Four observed values force the first three inlets and a deeper
initial prefix. In particular the original row0/row2 inlet observations
can be omitted independently of the remaining fourteen values. -/
theorem prefix_forced (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (a0 : A 0 1 = 13) (a1 : A 1 1 = 6)
    (a2 : A 2 1 = 14) (a3 : A 3 1 = 9) :
    L 0 1 = 0 ∧ L 1 1 = 1 ∧ L 2 1 = 0 ∧
    A 0 2 = 2 ∧ A 1 2 = 12 ∧ A 2 2 = 4 ∧
    L 0 2 = 1 ∧ L 1 2 = 0 ∧ A 0 3 = 9 ∧ L 0 3 = 1 := by
  have bh00 : H 0 0 ≤ 1 := (r.bounds 0 (by decide) 0).2.2
  have bh10 : H 1 0 ≤ 1 := (r.bounds 1 (by decide) 0).2.2
  have bh20 : H 2 0 ≤ 1 := (r.bounds 2 (by decide) 0).2.2
  have bl01 : L 0 1 ≤ 1 := (r.bounds 0 (by decide) 1).2.1
  have bl11 : L 1 1 ≤ 1 := (r.bounds 1 (by decide) 1).2.1
  have bl21 : L 2 1 ≤ 1 := (r.bounds 2 (by decide) 1).2.1
  have bl02 : L 0 2 ≤ 1 := (r.bounds 0 (by decide) 2).2.1
  have bl12 : L 1 2 ≤ 1 := (r.bounds 1 (by decide) 2).2.1
  have bl22 : L 2 2 ≤ 1 := (r.bounds 2 (by decide) 2).2.1
  have bl03 : L 0 3 ≤ 1 := (r.bounds 0 (by decide) 3).2.1
  have ba02 : A 0 2 ≤ 18 := (r.bounds 0 (by decide) 2).1
  have ba03 : A 0 3 ≤ 18 := (r.bounds 0 (by decide) 3).1
  have high01 : H 0 1 = (A 0 1 + H 0 0) / 10 :=
    r.high 0 (by decide) 1 (by decide) (by decide)
  have high11 : H 1 1 = (A 1 1 + H 1 0) / 10 :=
    r.high 1 (by decide) 1 (by decide) (by decide)
  have high21 : H 2 1 = (A 2 1 + H 2 0) / 10 :=
    r.high 2 (by decide) 1 (by decide) (by decide)
  rw [a0] at high01
  rw [a1] at high11
  rw [a2] at high21
  have h01 : H 0 1 = 1 := by omega
  have h11 : H 1 1 = 0 := by omega
  have h21 : H 2 1 = 1 := by omega
  have e01 : A 1 1 = (A 0 1 + L 0 1) % 10 +
      (A 0 2 + H 0 1) % 10 :=
    r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
  rw [a0,a1,h01] at e01
  have q01 : L 0 1 = (A 0 2 + L 0 2) / 10 :=
    r.low 0 (by decide) 1 (by decide) (by decide)
  have e11 : A 2 1 = (A 1 1 + L 1 1) % 10 +
      (A 1 1 + H 1 0) % 10 :=
    r.odd 1 (by decide) (by decide) 1 (by decide) (by decide)
  rw [a1,a2] at e11
  have l11 : L 1 1 = 1 := by omega
  have first_cases : (L 0 1 = 0 ∧ A 0 2 = 2) ∨
      (L 0 1 = 1 ∧ A 0 2 = 11) := by
    have hc : L 0 1 = 0 ∨ L 0 1 = 1 := by omega
    rcases hc with h | h
    · left
      constructor
      · exact h
      · rw [h] at e01 q01
        omega
    · right
      constructor
      · exact h
      · rw [h] at e01 q01
        omega
  have e02 : A 1 2 = (A 0 2 + L 0 2) % 10 +
      (A 0 3 + H 0 2) % 10 :=
    r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
  have v1upper : A 1 2 ≤ 12 := by
    rcases first_cases with hc | hc
    · rw [hc.2] at e02
      omega
    · rw [hc.2] at e02
      omega
  have q11 : L 1 1 = (A 1 2 + L 1 2) / 10 :=
    r.low 1 (by decide) 1 (by decide) (by decide)
  rw [l11] at q11
  have v1lower : 9 ≤ A 1 2 := by omega
  have e12 : A 2 2 = (A 1 2 + L 1 2) % 10 +
      (A 1 2 + H 1 1) % 10 :=
    r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
  rw [h11] at e12
  have v1cases : A 1 2 = 9 ∨ A 1 2 = 10 ∨
      A 1 2 = 11 ∨ A 1 2 = 12 := by omega
  have v2upper : A 2 2 ≤ 9 := by
    rcases v1cases with hv | hv | hv | hv
    · rw [hv] at q11 e12
      omega
    · rw [hv] at e12
      omega
    · rw [hv] at e12
      omega
    · rw [hv] at e12
      omega
  have e21 : A 3 1 = (A 2 1 + L 2 1) % 10 +
      (A 2 2 + H 2 1) % 10 :=
    r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
  rw [a2,a3,h21] at e21
  have q21 : L 2 1 = (A 2 2 + L 2 2) / 10 :=
    r.low 2 (by decide) 1 (by decide) (by decide)
  have l21 : L 2 1 = 0 := by
    have hc : L 2 1 = 0 ∨ L 2 1 = 1 := by omega
    rcases hc with h | h
    · exact h
    · rw [h] at q21 e21
      have hv : A 2 2 = 9 := by omega
      rw [hv] at e21
      omega
  have v2 : A 2 2 = 4 := by
    rw [l21] at e21
    omega
  have v1_exact : A 1 2 = 12 ∧ L 1 2 = 0 := by
    rw [v2] at e12
    rcases v1cases with hv | hv | hv | hv
    · rw [hv] at q11 e12
      omega
    · rw [hv] at e12
      omega
    · rw [hv] at e12
      omega
    · rw [hv] at e12
      exact ⟨hv,by omega⟩
  have first_exact : L 0 1 = 0 ∧ A 0 2 = 2 := by
    rcases first_cases with hc | hc
    · exact hc
    · rw [v1_exact.1,hc.2] at e02
      omega
  have high02 : H 0 2 = (A 0 2 + H 0 1) / 10 :=
    r.high 0 (by decide) 2 (by decide) (by decide)
  rw [first_exact.2,h01] at high02
  have h02 : H 0 2 = 0 := by omega
  rw [v1_exact.1,first_exact.2,h02] at e02
  have l02 : L 0 2 = 1 := by omega
  have v03 : A 0 3 = 9 := by omega
  have q02 : L 0 2 = (A 0 3 + L 0 3) / 10 :=
    r.low 0 (by decide) 2 (by decide) (by decide)
  rw [l02,v03] at q02
  have l03 : L 0 3 = 1 := by omega
  exact ⟨first_exact.1,l11,l21,first_exact.2,v1_exact.1,v2,
    l02,v1_exact.2,v03,l03⟩

#print axioms prefix_forced

end UniformSixRelaxationProbe.ThirteenSixFourteenNinePrefix
