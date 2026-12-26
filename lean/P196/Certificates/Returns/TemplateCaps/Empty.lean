import P196.Bands.SaturatedEightCycle.ReturnCertificate

/-! REPORT_201 Theorem 201.5a. The literal empty-block graph has no edges,
for all sixteen phases and every trim. The unchanged Boolean certificate
checker therefore cannot accept an entirely empty finite-block cycle. -/

namespace PaperTemplateCaps

open Agent109 Agent109.Cert

def EmptyBlocks (s : State) : Prop := s.B = [] ∧ s.A = [] ∧ s.C = []

theorem empty_low_data (c : Nat) (hc : 1 ≤ c) (hc8 : c ≤ 8) :
    (data c [] [] []).γ = 0 ∧ tOf c + tOf c = 2 * c ∧
      Ar c [] [] [] = [2 * c + 1, 17 - 2 * c] := by
  have hkc : ¬10 ≤ c := by omega
  have hkd : 10 ≤ 18 - c := by omega
  have hk : kOf c = 0 := by simp only [kOf, if_neg hkc]
  have hd : kOf (18 - c) = 1 := by simp only [kOf, if_pos hkd]
  refine ⟨?_, ?_, ?_⟩
  · simp [data, norm, hk]
  · simp only [tOf, hk, Nat.mul_zero, Nat.sub_zero]; omega
  · simp [Ar, data, norm, hk, hd, tOf, u1, u3, zipAdd]
    omega

theorem empty_high_data (c : Nat) (hc : 10 ≤ c) (hc17 : c ≤ 17) :
    (data c [] [] []).γ = 1 ∧ tOf c + tOf c = 2 * (c - 9) ∧
      Br c [] [] [] = [c - 9] := by
  have hk : kOf c = 1 := by simp only [kOf, if_pos hc]
  refine ⟨?_, ?_, ?_⟩
  · simp [data, norm, hk]
  · simp only [tOf, hk, Nat.mul_one]; omega
  · simp [Br, data, norm, hk, u0, zipAdd]
    omega

theorem empty_low_no_interface (c j₁ j₂ : Nat) (hc : 1 ≤ c) (hc8 : c ≤ 8) :
    Ar c [] [] [] ≠ List.replicate j₁ (2 * c) ++ List.replicate j₂ (18 - 2 * c) := by
  intro he
  have hm : 2 * c + 1 ∈ Ar c [] [] [] := by
    rw [(empty_low_data c hc hc8).2.2]
    simp
  rw [he] at hm
  simp only [List.mem_append, List.mem_replicate] at hm
  rcases hm with ⟨_, hh⟩ | ⟨_, hh⟩ <;> omega

theorem empty_high_no_exterior (c j : Nat) (hc : 10 ≤ c) (hc17 : c ≤ 17) :
    Br c [] [] [] ≠ List.replicate j (2 * (c - 9)) := by
  intro he
  rw [(empty_high_data c hc hc17).2.2] at he
  have hl := congrArg List.length he
  simp only [List.length_singleton, List.length_replicate] at hl
  have hj : j = 1 := by omega
  rw [hj, List.replicate_one] at he
  have hs := List.cons.inj he
  omega

/-- The raw exterior and interface equalities alone are incompatible.
No center equation, safety test, period or lower threshold is used. -/
theorem empty_raw_obstruction (c j j₁ j₂ : Nat) (hc : Phase c) :
    ¬(Br c [] [] [] = List.replicate j (tOf c + tOf c) ∧
      Ar c [] [] [] = List.replicate j₁ (tOf c + tOf c) ++
        List.replicate j₂ (18 - (tOf c + tOf c))) := by
  rintro ⟨hB, hA⟩
  by_cases hlo : c ≤ 8
  · rw [(empty_low_data c hc.1 hlo).2.1] at hA
    exact empty_low_no_interface c j₁ j₂ hc.1 hlo hA
  · have hhi : 10 ≤ c := by have hh := hc.2.2; omega
    rw [(empty_high_data c hhi hc.2.1).2.1] at hB
    exact empty_high_no_exterior c j hhi hc.2.1 hB

theorem empty_local_impossible (s s' : State) (L L' : Link)
    (hs : EmptyBlocks s) (hs' : EmptyBlocks s') : ¬LocalOK s s' L L' := by
  rintro ⟨hc, _, _, _, hphase, hB, hA, _⟩
  apply empty_raw_obstruction s.c L.j L.j1 L.j2 hc
  constructor
  · simpa only [hs.1, hs.2.1, hs.2.2, hs'.1, List.nil_append, ← hphase] using hB
  · simpa only [hs.1, hs.2.1, hs.2.2, hs'.2.1, List.append_nil, ← hphase] using hA

theorem accepted_has_nonempty_state (cert : Certificate) (h : check cert = true) :
    ∃ i, i < cert.P ∧ ¬EmptyBlocks (cert.st i) := by
  have hv := check_sound cert h
  have hi : 1 % cert.P < cert.P := Nat.mod_lt _ hv.1
  have hl := hv.2 0 hv.1
  by_cases h0 : EmptyBlocks (cert.st 0)
  · refine ⟨1 % cert.P, hi, ?_⟩
    intro h1
    exact empty_local_impossible _ _ _ _ h0 h1 hl
  · exact ⟨0, hv.1, h0⟩

theorem accepted_has_nonempty_block (cert : Certificate) (h : check cert = true) :
    ∃ i, i < cert.P ∧
      ((cert.st i).B ≠ [] ∨ (cert.st i).A ≠ [] ∨ (cert.st i).C ≠ []) := by
  obtain ⟨i, hi, hn⟩ := accepted_has_nonempty_state cert h
  refine ⟨i, hi, ?_⟩
  by_cases hB : (cert.st i).B = []
  · by_cases hA : (cert.st i).A = []
    · exact Or.inr (Or.inr (fun hC => hn ⟨hB, hA, hC⟩))
    · exact Or.inr (Or.inl hA)
  · exact Or.inl hB

theorem empty_class_rejected (cert : Certificate)
    (he : ∀ i, i < cert.P → EmptyBlocks (cert.st i)) : check cert = false := by
  cases hh : check cert with
  | false => rfl
  | true =>
    obtain ⟨i, hi, hn⟩ := accepted_has_nonempty_state cert hh
    exact False.elim (hn (he i hi))

theorem zero_block_cap_rejected (cert : Certificate)
    (he : ∀ i, i < cert.P → (cert.st i).B.length ≤ 0 ∧
      (cert.st i).A.length ≤ 0 ∧ (cert.st i).C.length ≤ 0) : check cert = false := by
  apply empty_class_rejected cert
  intro i hi
  have hh := he i hi
  exact ⟨List.length_eq_zero_iff.mp (by omega),
    List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩

end PaperTemplateCaps
