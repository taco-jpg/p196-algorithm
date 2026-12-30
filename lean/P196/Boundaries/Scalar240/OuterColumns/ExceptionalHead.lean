import P196.Boundaries.Scalar240.OuterColumns.HeadDomains
import P196.Boundaries.Scalar240.OuterColumns.OuterSecond
import P196.Boundaries.Scalar240.OuterColumns.ExceptionalArithmetic

namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase26_ports (t : Nat) (ht : t < 240) (hp : t % 80 = 26) :
    leftLow t (cut t) = 1 ∧
    leftHighDigit t (cut t + 19) = 6 ∧ clock t = 1 ∧ advance t = 0 ∧
    leftLow (t+1) (cut (t+1)) = 0 ∧
    leftHigh (t+1) (cut (t+1)) = 1 ∧ clock (t+1) = 0 ∧ advance (t+1) = 0 ∧
    leftLow (t+2) (cut (t+2)) = 1 ∧
    leftHigh (t+2) (cut (t+2)) = 0 ∧ advance (t+2) = 1 ∧
    headDomain (t+3) = [17] := by
  have hv : t = 26 ∨ t = 106 ∨ t = 186 := by omega
  rcases hv with rfl | rfl | rfl <;> decide

/-- Three actual consecutive edges share all four rows and both carry links.
The left-port facts are checked separately on all three laps. -/
theorem three_edges_exclude_head12 (width t : Nat) (Q₀ Q₁ Q₂ Q₃ : List Nat)
    (ht : t < 240) (hp : t % 80 = 26)
    (h₀ : SecondData width t Q₀ Q₁)
    (h₁ : SecondData width (t+1) Q₁ Q₂)
    (h₂ : SecondData width (t+2) Q₂ Q₃)
    (h₃ : headDigit Q₃ ∈ headDomain (t+3)) :
    headDigit Q₀ ≠ 12 := by
  intro hx₀
  rcases phase26_ports t ht hp with
    ⟨hL₀, hd₀, hg₀, ha₀, hL₁, hH₁, hg₁, ha₁, hL₂, hH₂, ha₂, hdom₃⟩
  have hx₁ : headDigit Q₁ = 9 := by
    simpa [hx₀, hL₀, hg₀, hd₀] using h₀.head_data.nonmoving ha₀
  have hy₁ : secondDigit Q₁ ≤ 12 :=
    defective_phase26_second_bound (secondDigit Q₀) (headHigh t Q₀)
      (secondDigit Q₁) h₀.head_data.carry_le
      (by simpa [hx₀, hL₀, hg₀] using h₀.nonmoving ha₀)
  have hc₁ : headHigh (t+1) Q₁ = 1 := by
    have hh := h₁.head_data.high_exit
    have hb := h₁.head_data.carry_le
    rw [hx₁, hH₁] at hh
    omega
  have hx₂ : headDigit Q₂ = 9 := by
    simpa [hx₁, hL₁, hg₁, hc₁] using h₁.head_data.nonmoving ha₁
  have hlink : (secondDigit Q₁ + secondHigh (t+1) Q₁) / 10 = 1 := by
    simpa [hc₁] using h₁.inward_link.symm
  have hy₂ : secondDigit Q₂ =
      secondDigit Q₁ % 10 + (secondDigit Q₁ + secondHigh (t+1) Q₁) % 10 := by
    simpa [hx₁, hL₁, hg₁] using h₁.nonmoving ha₁
  have hc₂ : headHigh (t+2) Q₂ = 0 := by
    have hh := h₂.head_data.high_exit
    have hb := h₂.head_data.carry_le
    rw [hx₂, hH₂] at hh
    omega
  have hx₃ : headDigit Q₃ = 17 := by simpa [hdom₃] using h₃
  have hfinish : (secondDigit Q₂ + 1) % 10 + 9 = 17 := by
    simpa [hx₂, hL₂, hc₂, hx₃] using (h₂.moving ha₂).symm
  exact defective_phase26_arithmetic_impossible
    (secondDigit Q₁) (secondHigh (t+1) Q₁) (secondDigit Q₂)
    hy₁ h₁.carry_le hlink hy₂ hfinish

/-- Width one contradicts the already-established scalar tail and outer head. -/
theorem caps_width_two (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) : 2 ≤ width := by
  have hp := (caps_head_data width rows h 0 (by decide)).width_pos
  by_cases hw : 2 ≤ width
  · exact hw
  · have hw₁ : width = 1 := by omega
    subst width
    have hh := caps_head_domain 1 rows h 0 (by decide)
    have hd : headDomain 0 = [17] := by decide
    have hh' : headDigit (rows.getD 0 []) = 17 := by simpa [hd] using hh
    have hs := caps_scalar_tail 1 rows h 0 (by decide)
    have hscalar : scalar 0 = 8 := by decide
    have hs' : headDigit (rows.getD 0 []) = 8 := by
      simpa [tailDigit, headDigit, hscalar] using hs
    omega

/-- The full physical checker excludes the phase-26 defect at every width. -/
theorem caps_phase26_head_ne12 (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) (hp : t % 80 = 26) :
    headDigit (rows.getD t []) ≠ 12 := by
  have hw := caps_width_two width rows h
  have ht₃ : t+3 < 240 := by omega
  have hm₀ : (t+1) % 240 = t+1 := Nat.mod_eq_of_lt (by omega)
  have hm₁ : ((t+1)+1) % 240 = t+2 := by omega
  have hm₂ : ((t+2)+1) % 240 = t+3 := by omega
  apply three_edges_exclude_head12 width t (rows.getD t [])
    (rows.getD (t+1) []) (rows.getD (t+2) []) (rows.getD (t+3) []) ht hp
  · simpa only [hm₀] using caps_second_data width rows hw h t ht
  · simpa only [hm₁] using caps_second_data width rows hw h (t+1) (by omega)
  · simpa only [hm₂] using caps_second_data width rows hw h (t+2) (by omega)
  · exact caps_head_domain width rows h (t+3) ht₃

theorem caps_phase26_heads (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) (hp : t % 80 = 26) :
    headDigit (rows.getD t []) = 17 ∧ headDigit (rows.getD (t+1) []) = 14 := by
  have hd := caps_head_domain width rows h t ht
  have hdom : headDomain t = [12, 17] := by simp [headDomain, hp]
  have hor : headDigit (rows.getD t []) = 12 ∨ headDigit (rows.getD t []) = 17 := by
    simpa [hdom] using hd
  have hx := hor.resolve_left (caps_phase26_head_ne12 width rows h t ht hp)
  rcases phase26_ports t ht hp with
    ⟨hL, hd, hg, ha, _⟩
  have he := (caps_head_data width rows h t ht).nonmoving ha
  have hm : (t+1) % 240 = t+1 := Nat.mod_eq_of_lt (by omega)
  have hy : headDigit (rows.getD (t+1) []) = 14 := by
    rw [hm, hx, hL, hg, hd] at he
    exact he
  exact ⟨hx, hy⟩

/-- The actual cap head equals the rooted W20 coefficient everywhere except
the three phase-45 positions.  Their remaining alternatives are 4 and 9. -/
theorem caps_head_bulk_except45 (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) (h45 : t % 80 ≠ 45) :
    headDigit (rows.getD t []) = (leftRow t).getD (cut t % 20) 0 := by
  by_cases h25 : t % 80 = 25
  · have hv : t = 25 ∨ t = 105 ∨ t = 185 := by omega
    have ports : leftLow t (cut t) = 0 ∧ clock t = 0 ∧ advance t = 0 ∧
        (leftRow t).getD (cut t % 20) 0 = 8 := by
      rcases hv with rfl | rfl | rfl <;> decide
    rcases ports with ⟨hL, hg, ha, hb⟩
    have hd := caps_head_domain width rows h t ht
    have hdom : headDomain t = [6, 8] := by simp [headDomain, h25]
    have hor : headDigit (rows.getD t []) = 6 ∨ headDigit (rows.getD t []) = 8 := by
      simpa [hdom] using hd
    have hn := (caps_phase26_heads width rows h (t+1) (by omega) (by omega)).1
    have he := (caps_head_data width rows h t ht).nonmoving ha
    have hc := (caps_head_data width rows h t ht).carry_le
    have hm : (t+1) % 240 = t+1 := Nat.mod_eq_of_lt (by omega)
    rw [hb]
    rcases hor with hx | hx
    · rw [hm, hn, hx, hL, hg] at he
      have he' : 17 = 6 + (6 + headHigh t (rows.getD t [])) % 10 := he
      omega
    · exact hx
  · by_cases h26 : t % 80 = 26
    · have hx := (caps_phase26_heads width rows h t ht h26).1
      have hb : (leftRow t).getD (cut t % 20) 0 = 17 := by
        have hv : t = 26 ∨ t = 106 ∨ t = 186 := by omega
        rcases hv with rfl | rfl | rfl <;> decide
      exact hx.trans hb.symm
    · by_cases h27 : t % 80 = 27
      · have hx := (caps_phase26_heads width rows h (t-1) (by omega) (by omega)).2
        have hm : t-1+1 = t := by omega
        have hb : (leftRow t).getD (cut t % 20) 0 = 14 := by
          have hv : t = 27 ∨ t = 107 ∨ t = 187 := by omega
          rcases hv with rfl | rfl | rfl <;> decide
        rw [hm] at hx
        exact hx.trans hb.symm
      · exact caps_head_eq_bulk_outside_exceptions width rows h t ht h25 h26 h27 h45

#print axioms three_edges_exclude_head12
#print axioms caps_width_two
#print axioms caps_phase26_head_ne12
#print axioms caps_phase26_heads
#print axioms caps_head_bulk_except45
end W20ScalarT240
