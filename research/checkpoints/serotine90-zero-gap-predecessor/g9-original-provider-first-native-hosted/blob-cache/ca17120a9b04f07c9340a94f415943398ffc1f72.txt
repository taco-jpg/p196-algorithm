import P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
import P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Exact next carry states at a SAME-row nonnine exit. General exits retain
the complete FourthNineProfiles; the output9 refinement reuses the prior
four-profile theorem through its unchanged compatibility contract. -/
namespace P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def ExitLowProfile (a b c x y : Nat) : Prop :=
  a / 10 = 1 ∧
  ((a = 12 ∧ b = 4 + x ∧ c = 9 + 2 * x + y ∧ (b + 1) / 10 = 0) ∨
   (a = 13 ∧ b = 6 + x ∧ c = 13 + 2 * x + y ∧
     (b + 1) / 10 = 0 ∧ c / 10 = 1) ∨
   (a = 14 ∧ b = 8 + x ∧ (b + 1) / 10 = x ∧
     ((x = 0 ∧ c = 17 + y ∧ c / 10 = 1) ∨
      (x = 1 ∧ y = 0 ∧ c = 9 ∧ c / 10 = 0))))

def OutputNineExitPorts (a b c lowU lowV lowR x y z : Nat) : Prop :=
  (a = 12 ∧ b = 4 ∧ c = 9 ∧ lowU = 1 ∧ lowV = 0 ∧ lowR = 0 ∧
    x = 0 ∧ y = 0 ∧ z = 1) ∨
  (a = 13 ∧ b = 6 ∧ c = 14 ∧ lowU = 1 ∧ lowV = 0 ∧ lowR = 1 ∧
    x = 0 ∧ y = 1 ∧ z = 1) ∨
  (a = 14 ∧ b = 9 ∧ c = 9 ∧ lowU = 1 ∧ lowV = 1 ∧ lowR = 0 ∧
    x = 1 ∧ y = 0 ∧ z = 1)

theorem fourth_nine_exit_low_profile
    (a b c g x y z : Nat) (hP : FourthNineProfiles a b c g x y z)
    (hExit : a ≠ 9) :
    FourthNineProfiles a b c g x y z ∧ ExitLowProfile a b c x y := by
  have hClass := fourth_nine_classification a b c g x y z hP
  refine ⟨hP, ?_⟩
  rcases hP with ⟨_ha, hx, hy, _hz, _hU, hV, _hR, hUV, hVR, _hRG⟩
  unfold ExitLowProfile
  rcases hClass.1 with h9 | h12 | h13 | h14
  · exact False.elim (hExit h9)
  · subst a
    simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
    have hb : b = 4 + x := by omega
    have hBQ : (b + 1) / 10 = 0 := by omega
    rw [hBQ] at hVR
    have hc : c = 9 + 2 * x + y := by omega
    exact ⟨by decide, Or.inl ⟨rfl, hb, hc, hBQ⟩⟩
  · subst a
    simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
    have hb : b = 6 + x := by omega
    have hBQ : (b + 1) / 10 = 0 := by omega
    rw [hBQ] at hVR
    have hc : c = 13 + 2 * x + y := by omega
    have hCQ : c / 10 = 1 := by omega
    exact ⟨by decide, Or.inr (Or.inl ⟨rfl, hb, hc, hBQ, hCQ⟩)⟩
  · subst a
    simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
    have hb : b = 8 + x := by omega
    have hx01 : x = 0 ∨ x = 1 := by omega
    have hBQ : (b + 1) / 10 = x := by
      rcases hx01 with h0 | h1
      · have hb8 : b = 8 := by omega
        simp only [hb8, h0, Nat.reduceAdd, Nat.reduceDiv]
      · have hb9 : b = 9 := by omega
        simp only [hb9, h1, Nat.reduceAdd, Nat.reduceDiv]
    rw [hBQ] at hVR
    refine ⟨by decide, Or.inr (Or.inr ⟨rfl, hb, hBQ, ?_⟩)⟩
    rcases hx01 with h0 | h1
    · have hc : c = 17 + y := by omega
      exact Or.inl ⟨h0, hc, by omega⟩
    · have hb9 : b = 9 := by omega
      have hy0 : y = 0 := by omega
      have hc9 : c = 9 := by omega
      have hCQ : c / 10 = 0 := by
        simp only [hc9, Nat.reduceDiv]
      exact Or.inr ⟨h1, hy0, hc9, hCQ⟩

theorem neutral_flat_nonnine_next
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L i) (hExit : u i ≠ 9) :
    NeutralFlatState u L i ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     FourthNineProfiles (u i) (v i) (r i) (nextColumns r L i)
       (carry u (L - (i + 1))) (carry v (L - (i + 1)))
       (carry r (L - (i + 1))) ∧
     ExitLowProfile (u i) (v i) (r i)
       (carry u (L - (i + 1))) (carry v (L - (i + 1))) ∧
     carry u (i + 1) = 1 ∧
     carry v (i + 1) = (v i + 1) / 10 ∧
     carry r (i + 1) = r i / 10) := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hP : FourthNineProfiles (u i) (v i) (r i) (nextColumns r L i)
      (carry u (L - (i + 1))) (carry v (L - (i + 1)))
      (carry r (L - (i + 1))) :=
    (neutral_flat_profile u L i hu hi hcU hcV hcR hState).2
  have hLow := fourth_nine_exit_low_profile (u i) (v i) (r i)
    (nextColumns r L i) (carry u (L - (i + 1)))
    (carry v (L - (i + 1))) (carry r (L - (i + 1))) hP hExit
  have hULow : carry u i = 0 := hState.1
  have hVLow : carry v i = 1 := hState.2.1
  have hRLow : carry r i = 0 := hState.2.2.1
  refine ⟨hState, hP, hLow.2, ?_, ?_, ?_⟩
  · change (u i + carry u i) / 10 = 1
    simpa only [hULow, Nat.add_zero] using hLow.2.1
  · change (v i + carry v i) / 10 = (v i + 1) / 10
    rw [hVLow]
  · change (r i + carry r i) / 10 = r i / 10
    rw [hRLow, Nat.add_zero]

theorem neutral_flat_output_nine_exit
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L i) (hExit : u i ≠ 9)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i = 9) :
    NeutralFlatState u L i ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     FourthNineProfiles (u i) (v i) (r i) (nextColumns r L i)
       (carry u (L - (i + 1))) (carry v (L - (i + 1)))
       (carry r (L - (i + 1))) ∧
     OutputNineExitPorts (u i) (v i) (r i)
       (carry u (i + 1)) (carry v (i + 1)) (carry r (i + 1))
       (carry u (L - (i + 1))) (carry v (L - (i + 1)))
       (carry r (L - (i + 1)))) := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hNext := neutral_flat_nonnine_next u L i hu hi hcU hcV hcR hState hExit
  have hP : FourthNineProfiles (u i) (v i) (r i) (nextColumns r L i)
      (carry u (L - (i + 1))) (carry v (L - (i + 1)))
      (carry r (L - (i + 1))) := hNext.2.1
  have hUNext : carry u (i + 1) = 1 := hNext.2.2.2.1
  have hVNext : carry v (i + 1) = (v i + 1) / 10 := hNext.2.2.2.2.1
  have hRNext : carry r (i + 1) = r i / 10 := hNext.2.2.2.2.2
  have hPorts := (output_nine_fourth_ports (u i) (v i) (r i)
    (nextColumns r L i) (carry u (L - (i + 1)))
    (carry v (L - (i + 1))) (carry r (L - (i + 1))) hP hNine).2
  refine ⟨hState, hP, ?_⟩
  unfold OutputNineExitPorts
  rcases hPorts with h9 | h12 | h13 | h14
  · exact False.elim (hExit h9.1)
  · obtain ⟨ha, hb, hc, hx, hy, hz⟩ := h12
    have hVValue : carry v (i + 1) = 0 := by
      simpa only [hb, Nat.reduceAdd, Nat.reduceDiv] using hVNext
    have hRValue : carry r (i + 1) = 0 := by
      simpa only [hc, Nat.reduceDiv] using hRNext
    exact Or.inl ⟨ha, hb, hc, hUNext, hVValue, hRValue, hx, hy, hz⟩
  · obtain ⟨ha, hb, hc, hx, hy, hz⟩ := h13
    have hVValue : carry v (i + 1) = 0 := by
      simpa only [hb, Nat.reduceAdd, Nat.reduceDiv] using hVNext
    have hRValue : carry r (i + 1) = 1 := by
      simpa only [hc, Nat.reduceDiv] using hRNext
    exact Or.inr (Or.inl ⟨ha, hb, hc, hUNext, hVValue, hRValue, hx, hy, hz⟩)
  · obtain ⟨ha, hb, hc, hx, hy, hz⟩ := h14
    have hVValue : carry v (i + 1) = 1 := by
      simpa only [hb, Nat.reduceAdd, Nat.reduceDiv] using hVNext
    have hRValue : carry r (i + 1) = 0 := by
      simpa only [hc, Nat.reduceDiv] using hRNext
    exact Or.inr (Or.inr ⟨ha, hb, hc, hUNext, hVValue, hRValue, hx, hy, hz⟩)


#print axioms fourth_nine_exit_low_profile
#print axioms neutral_flat_nonnine_next
#print axioms neutral_flat_output_nine_exit
end P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
