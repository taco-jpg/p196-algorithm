import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
Exact growth image of a crop with both endpoints increased by one.
The initial carry can differ on a zero-inlet run of nines; that entire
uniform alternative is retained. Growth changes the image width to K+1
and uses adjacent original columns, not the original nongrowing pairing. -/
namespace P196.Direct196Nongrowth.CorrectedGrowthImage

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BoundaryExtra (K i : Nat) : Nat :=
  if i = 0 ∨ i = K - 1 then 1 else 0

def ZeroNinePrefix (x : Nat → Nat) (r i : Nat) : Prop :=
  carry x r = 0 ∧ ∀ k, k < i → x (r + k) = 9

def CarrySplit (x w : Nat → Nat) (r i : Nat) : Prop :=
  (carry w i = carry x (r + i) ∧ ¬ ZeroNinePrefix x r i) ∨
  (carry w i = 1 ∧ carry x (r + i) = 0 ∧ ZeroNinePrefix x r i)

def GrowthImageTransport (x w : Nat → Nat) (L r K : Nat) : Prop :=
  K + 2 * r = L ∧
  Admissible (K + 1) (nextColumns w K) ∧
  nextWidth w K = K + 1 ∧
  (∀ i, 1 ≤ i → i < K → CarrySplit x w r i) ∧
  nextColumns w K 0 + 10 * carry w 1 = x r + 2 ∧
  nextColumns w K K = nextColumns w K 0 ∧
  (∀ i, 0 < i → i < K →
    nextColumns w K i +
        10 * (carry w (i + 1) + carry w (K - i + 1)) =
      x (r + i) + x (r + (i - 1)) +
        BoundaryExtra K i + BoundaryExtra K (i - 1) +
        carry w i + carry w (K - i)) ∧
  (∀ i, i < K →
    output w i + 10 * carry w (i + 1) + carry x (r + i) =
      output x (r + i) + 10 * carry x ((r + i) + 1) +
        BoundaryExtra K i + carry w i)

private theorem zero_nine_prefix_one (x : Nat → Nat) (r : Nat) :
    ZeroNinePrefix x r 1 ↔ carry x r = 0 ∧ x r = 9 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have h0 := h.2 0 (by decide)
    simpa only [Nat.add_zero] using h0
  · intro h
    refine ⟨h.1, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    simpa only [hk0, Nat.add_zero] using h.2

private theorem zero_nine_prefix_succ (x : Nat → Nat) (r i : Nat) :
    ZeroNinePrefix x r (i + 1) ↔
      ZeroNinePrefix x r i ∧ x (r + i) = 9 := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, h.2 i (by omega)⟩
    intro k hk
    exact h.2 k (by omega)
  · intro h
    refine ⟨h.1.1, ?_⟩
    intro k hk
    by_cases he : k = i
    · simpa only [he] using h.2
    · exact h.1.2 k (by omega)

private theorem corrected_shape_at
    (x w : Nat → Nat) (L r K : Nat)
    (hx : Admissible L x) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : w 0 = x r + 1 ∧ w (K - 1) = x r + 1 ∧
      ∀ i, 0 < i → i < K - 1 → w i = x (r + i))
    (i : Nat) (hi : i < K) :
    w i = x (r + i) + BoundaryExtra K i := by
  by_cases hZero : i = 0
  · subst i
    simpa [BoundaryExtra] using hShape.1
  · by_cases hLast : i = K - 1
    · have hSym := hx.2.2.2.1 r (by omega)
      have hIndex : L - 1 - r = r + i := by omega
      have hX : x (r + i) = x r := by
        simpa only [hIndex] using hSym.symm
      have hW : w i = x r + 1 := by
        simpa only [hLast] using hShape.2.1
      have hExtra : BoundaryExtra K i = 1 := by
        simp [BoundaryExtra, hLast]
      rw [hExtra, hX]
      exact hW
    · have hNeither : ¬ (i = 0 ∨ i = K - 1) := by
        intro h
        rcases h with h | h
        · exact hZero h
        · exact hLast h
      rw [BoundaryExtra, if_neg hNeither, Nat.add_zero]
      exact hShape.2.2 i (by omega) (by omega)

private theorem corrected_prefix_carries
    (x w : Nat → Nat) (L r K : Nat)
    (hx : Admissible L x) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : w 0 = x r + 1 ∧ w (K - 1) = x r + 1 ∧
      ∀ i, 0 < i → i < K - 1 → w i = x (r + i)) :
    ∀ i, 1 ≤ i → i < K → CarrySplit x w r i := by
  have hXR := hx.2.2.1 r (by omega)
  have hLowBit := carry_bounded x L hx.2.2.1 r (by omega)
  intro i
  induction i with
  | zero =>
      intro hi0 _hi
      omega
  | succ i ih =>
      intro _hi0 hi
      by_cases hiZero : i = 0
      · subst i
        change CarrySplit x w r 1
        by_cases hZero : carry x r = 0
        · by_cases hNine : x r = 9
          · refine Or.inr ⟨?_, ?_,
              (zero_nine_prefix_one x r).mpr ⟨hZero, hNine⟩⟩
            · change (w 0 + 0) / 10 = 1
              rw [hShape.1, hNine]
              rfl
            · change (x r + carry x r) / 10 = 0
              rw [hZero, hNine]
              rfl
          · refine Or.inl ⟨?_, ?_⟩
            · change (w 0 + 0) / 10 = (x r + carry x r) / 10
              rw [hShape.1, hZero]
              omega
            · intro hRun
              exact hNine ((zero_nine_prefix_one x r).mp hRun).2
        · have hOne : carry x r = 1 := by omega
          refine Or.inl ⟨?_, ?_⟩
          · change (w 0 + 0) / 10 = (x r + carry x r) / 10
            rw [hShape.1, hOne, Nat.add_zero]
          · intro hRun
            exact hZero hRun.1
      · have hPrevious := ih (by omega) (by omega)
        have hAt := hShape.2.2 i (by omega) (by omega)
        have hBound := hx.2.2.1 (r + i) (by omega)
        rcases hPrevious with ⟨hEqual, hNoRun⟩ | ⟨hCrop, hOriginal, hRun⟩
        · refine Or.inl ⟨?_, ?_⟩
          · change (w i + carry w i) / 10 =
              (x (r + i) + carry x (r + i)) / 10
            rw [hAt, hEqual]
          · intro hNextRun
            exact hNoRun ((zero_nine_prefix_succ x r i).mp hNextRun).1
        · by_cases hNine : x (r + i) = 9
          · refine Or.inr ⟨?_, ?_,
              (zero_nine_prefix_succ x r i).mpr ⟨hRun, hNine⟩⟩
            · change (w i + carry w i) / 10 = 1
              rw [hAt, hCrop, hNine]
              rfl
            · change (x (r + i) + carry x (r + i)) / 10 = 0
              rw [hOriginal, hNine]
              rfl
          · refine Or.inl ⟨?_, ?_⟩
            · change (w i + carry w i) / 10 =
                (x (r + i) + carry x (r + i)) / 10
              rw [hAt, hCrop, hOriginal]
              omega
            · intro hNextRun
              exact hNine ((zero_nine_prefix_succ x r i).mp hNextRun).2

theorem corrected_growth_image_transport
    (x w : Nat → Nat) (L r K : Nat)
    (hx : Admissible L x) (hw : Admissible K w)
    (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : w 0 = x r + 1 ∧ w (K - 1) = x r + 1 ∧
      ∀ i, 0 < i → i < K - 1 → w i = x (r + i))
    (hGrow : carry w K = 1) :
    GrowthImageTransport x w L r K := by
  have hNext : Admissible (K + 1) (nextColumns w K) := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next w K hw
  have hNextWidth : nextWidth w K = K + 1 := by
    simp only [nextWidth, hGrow, Nat.one_ne_zero, if_false]
  have hPrefix := corrected_prefix_carries x w L r K hx hWidth hK hShape
  have hAt := corrected_shape_at x w L r K hx hWidth hK hShape
  have hOuter : nextColumns w K 0 + 10 * carry w 1 = x r + 2 := by
    have h := next_column_overflow_outer w K hw.1 hGrow
    rw [hShape.1] at h
    omega
  have hLast : nextColumns w K K = nextColumns w K 0 := by
    have h := hNext.2.2.2.1 0 (by omega)
    simpa only [Nat.add_sub_cancel, Nat.sub_zero] using h.symm
  refine ⟨hWidth, hNext, hNextWidth, hPrefix, hOuter, hLast, ?_, ?_⟩
  · intro i hi0 hi
    have h := next_column_overflow_interior w K i hi0 hi hw.2.2.2.1 hGrow
    have hCurrent := hAt i hi
    have hPrevious := hAt (i - 1) (by omega)
    rw [hCurrent, hPrevious] at h
    omega
  · intro i hi
    have hW := column_equation w i
    have hX := column_equation x (r + i)
    rw [hAt i hi] at hW
    omega

#print axioms corrected_growth_image_transport
end P196.Direct196Nongrowth.CorrectedGrowthImage
