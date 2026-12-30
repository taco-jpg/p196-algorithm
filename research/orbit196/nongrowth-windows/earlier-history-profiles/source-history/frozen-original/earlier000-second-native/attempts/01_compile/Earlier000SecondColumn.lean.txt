import P196.Foundations.LychrelDigitSums

/-!
Complete second-column cover for the SAME earlier000 physical clock.
The three images are nongrowing, U0=1, and the last head is 10 or 11.
The eight factored rows retain all inward reflected bits. They are
necessary conditions for arbitrary admissible tails, not realizability
claims or a first-hit exclusion. No second-column value is assumed.
-/
namespace P196.Direct196Nongrowth.Earlier000SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Values a,b,c,s,d are U1,V1,R1,G0,G1; x,y,z are the reflected ports at2. -/
def SecondEquations (a b c s d x y z : Nat) : Prop :=
  x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
  a + x ≤ 9 ∧ b = 2 * a + x ∧
  1 = (b + y) / 10 ∧
  c + 10 * (b / 10 + 1) = 2 * b + y ∧
  s = 10 + (c + z) / 10 ∧
  d + 10 * (c / 10 + (c + z) / 10) = 2 * c + z

/-- Complete eight-row factored cover. Unfixed x,y,z remain bounded bits. -/
def SecondProfiles (a b c s d x y z : Nat) : Prop :=
  x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
  ((a = 4 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 1 ∧
      s = 10 + z ∧ d + 9 * z = 18) ∨
   (a = 5 ∧ b = 10 + x ∧ c = 2 * x + y ∧
      s = 10 ∧ d = 4 * x + 2 * y + z) ∨
   (a = 6 ∧ b = 12 + x ∧ c = 4 + 2 * x + y ∧
      s = 10 ∧ d = 8 + 4 * x + 2 * y + z) ∨
   (a = 7 ∧ b = 14 ∧ c = 8 ∧ x = 0 ∧ y = 0 ∧
      s = 10 ∧ d = 16 + z) ∨
   (a = 7 ∧ b = 14 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧
      s = 10 + z ∧ d + 9 * z = 18) ∨
   (a = 7 ∧ b = 15 ∧ c = 10 + y ∧ x = 1 ∧
      s = 11 ∧ d = 2 * y + z) ∨
   (a = 8 ∧ b = 16 + x ∧ c = 12 + 2 * x + y ∧
      s = 11 ∧ d = 4 + 4 * x + 2 * y + z) ∨
   (a = 9 ∧ b = 18 ∧ c = 16 + y ∧ x = 0 ∧
      s = 11 ∧ d = 12 + 2 * y + z))

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

private theorem one_lt (L : Nat) (hL : 2 ≤ L) : 1 < L := by omega

private theorem double_sub (L : Nat) : L - 1 - 1 = L - 2 := by omega

private theorem head_v_small (v x : Nat) (hx : x ≤ 1) (hv : v = 2 + x) :
    v ≤ 3 ∧ v / 10 = 0 := by omega

private theorem head_r_low (v r y : Nat) (hv : v ≤ 3) (hy : y ≤ 1)
    (hr : r = 2 * v + y) : r / 10 = 0 := by omega

private theorem head_last (r s z : Nat) (hz : z ≤ 1)
    (he : s = 2 * r + z) (hs : s = 10 ∨ s = 11) :
    r = 5 ∧ s = 10 + z := by omega

private theorem head_middle (v x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hv : v = 2 + x) (hr : 5 = 2 * v + y) :
    v = 2 ∧ x = 0 ∧ y = 1 := by omega

private theorem head_back (s z : Nat) (he : s = 10 + z) :
    z = s - 10 := by omega

private theorem zero_window (a x : Nat) (he : 0 = (a + x) / 10) :
    a + x ≤ 9 ∧ a / 10 = 0 := by omega

private theorem source_choices (a b x y : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (ha : a + x ≤ 9)
    (hb : b = 2 * a + x) (hw : 1 = (b + y) / 10) :
    (a = 4 ∧ b = 9 ∧ x = 1 ∧ y = 1) ∨
    (a = 5 ∧ b = 10 + x) ∨
    (a = 6 ∧ b = 12 + x) ∨
    (a = 7 ∧ b = 14 + x) ∨
    (a = 8 ∧ b = 16 + x) ∨
    (a = 9 ∧ b = 18 ∧ x = 0) := by
  by_cases h4 : a = 4
  · exact Or.inl ⟨h4, by omega, by omega, by omega⟩
  · by_cases h5 : a = 5
    · exact Or.inr (Or.inl ⟨h5, by omega⟩)
    · by_cases h6 : a = 6
      · exact Or.inr (Or.inr (Or.inl ⟨h6, by omega⟩))
      · by_cases h7 : a = 7
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by omega⟩)))
        · by_cases h8 : a = 8
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, by omega⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by omega, by omega, by omega⟩))))

private theorem offset_bounds (base x : Nat)
    (hl : 10 ≤ base) (hu : base ≤ 17) (hx : x ≤ 1) :
    10 ≤ base + x ∧ base + x ≤ 18 := by omega

private theorem middle_first_nine (c y : Nat) (hy : y = 1)
    (he : c + 10 * (9 / 10 + 1) = 2 * 9 + y) : c = 9 := by
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at he
  omega

private theorem middle_high (b c y : Nat)
    (hl : 10 ≤ b) (hu : b ≤ 18)
    (he : c + 10 * (b / 10 + 1) = 2 * b + y) :
    c + 20 = 2 * b + y := by
  have hb : b / 10 = 1 := by omega
  simpa only [hb, Nat.reduceAdd, Nat.reduceMul] using he

private theorem middle_five (c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (he : c + 20 = 2 * (10 + x) + y) :
    c = 2 * x + y ∧ c ≤ 3 := by omega

private theorem middle_six (c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (he : c + 20 = 2 * (12 + x) + y) :
    c = 4 + 2 * x + y ∧ c ≤ 7 := by omega

private theorem middle_fourteen (c y : Nat)
    (he : c + 20 = 2 * 14 + y) : c = 8 + y := by omega

private theorem middle_fifteen (c y : Nat) (hy : y ≤ 1)
    (he : c + 20 = 2 * 15 + y) :
    c = 10 + y ∧ 10 ≤ c ∧ c ≤ 11 := by omega

private theorem middle_eight (c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (he : c + 20 = 2 * (16 + x) + y) :
    c = 12 + 2 * x + y ∧ 10 ≤ c ∧ c ≤ 15 := by omega

private theorem middle_nine (c y : Nat) (hy : y ≤ 1)
    (he : c + 20 = 2 * 18 + y) :
    c = 16 + y ∧ 10 ≤ c ∧ c ≤ 17 := by omega

private theorem weaken_three (c : Nat) (hc : c ≤ 3) : c ≤ 8 := by omega
private theorem weaken_seven (c : Nat) (hc : c ≤ 7) : c ≤ 8 := by omega
private theorem weaken_eleven (c : Nat) (hc : c ≤ 11) : c ≤ 17 := by omega
private theorem weaken_fifteen (c : Nat) (hc : c ≤ 15) : c ≤ 17 := by omega

private theorem last_low (c s d z : Nat) (hc : c ≤ 8) (hz : z ≤ 1)
    (hs : s = 10 + (c + z) / 10)
    (hd : d + 10 * (c / 10 + (c + z) / 10) = 2 * c + z) :
    s = 10 ∧ d = 2 * c + z := by
  have h0 : c / 10 = 0 := by omega
  have h1 : (c + z) / 10 = 0 := by omega
  rw [h0, h1] at hd
  rw [h1] at hs
  constructor <;> omega

private theorem last_nine (s d z : Nat) (hz : z ≤ 1)
    (hs : s = 10 + (9 + z) / 10)
    (hd : d + 10 * (9 / 10 + (9 + z) / 10) = 2 * 9 + z) :
    s = 10 + z ∧ d + 9 * z = 18 := by
  have h1 : (9 + z) / 10 = z := by omega
  rw [h1] at hs hd
  simp only [Nat.reduceDiv, Nat.reduceMul] at hd
  constructor <;> omega

private theorem last_high (c s d z : Nat)
    (hl : 10 ≤ c) (hu : c ≤ 17) (hz : z ≤ 1)
    (hs : s = 10 + (c + z) / 10)
    (hd : d + 10 * (c / 10 + (c + z) / 10) = 2 * c + z) :
    s = 11 ∧ d + 20 = 2 * c + z := by
  have h0 : c / 10 = 1 := by omega
  have h1 : (c + z) / 10 = 1 := by omega
  rw [h0, h1] at hd
  rw [h1] at hs
  constructor <;> omega

private theorem five_output (d x y z : Nat)
    (he : d = 2 * (2 * x + y) + z) :
    d = 4 * x + 2 * y + z := by omega

private theorem six_output (d x y z : Nat)
    (he : d = 2 * (4 + 2 * x + y) + z) :
    d = 8 + 4 * x + 2 * y + z := by omega

private theorem seven_high_output (d y z : Nat)
    (he : d + 20 = 2 * (10 + y) + z) :
    d = 2 * y + z := by omega

private theorem eight_output (d x y z : Nat)
    (he : d + 20 = 2 * (12 + 2 * x + y) + z) :
    d = 4 + 4 * x + 2 * y + z := by omega

private theorem nine_output (d y z : Nat)
    (he : d + 20 = 2 * (16 + y) + z) :
    d = 12 + 2 * y + z := by omega

private theorem scalar_profiles (a b c s d x y z : Nat)
    (hE : SecondEquations a b c s d x y z) :
    SecondProfiles a b c s d x y z := by
  obtain ⟨hx, hy, hz, ha, hb, hw, hc, hs, hd⟩ := hE
  have hChoices := source_choices a b x y hx hy ha hb hw
  refine ⟨hx, hy, hz, ?_⟩
  rcases hChoices with ⟨ha4, hb9, hx1, hy1⟩ | ⟨ha5, hb10⟩ |
    ⟨ha6, hb12⟩ | ⟨ha7, hb14⟩ | ⟨ha8, hb16⟩ | ⟨ha9, hb18, hx0⟩
  · have hc9 := middle_first_nine c y hy1 (by simpa only [hb9] using hc)
    have hLast := last_nine s d z hz
      (by simpa only [hc9] using hs) (by simpa only [hc9] using hd)
    exact Or.inl ⟨ha4, hb9, hc9, hx1, hy1, hLast.1, hLast.2⟩
  · have hBounds := offset_bounds 10 x (by decide) (by decide) hx
    have hMid := middle_high (10 + x) c y hBounds.1 hBounds.2
      (by simpa only [hb10] using hc)
    obtain ⟨hcEq, hcSmall⟩ := middle_five c x y hx hy hMid
    have hLast := last_low c s d z (weaken_three c hcSmall) hz hs hd
    have hOut := five_output d x y z (by simpa only [hcEq] using hLast.2)
    exact Or.inr (Or.inl ⟨ha5, hb10, hcEq, hLast.1, hOut⟩)
  · have hBounds := offset_bounds 12 x (by decide) (by decide) hx
    have hMid := middle_high (12 + x) c y hBounds.1 hBounds.2
      (by simpa only [hb12] using hc)
    obtain ⟨hcEq, hcSmall⟩ := middle_six c x y hx hy hMid
    have hLast := last_low c s d z (weaken_seven c hcSmall) hz hs hd
    have hOut := six_output d x y z (by simpa only [hcEq] using hLast.2)
    exact Or.inr (Or.inr (Or.inl ⟨ha6, hb12, hcEq, hLast.1, hOut⟩))
  · rcases bit_cases x hx with hx0 | hx1
    · have hb : b = 14 := by simpa only [hx0, Nat.add_zero] using hb14
      have hMid := middle_high 14 c y (by decide) (by decide)
        (by simpa only [hb] using hc)
      have hcEq := middle_fourteen c y hMid
      rcases bit_cases y hy with hy0 | hy1
      · have hc8 : c = 8 := by simpa only [hy0, Nat.add_zero] using hcEq
        have hLast := last_low 8 s d z (by decide) hz
          (by simpa only [hc8] using hs) (by simpa only [hc8] using hd)
        have hOut : d = 16 + z := by simpa only [Nat.reduceMul] using hLast.2
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ha7, hb, hc8, hx0, hy0, hLast.1, hOut⟩)))
      · have hc9 : c = 9 := by simpa only [hy1, Nat.reduceAdd] using hcEq
        have hLast := last_nine s d z hz
          (by simpa only [hc9] using hs) (by simpa only [hc9] using hd)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ha7, hb, hc9, hx0, hy1, hLast.1, hLast.2⟩))))
    · have hb : b = 15 := by simpa only [hx1, Nat.reduceAdd] using hb14
      have hMid := middle_high 15 c y (by decide) (by decide)
        (by simpa only [hb] using hc)
      obtain ⟨hcEq, hcLow, hcHigh⟩ := middle_fifteen c y hy hMid
      have hLast := last_high c s d z hcLow (weaken_eleven c hcHigh) hz hs hd
      have hOut := seven_high_output d y z (by simpa only [hcEq] using hLast.2)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha7, hb, hcEq, hx1, hLast.1, hOut⟩)))))
  · have hBounds := offset_bounds 16 x (by decide) (by decide) hx
    have hMid := middle_high (16 + x) c y hBounds.1 hBounds.2
      (by simpa only [hb16] using hc)
    obtain ⟨hcEq, hcLow, hcHigh⟩ := middle_eight c x y hx hy hMid
    have hLast := last_high c s d z hcLow (weaken_fifteen c hcHigh) hz hs hd
    have hOut := eight_output d x y z (by simpa only [hcEq] using hLast.2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ha8, hb16, hcEq, hLast.1, hOut⟩))))))
  · have hMid := middle_high 18 c y (by decide) (by decide)
      (by simpa only [hb18] using hc)
    obtain ⟨hcEq, hcLow, hcHigh⟩ := middle_nine c y hy hMid
    have hLast := last_high c s d z hcLow hcHigh hz hs hd
    have hOut := nine_output d y z (by simpa only [hcEq] using hLast.2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ha9, hb18, hcEq, hx0, hLast.1, hOut⟩))))))

private theorem crossing_not_ten_nine (s d z : Nat)
    (hs : s = 10 + z) (hd : d + 9 * z = 18)
    (hTen : s = 10) (hNine : d = 9) : False := by omega

private theorem five_not_nine (x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (he : 9 = 4 * x + 2 * y + z) : False := by omega

private theorem six_nine_bits (x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (he : 9 = 8 + 4 * x + 2 * y + z) :
    x = 0 ∧ y = 0 ∧ z = 1 := by omega

private theorem sixteen_not_nine (z : Nat)
    (he : 9 = 16 + z) : False := by omega

private theorem profile_ten_nine (a b c s d x y z : Nat)
    (hP : SecondProfiles a b c s d x y z) (hTen : s = 10) (hNine : d = 9) :
    a = 6 ∧ b = 12 ∧ c = 4 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  obtain ⟨hx, hy, hz, hRows⟩ := hP
  rcases hRows with h4 | h5 | h6 | h70 | h79 | h71 | h8 | h9
  · obtain ⟨_, _, _, _, _, hs, hd⟩ := h4
    exact False.elim (crossing_not_ten_nine s d z hs hd hTen hNine)
  · obtain ⟨_, _, _, _, hd⟩ := h5
    exact False.elim (five_not_nine x y z hx hy hz (by simpa only [hNine] using hd))
  · obtain ⟨ha, hb, hc, _, hd⟩ := h6
    obtain ⟨hx0, hy0, hz1⟩ :=
      six_nine_bits x y z hx hy hz (by simpa only [hNine] using hd)
    exact ⟨ha, by simpa only [hx0, Nat.add_zero] using hb,
      by simpa only [hx0, hy0, Nat.mul_zero, Nat.add_zero] using hc,
      hx0, hy0, hz1⟩
  · obtain ⟨_, _, _, _, _, _, hd⟩ := h70
    exact False.elim (sixteen_not_nine z (by simpa only [hNine] using hd))
  · obtain ⟨_, _, _, _, _, hs, hd⟩ := h79
    exact False.elim (crossing_not_ten_nine s d z hs hd hTen hNine)
  · obtain ⟨_, _, _, _, hs, _⟩ := h71
    exact False.elim ((by decide : (10 : Nat) ≠ 11) (hTen.symm.trans hs))
  · obtain ⟨_, _, _, hs, _⟩ := h8
    exact False.elim ((by decide : (10 : Nat) ≠ 11) (hTen.symm.trans hs))
  · obtain ⟨_, _, _, _, hs, _⟩ := h9
    exact False.elim ((by decide : (10 : Nat) ≠ 11) (hTen.symm.trans hs))

/-- Complete raw000 result. All three images and all ports are on the SAME row. -/
theorem physical000_second_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    v 0 = 2 ∧ r 0 = 5 ∧
    carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = g 0 - 10 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
    carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
    0 = (u 1 + carry u (L - 2)) / 10 ∧
    1 = (v 1 + carry v (L - 2)) / 10 ∧
    g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
    SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  change g 0 = 10 ∨ g 0 = 11 at hG
  have h1 : 1 < L := one_lt L hL
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have huLow : carry u 1 = 0 := by simp only [carry, hu0]
  have huBack := carry_bounded u L hu.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hvBack := carry_bounded v L hv.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hrBack := carry_bounded r L hr.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hvOuter := next_column_no_overflow u L 0 hu.1 hu.2.2.2.1 hcU
  have hvOuter' : v 0 = 2 + carry u (L - 1) := by
    change v 0 + 10 * (carry u 1 + carry u L) =
      2 * u 0 + carry u 0 + carry u (L - 1) at hvOuter
    simpa only [huLow, hcU, hu0, show carry u 0 = 0 from rfl,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.reduceMul] using hvOuter
  have hvSmall := head_v_small (v 0) (carry u (L - 1)) huBack hvOuter'
  have hvLow : carry v 1 = 0 := by
    simpa only [carry, Nat.add_zero] using hvSmall.2
  have hrOuter := next_column_no_overflow v L 0 hv.1 hv.2.2.2.1 hcV
  have hrOuter' : r 0 = 2 * v 0 + carry v (L - 1) := by
    change r 0 + 10 * (carry v 1 + carry v L) =
      2 * v 0 + carry v 0 + carry v (L - 1) at hrOuter
    simpa only [hvLow, hcV, show carry v 0 = 0 from rfl,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hrOuter
  have hrDiv := head_r_low (v 0) (r 0) (carry v (L - 1)) hvSmall.1 hvBack hrOuter'
  have hrLow : carry r 1 = 0 := by
    simpa only [carry, Nat.add_zero] using hrDiv
  have hgOuter := next_column_no_overflow r L 0 hr.1 hr.2.2.2.1 hcR
  have hgOuter' : g 0 = 2 * r 0 + carry r (L - 1) := by
    change g 0 + 10 * (carry r 1 + carry r L) =
      2 * r 0 + carry r 0 + carry r (L - 1) at hgOuter
    simpa only [hrLow, hcR, show carry r 0 = 0 from rfl,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hgOuter
  obtain ⟨hr0, hg0⟩ := head_last (r 0) (g 0) (carry r (L - 1))
    hrBack hgOuter' hG
  have hrFive : 5 = 2 * v 0 + carry v (L - 1) := by
    simpa only [hr0] using hrOuter'
  obtain ⟨hv0, huBackZero, hvBackOne⟩ :=
    head_middle (v 0) (carry u (L - 1)) (carry v (L - 1))
      huBack hvBack hvOuter' hrFive
  have hrBackHead := head_back (g 0) (carry r (L - 1)) hg0
  have huHigh := (folded_carry_transition u L 1 h1 hu.2.2.2.1).2
  have hvHigh := (folded_carry_transition v L 1 h1 hv.2.2.2.1).2
  have hrHigh := (folded_carry_transition r L 1 h1 hr.2.2.2.1).2
  have huHigh' : 0 = (u 1 + carry u (L - 2)) / 10 := by
    simpa only [double_sub L, huBackZero] using huHigh
  have hvHigh' : 1 = (v 1 + carry v (L - 2)) / 10 := by
    simpa only [double_sub L, hvBackOne] using hvHigh
  have hrHigh' : carry r (L - 1) = (r 1 + carry r (L - 2)) / 10 := by
    simpa only [double_sub L] using hrHigh
  have huWindow := zero_window (u 1) (carry u (L - 2)) huHigh'
  have hu2 : carry u 2 = 0 := by
    rw [carry, huLow, Nat.add_zero]
    exact huWindow.2
  have hv2 : carry v 2 = v 1 / 10 := by rw [carry, hvLow, Nat.add_zero]
  have hr2 : carry r 2 = r 1 / 10 := by rw [carry, hrLow, Nat.add_zero]
  have hv1eq := next_column_no_overflow u L 1 h1 hu.2.2.2.1 hcU
  have hv1eq' : v 1 = 2 * u 1 + carry u (L - 2) := by
    change v 1 + 10 * (carry u 2 + carry u (L - 1)) =
      2 * u 1 + carry u 1 + carry u (L - 1 - 1) at hv1eq
    simpa only [double_sub L, hu2, huBackZero, huLow,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hv1eq
  have hr1eq := next_column_no_overflow v L 1 h1 hv.2.2.2.1 hcV
  have hr1eq' : r 1 + 10 * (v 1 / 10 + 1) =
      2 * v 1 + carry v (L - 2) := by
    change r 1 + 10 * (carry v 2 + carry v (L - 1)) =
      2 * v 1 + carry v 1 + carry v (L - 1 - 1) at hr1eq
    simpa only [double_sub L, hv2, hvBackOne, hvLow, Nat.add_zero] using hr1eq
  have hg0' : g 0 = 10 + (r 1 + carry r (L - 2)) / 10 := by
    simpa only [hrHigh'] using hg0
  have hg1eq := next_column_no_overflow r L 1 h1 hr.2.2.2.1 hcR
  have hg1eq' : g 1 + 10 * (r 1 / 10 + (r 1 + carry r (L - 2)) / 10) =
      2 * r 1 + carry r (L - 2) := by
    change g 1 + 10 * (carry r 2 + carry r (L - 1)) =
      2 * r 1 + carry r 1 + carry r (L - 1 - 1) at hg1eq
    simpa only [double_sub L, hr2, hrHigh', hrLow, Nat.add_zero] using hg1eq
  have hx := carry_bounded u L hu.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hy := carry_bounded v L hv.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hz := carry_bounded r L hr.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hE : SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) :=
    ⟨hx, hy, hz, huWindow.1, hv1eq', hvHigh', hr1eq', hg0', hg1eq'⟩
  have hWU : nextWidth u L = L := by simp only [nextWidth, hcU, if_true]
  have hWV : nextWidth v L = L := by simp only [nextWidth, hcV, if_true]
  have hWR : nextWidth r L = L := by simp only [nextWidth, hcR, if_true]
  exact ⟨hv0, hr0, huLow, hvLow, hrLow, huBackZero, hvBackOne, hrBackHead,
    hWU, hWV, hWR, hu2, hv2, hr2, huHigh', hvHigh', hg0', hE,
    scalar_profiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) hE⟩

/-- The head10/G1=9 specialization is unique; no third-column assertion is made. -/
theorem physical000_ten_nine_profile
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9) :
    let v := nextColumns u L
    let r := nextColumns v L
    u 1 = 6 ∧ v 1 = 12 ∧ r 1 = 4 ∧
    carry u (L - 2) = 0 ∧ carry v (L - 2) = 0 ∧ carry r (L - 2) = 1 ∧
    carry u 2 = 0 ∧ carry v 2 = 1 ∧ carry r 2 = 0 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change g 0 = 10 at hG
  change g 1 = 9 at hG1
  have hWhole := physical000_second_profiles u L hu hL hu0 hcU hcV hcR (Or.inl hG)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hu2, hv2, hr2, _, _, _, _, hP⟩ := hWhole
  obtain ⟨hu1, hv1, hr1, hx, hy, hz⟩ :=
    profile_ten_nine (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) hP hG hG1
  exact ⟨hu1, hv1, hr1, hx, hy, hz, hu2,
    by simpa only [hv1, Nat.reduceDiv] using hv2,
    by simpa only [hr1, Nat.reduceDiv] using hr2⟩

#print axioms SecondEquations
#print axioms SecondProfiles
#print axioms physical000_second_profiles
#print axioms physical000_ten_nine_profile

end P196.Direct196Nongrowth.Earlier000SecondColumn
