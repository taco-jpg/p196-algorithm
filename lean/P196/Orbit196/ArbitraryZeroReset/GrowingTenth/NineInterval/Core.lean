import P196.Foundations.LychrelDigitSums

/-!
A translated joint carry obstruction for one growing edge into Z, the growing
edge Z -> R, and four nongrowing edges R -> P -> V -> W -> H.
The proof uses both exact quotient recurrences at every supplied cell.
No finite word, clock, predecessor selector, or occurrence assertion is used.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Overflow.AZeroGrowingTenthNineIntervalCore
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def GrowingCell (z x y a h l b c : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ h ≤ 1 ∧ l ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
  l = (x + a) / 10 ∧ b = (x + h) / 10 ∧ c = (z + b) / 10 ∧
  y + 10 * (l + c) = x + z + a + b

private theorem growing_cell (p q : Nat → Nat) (J i : Nat)
    (ha : Admissible J p) (hc : DecimalDigits.carry p J = 1)
    (hj : ∀ k, k < J + 1 → nextColumns p J k = q k)
    (hi0 : 0 < i) (hi : i < J) :
    GrowingCell (p (i - 1)) (p i) (q i)
      (DecimalDigits.carry p i) (DecimalDigits.carry p (J - 1 - i))
      (DecimalDigits.carry p (i + 1)) (DecimalDigits.carry p (J - i))
      (DecimalDigits.carry p (J - i + 1)) := by
  have hb := carry_bounded p J ha.2.2.1
  have ht := folded_carry_transition p J i hi ha.2.2.2.1
  have hp := (folded_carry_transition p J (i - 1) (by omega) ha.2.2.2.1).2
  rw [show J - (i - 1) = J - i + 1 by omega,
    show J - 1 - (i - 1) = J - i by omega] at hp
  have he := next_column_overflow_interior p J i hi0 hi ha.2.2.2.1 hc
  rw [hj i (by omega)] at he
  exact ⟨ha.2.2.1 i hi,hb i (by omega),hb (J - 1 - i) (by omega),
    hb (i + 1) (by omega),hb (J - i) (by omega),hb (J - i + 1) (by omega),
    ht.1,ht.2,hp,he⟩

private theorem quotient_ten_interval (x c : Nat)
    (hc : c = x / 10) : 10 * c ≤ x ∧ x ≤ 10 * c + 9 := by
  constructor <;> omega

private def GrowingLinear (z x y a h l b c : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ h ≤ 1 ∧ l ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
  10 * l ≤ x + a ∧ x + a ≤ 10 * l + 9 ∧
  10 * b ≤ x + h ∧ x + h ≤ 10 * b + 9 ∧
  10 * c ≤ z + b ∧ z + b ≤ 10 * c + 9 ∧
  y + 10 * (l + c) = x + z + a + b

private theorem growing_linear (z x y a h l b c : Nat)
    (hc : GrowingCell z x y a h l b c) :
    GrowingLinear z x y a h l b c := by
  obtain ⟨hx,ha,hh,hl,hb,hc0,hL,hB,hC,he⟩ := hc
  obtain ⟨hl0,hl1⟩ := quotient_ten_interval (x + a) l hL
  obtain ⟨hb0,hb1⟩ := quotient_ten_interval (x + h) b hB
  obtain ⟨hc1,hc2⟩ := quotient_ten_interval (z + b) c hC
  exact ⟨hx,ha,hh,hl,hb,hc0,hl0,hl1,hb0,hb1,hc1,hc2,he⟩

private def WindowOne (x l : Nat) : Prop :=
  (l = 0 ∧ x ≤ 1) ∨ (l = 1 ∧ 9 ≤ x ∧ x ≤ 11)

private def WindowTwo (x l : Nat) : Prop :=
  (l = 0 ∧ 7 ≤ x ∧ x ≤ 9) ∨
    (l = 1 ∧ (x = 9 ∨ (16 ≤ x ∧ x ≤ 18)))

private def WindowThree (x l : Nat) : Prop :=
  (l = 0 ∧ x ≤ 3) ∨ (l = 1 ∧ 10 ≤ x ∧ x ≤ 12)

private def WindowFour (x l h : Nat) : Prop :=
  (l = 0 ∧ 6 ≤ x ∧ x ≤ 9 ∧ (x = 9 → h = 0)) ∨
    (l = 1 ∧ 15 ≤ x ∧ x ≤ 18)

private theorem window_one (z x a h l b c : Nat)
    (hc : GrowingCell z x 1 a h l b c) : WindowOne x l := by
  have ht := growing_linear z x 1 a h l b c hc
  clear hc
  unfold GrowingLinear at ht
  unfold WindowOne
  by_cases hl : l = 0
  · exact Or.inl ⟨hl,by omega⟩
  · exact Or.inr ⟨by omega,by omega,by omega⟩

private theorem window_one_to_nine (z x a h l b c : Nat)
    (hp : WindowOne z a) (hc : GrowingCell z x 9 a h l b c) :
    WindowTwo x l := by
  have ht := growing_linear z x 9 a h l b c hc
  clear hc
  unfold GrowingLinear at ht
  unfold WindowOne at hp
  unfold WindowTwo
  rcases hp with ⟨ha,hz⟩ | ⟨ha,hz0,hz1⟩
  · by_cases hl : l = 0
    · exact Or.inl ⟨hl,by omega,by omega⟩
    · apply Or.inr
      refine ⟨by omega,?_⟩
      by_cases hx : x = 9
      · exact Or.inl hx
      · exact Or.inr ⟨by omega,by omega⟩
  · by_cases hl : l = 0
    · exact Or.inl ⟨hl,by omega,by omega⟩
    · apply Or.inr
      refine ⟨by omega,?_⟩
      by_cases hx : x = 9
      · exact Or.inl hx
      · exact Or.inr ⟨by omega,by omega⟩

private theorem window_two_to_ten (z x a h l b c : Nat)
    (hp : WindowTwo z a) (hc : GrowingCell z x 10 a h l b c) :
    WindowThree x l := by
  have ht := growing_linear z x 10 a h l b c hc
  clear hc
  unfold GrowingLinear at ht
  have hBitB : b = 0 ∨ b = 1 := by omega
  have hBitC : c = 0 ∨ c = 1 := by omega
  have hBitL : l = 0 ∨ l = 1 := by omega
  rcases hBitB with hBitB | hBitB <;>
    rcases hBitC with hBitC | hBitC <;>
    rcases hBitL with hBitL | hBitL
  all_goals
    unfold WindowTwo at hp
    unfold WindowThree
    rcases hp with ⟨ha,hz0,hz1⟩ | ⟨ha,hz⟩
    · by_cases hl : l = 0
      · exact Or.inl ⟨hl,by omega⟩
      · exact Or.inr ⟨by omega,by omega,by omega⟩
    · rcases hz with hz | ⟨hz0,hz1⟩
      · by_cases hl : l = 0
        · exact Or.inl ⟨hl,by omega⟩
        · exact Or.inr ⟨by omega,by omega,by omega⟩
      · by_cases hl : l = 0
        · exact Or.inl ⟨hl,by omega⟩
        · exact Or.inr ⟨by omega,by omega,by omega⟩

private theorem window_three_to_nine (z x a h l b c : Nat)
    (hp : WindowThree z a) (hc : GrowingCell z x 9 a h l b c) :
    WindowFour x l h := by
  have ht := growing_linear z x 9 a h l b c hc
  clear hc
  unfold GrowingLinear at ht
  have hBitB : b = 0 ∨ b = 1 := by omega
  have hBitC : c = 0 ∨ c = 1 := by omega
  have hBitL : l = 0 ∨ l = 1 := by omega
  rcases hBitB with hBitB | hBitB <;>
    rcases hBitC with hBitC | hBitC <;>
    rcases hBitL with hBitL | hBitL
  all_goals
    unfold WindowThree at hp
    unfold WindowFour
    rcases hp with ⟨ha,hz⟩ | ⟨ha,hz0,hz1⟩
    · by_cases hl : l = 0
      · apply Or.inl
        refine ⟨hl,by omega,by omega,?_⟩
        intro hxNine
        omega
      · exact Or.inr ⟨by omega,by omega,by omega⟩
    · by_cases hl : l = 0
      · apply Or.inl
        refine ⟨hl,by omega,by omega,?_⟩
        intro hxNine
        omega
      · exact Or.inr ⟨by omega,by omega,by omega⟩

private theorem window_four_lower (z x y a h l b c : Nat)
    (hp : WindowFour z a b) (hc : GrowingCell z x y a h l b c) :
    5 ≤ y := by
  have ht := growing_linear z x y a h l b c hc
  clear hc
  unfold GrowingLinear at ht
  have hBitB : b = 0 ∨ b = 1 := by omega
  have hBitC : c = 0 ∨ c = 1 := by omega
  have hBitL : l = 0 ∨ l = 1 := by omega
  rcases hBitB with hBitB | hBitB <;>
    rcases hBitC with hBitC | hBitC <;>
    rcases hBitL with hBitL | hBitL
  all_goals
    unfold WindowFour at hp
    rcases hp with ⟨ha,hz0,hz1,hNine⟩ | ⟨ha,hz0,hz1⟩
    · by_cases hz : z = 9
      · have hb := hNine hz
        omega
      · omega
    · omega

private theorem ten_carry_is_one (a l : Nat)
    (ha : a ≤ 1) (hl : l = (10 + a) / 10) : l = 1 := by
  have ht := quotient_ten_interval (10 + a) l hl
  omega

private theorem growing_after_ten (x y h l b c : Nat)
    (hc : GrowingCell 10 x y 1 h l b c) : c = 1 ∧ y ≤ 10 := by
  have ht := growing_linear 10 x y 1 h l b c hc
  clear hc
  unfold GrowingLinear at ht
  have hBitB : b = 0 ∨ b = 1 := by omega
  have hBitC : c = 0 ∨ c = 1 := by omega
  have hBitL : l = 0 ∨ l = 1 := by omega
  rcases hBitB with hBitB | hBitB <;>
    rcases hBitC with hBitC | hBitC <;>
    rcases hBitL with hBitL | hBitL
  all_goals
    constructor <;> omega

private theorem growing_after_ten_zero (x h l b c : Nat)
    (hc : GrowingCell 10 x 0 1 h l b c) :
    x = 9 ∧ l = 1 ∧ b = 0 ∧ h = 0 := by
  have ht := growing_linear 10 x 0 1 h l b c hc
  clear hc
  unfold GrowingLinear at ht
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem growing_after_nine_small (x y h l : Nat)
    (hy : 11 ≤ y ∧ y ≤ 12) (hc : GrowingCell 9 x y 1 h l 0 0) :
    x ≤ 2 := by
  have ht := growing_linear 9 x y 1 h l 0 0 hc
  clear hc
  unfold GrowingLinear at ht
  omega

theorem growing_one_nine_ten_nine_lower
    (q a : Nat → Nat) (K j : Nat)
    (hAd : Admissible K q) (hG : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = a i)
    (hj : 0 < j) (hfit : j + 4 < K)
    (hFront : a j = 1 ∧ a (j + 1) = 9 ∧
      a (j + 2) = 10 ∧ a (j + 3) = 9) :
    5 ≤ a (j + 4) := by
  have hb0 : j < K := by omega
  have hb1 : j + 1 < K := by omega
  have hb2 : j + 2 < K := by omega
  have hb3 : j + 3 < K := by omega
  have hp1 : 0 < j + 1 := by omega
  have hp2 : 0 < j + 2 := by omega
  have hp3 : 0 < j + 3 := by omega
  have hp4 : 0 < j + 4 := by omega
  have hi1 : j + 1 - 1 = j := by omega
  have hi2 : j + 2 - 1 = j + 1 := by omega
  have hi3 : j + 3 - 1 = j + 2 := by omega
  have hi4 : j + 4 - 1 = j + 3 := by omega
  have hk0 : K - 1 - j = K - (j + 1) := by omega
  have hk1 : K - 1 - (j + 1) = K - (j + 2) := by omega
  have hk2 : K - 1 - (j + 2) = K - (j + 3) := by omega
  have hk3 : K - 1 - (j + 3) = K - (j + 4) := by omega
  have hk4 : K - 1 - (j + 4) = K - (j + 5) := by omega
  have hc1 : K - (j + 1) + 1 = K - j := by omega
  have hc2 : K - (j + 2) + 1 = K - (j + 1) := by omega
  have hc3 : K - (j + 3) + 1 = K - (j + 2) := by omega
  have hc4 : K - (j + 4) + 1 = K - (j + 3) := by omega
  have c0 := growing_cell q a K j hAd hG hMap hj hb0
  have c1 := growing_cell q a K (j + 1) hAd hG hMap hp1 hb1
  have c2 := growing_cell q a K (j + 2) hAd hG hMap hp2 hb2
  have c3 := growing_cell q a K (j + 3) hAd hG hMap hp3 hb3
  have c4 := growing_cell q a K (j + 4) hAd hG hMap hp4 hfit
  obtain ⟨h0,h1,h2,h3⟩ := hFront
  simp only [Nat.add_assoc,Nat.reduceAdd,hi1,hi2,hi3,hi4,
    hk0,hk1,hk2,hk3,hk4,hc1,hc2,hc3,hc4,h0,h1,h2,h3]
    at c0 c1 c2 c3 c4
  have w0 := window_one _ _ _ _ _ _ _ c0
  have w1 := window_one_to_nine _ _ _ _ _ _ _ w0 c1
  have w2 := window_two_to_ten _ _ _ _ _ _ _ w1 c2
  have w3 := window_three_to_nine _ _ _ _ _ _ _ w2 c3
  exact window_four_lower _ _ _ _ _ _ _ _ w3 c4


structure Chain (Q Z R P V W H : Nat → Nat) (J : Nat) : Prop where
  q_ad : Admissible (J - 2) Q
  z_ad : Admissible (J - 1) Z
  r_bound : ∀ i, i < J → R i ≤ 18
  p_bound : ∀ i, i < J → P i ≤ 18
  v_bound : ∀ i, i < J → V i ≤ 18
  w_bound : ∀ i, i < J → W i ≤ 18
  r_sym : ∀ i, i < J → R i = R (J - 1 - i)
  p_sym : ∀ i, i < J → P i = P (J - 1 - i)
  v_sym : ∀ i, i < J → V i = V (J - 1 - i)
  w_sym : ∀ i, i < J → W i = W (J - 1 - i)
  q_growing : carry Q (J - 2) = 1
  z_growing : carry Z (J - 1) = 1
  r_nongrowing : carry R J = 0
  p_nongrowing : carry P J = 0
  v_nongrowing : carry V J = 0
  w_nongrowing : carry W J = 0
  q_columns : ∀ i, i < J - 1 → nextColumns Q (J - 2) i = Z i
  z_columns : ∀ i, i < J → nextColumns Z (J - 1) i = R i
  r_columns : ∀ i, i < J → nextColumns R J i = P i
  p_columns : ∀ i, i < J → nextColumns P J i = V i
  v_columns : ∀ i, i < J → nextColumns V J i = W i
  w_columns : ∀ i, i < J → nextColumns W J i = H i

def Cut (R P V W : Nat → Nat) (J i : Nat) : List Nat :=
  [carry R i,carry R (J - i),carry P i,carry P (J - i),
   carry V i,carry V (J - i),carry W i,carry W (J - i)]

def InteriorStart (R P V W : Nat → Nat) (J j : Nat) : Prop :=
  Cut R P V W J (j + 1) = [0,0,0,0,0,0,0,0] ∨
  Cut R P V W J (j + 1) = [0,1,0,0,0,1,1,0]

private def NGCell (x y l b ln bn : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ b ≤ 1 ∧ ln ≤ 1 ∧ bn ≤ 1 ∧
  ln = (x + l) / 10 ∧ b = (x + bn) / 10 ∧
  y + 10 * (ln + b) = 2 * x + l + bn

private theorem nongrowing_cell
    (q a : Nat → Nat) (J i : Nat)
    (hb : ∀ k, k < J → q k ≤ 18)
    (hi : i < J) (hs : ∀ k, k < J → q k = q (J - 1 - k))
    (hng : carry q J = 0) (hmap : nextColumns q J i = a i) :
    NGCell (q i) (a i) (carry q i) (carry q (J - i))
      (carry q (i + 1)) (carry q (J - (i + 1))) := by
  have hbit := carry_bounded q J hb
  obtain ⟨hf,hr⟩ := folded_carry_transition q J i hi hs
  have he := next_column_no_overflow q J i hi hs hng
  rw [hmap] at he
  have hIndex : J - 1 - i = J - (i + 1) := by omega
  rw [hIndex] at hr he
  exact ⟨hb i hi,hbit i (by omega),hbit (J - i) (by omega),
    hbit (i + 1) (by omega),hbit (J - (i + 1)) (by omega),hf,hr,he⟩

private def NongrowingLinear (x y l b ln bn : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ b ≤ 1 ∧ ln ≤ 1 ∧ bn ≤ 1 ∧
  10 * ln ≤ x + l ∧ x + l ≤ 10 * ln + 9 ∧
  10 * b ≤ x + bn ∧ x + bn ≤ 10 * b + 9 ∧
  y + 10 * (ln + b) = 2 * x + l + bn

private theorem nongrowing_linear (x y l b ln bn : Nat)
    (hc : NGCell x y l b ln bn) : NongrowingLinear x y l b ln bn := by
  obtain ⟨hx,hl,hb,hln,hbn,hL,hB,he⟩ := hc
  obtain ⟨hl0,hl1⟩ := quotient_ten_interval (x + l) ln hL
  obtain ⟨hb0,hb1⟩ := quotient_ten_interval (x + bn) b hB
  exact ⟨hx,hl,hb,hln,hbn,hl0,hl1,hb0,hb1,he⟩

private theorem zero_cut_shape (x y ln bn : Nat)
    (hc : NGCell x y 0 0 ln bn) :
    ln = 0 ∧ y = 2 * x + bn ∧ bn ≤ 1 ∧ x ≤ 9 := by
  have ht := nongrowing_linear x y 0 0 ln bn hc
  clear hc
  unfold NongrowingLinear at ht
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem zero_cut_determined (x k e ln bn : Nat)
    (he : e ≤ 1) (hc : NGCell x (2 * k + e) 0 0 ln bn) :
    x = k ∧ ln = 0 ∧ bn = e := by
  have ht := zero_cut_shape x (2 * k + e) ln bn hc
  clear hc
  exact ⟨by omega,by omega,by omega⟩

private theorem reflected_source_bounds (x y l b ln bn : Nat)
    (hc : NGCell x y l b ln bn) :
    (b = 0 → x ≤ 9) ∧ (b = 1 → 9 ≤ x) := by
  have ht := nongrowing_linear x y l b ln bn hc
  clear hc
  unfold NongrowingLinear at ht
  constructor
  · intro hb
    omega
  · intro hb
    omega

private theorem reflected_one_small_source (x y ln bn : Nat)
    (hx : x ≤ 10) (hc : NGCell x y 0 1 ln bn) :
    y ≤ 1 ∨ y = 9 := by
  have ht := nongrowing_linear x y 0 1 ln bn hc
  clear hc
  unfold NongrowingLinear at ht
  by_cases hNine : x = 9
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem zero_chain_reflected_bounds
    (r p v w h lr br lp bp lv bv lw bw : Nat)
    (hr : NGCell r p 0 1 lr br)
    (hp : NGCell p v 0 0 lp bp)
    (hv : NGCell v w 0 0 lv bv)
    (hw : NGCell w h 0 1 lw bw) :
    11 ≤ r ∧ r ≤ 12 := by
  have hp' := zero_cut_shape p v lp bp hp
  have hv' := zero_cut_shape v w lv bv hv
  have hwLower := (reflected_source_bounds w h 0 1 lw bw hw).2 rfl
  have hwUpper := hw.1
  have hr' := nongrowing_linear r p 0 1 lr br hr
  clear hr hp hv hw
  unfold NongrowingLinear at hr'
  constructor <;> omega

private theorem zero_cut_nine
    (r p v w lr br lp bp lv bv lw bw : Nat)
    (hr : NGCell r p 0 0 lr br)
    (hp : NGCell p v 0 0 lp bp)
    (hv : NGCell v w 0 0 lv bv)
    (hw : NGCell w 9 0 0 lw bw) :
    r = 0 ∧ lr = 0 ∧ br = 1 ∧ lp = 0 ∧ bp = 0 ∧
      lv = 0 ∧ bv = 0 ∧ lw = 0 ∧ bw = 1 := by
  obtain ⟨hw4,hlw,hbw⟩ := zero_cut_determined w 4 1 lw bw (by decide) hw
  subst w
  obtain ⟨hv2,hlv,hbv⟩ := zero_cut_determined v 2 0 lv bv (by decide) hv
  subst v
  obtain ⟨hp1,hlp,hbp⟩ := zero_cut_determined p 1 0 lp bp (by decide) hp
  subst p
  obtain ⟨hr0,hlr,hbr⟩ := zero_cut_determined r 0 1 lr br (by decide) hr
  exact ⟨hr0,hlr,hbr,hlp,hbp,hlv,hbv,hlw,hbw⟩


private theorem other_cut_nine_impossible
    (r p v w lr br lp bp lv bv lw bw : Nat)
    (hr10 : r ≤ 10)
    (hr : NGCell r p 0 1 lr br)
    (hp : NGCell p v 0 0 lp bp)
    (hv : NGCell v w 0 1 lv bv)
    (hw : NGCell w 9 1 0 lw bw) : False := by
  have hpCases := reflected_one_small_source r p lr br hr10 hr
  have hpShape := zero_cut_shape p v lp bp hp
  have hwUpper := (reflected_source_bounds w 9 1 0 lw bw hw).1 rfl
  have hvLinear := nongrowing_linear v w 0 1 lv bv hv
  clear hr hp hv hw
  unfold NongrowingLinear at hvLinear
  rcases hpCases with hpSmall | hpNine
  · omega
  · omega


private theorem after_zero_nine_bounds
    (r p v w h lr br lp bp lv bv lw bw : Nat)
    (hh : h = 9 ∨ h = 16)
    (hr : NGCell r p 0 1 lr br)
    (hp : NGCell p v 0 0 lp bp)
    (hv : NGCell v w 0 0 lv bv)
    (hw : NGCell w h 0 1 lw bw) :
    11 ≤ r ∧ r ≤ 12 := by
  rcases hh with rfl | rfl
  · exact zero_chain_reflected_bounds r p v w 9 lr br lp bp lv bv lw bw hr hp hv hw
  · exact zero_chain_reflected_bounds r p v w 16 lr br lp bp lv bv lw bw hr hp hv hw


theorem joint_nine_second_escape
    (Q Z R P V W H : Nat → Nat) (J j : Nat)
    (hc : Chain Q Z R P V W H J)
    (hj : 3 ≤ j) (hfit : j + 4 < J)
    (hZ : Z (j - 2) = 1 ∧ Z (j - 1) = 9 ∧ Z j = 10)
    (hStart : InteriorStart R P V W J j)
    (hOne : H (j + 1) = 9)
    (hTwo : H (j + 2) = 9 ∨ H (j + 2) = 16) : False := by
  have hZi : j < J - 1 := by omega
  have hZjCarry : j ≤ J - 1 := by omega
  have hp1 : 0 < j + 1 := by omega
  have hp2 : 0 < j + 2 := by omega
  have hb1 : j + 1 < J - 1 := by omega
  have hb2 : j + 2 < J - 1 := by omega
  have hn1 : j + 1 < J := by omega
  have hn2 : j + 2 < J := by omega
  have hi1 : j + 1 - 1 = j := by omega
  have hi2 : j + 2 - 1 = j + 1 := by omega
  have hk1 : J - 1 - 1 - (j + 1) = J - 1 - (j + 2) := by omega
  have hk2 : J - 1 - 1 - (j + 2) = J - 1 - (j + 3) := by omega
  have hc1 : J - 1 - (j + 1) + 1 = J - 1 - j := by omega
  have hc2 : J - 1 - (j + 2) + 1 = J - 1 - (j + 1) := by omega
  have hQPositive : 0 < j - 2 := by omega
  have hQFit : j - 2 + 4 < J - 2 := by omega
  have hQ1 : j - 2 + 1 = j - 1 := by omega
  have hQ2 : j - 2 + 2 = j := by omega
  have hQ3 : j - 2 + 3 = j + 1 := by omega
  have hQ4 : j - 2 + 4 = j + 2 := by omega
  have hZjoin : ∀ i, i < (J - 1) + 1 →
      nextColumns Z (J - 1) i = R i := by
    intro i hi
    exact hc.z_columns i (by omega)
  have hQjoin : ∀ i, i < (J - 2) + 1 →
      nextColumns Q (J - 2) i = Z i := by
    intro i hi
    exact hc.q_columns i (by omega)
  have hZB := carry_bounded Z (J - 1) hc.z_ad.2.2.1
  have zf := (folded_carry_transition Z (J - 1) j hZi hc.z_ad.2.2.2.1).1
  have hZj := hZ.2.2
  have hZLow := ten_carry_is_one (carry Z j) (carry Z (j + 1))
    (hZB j hZjCarry) (by simpa only [hZj] using zf)
  have c1 := growing_cell Z R (J - 1) (j + 1)
    hc.z_ad hc.z_growing hZjoin hp1 hb1
  have c2 := growing_cell Z R (J - 1) (j + 2)
    hc.z_ad hc.z_growing hZjoin hp2 hb2
  simp only [Nat.add_assoc,Nat.reduceAdd,hi1,hi2,hk1,hk2,hc1,hc2] at c1 c2
  simp only [hZj,hZLow] at c1
  have hRBound := (growing_after_ten _ _ _ _ _ _ c1).2
  have nr1 := nongrowing_cell R P J (j + 1) hc.r_bound
    hn1 hc.r_sym hc.r_nongrowing (hc.r_columns _ hn1)
  have np1 := nongrowing_cell P V J (j + 1) hc.p_bound
    hn1 hc.p_sym hc.p_nongrowing (hc.p_columns _ hn1)
  have nv1 := nongrowing_cell V W J (j + 1) hc.v_bound
    hn1 hc.v_sym hc.v_nongrowing (hc.v_columns _ hn1)
  have nw1 := nongrowing_cell W H J (j + 1) hc.w_bound
    hn1 hc.w_sym hc.w_nongrowing (hc.w_columns _ hn1)
  simp only [Nat.add_assoc,Nat.reduceAdd,hOne] at nr1 np1 nv1 nw1
  have hStep : R (j + 1) = 0 ∧
      Cut R P V W J (j + 2) = [0,1,0,0,0,0,0,1] := by
    rcases hStart with hZero | hOther
    · simp [Cut] at hZero
      obtain ⟨hrl,hrb,hpl,hpb,hvl,hvb,hwl,hwb⟩ := hZero
      simp only [hrl,hrb,hpl,hpb,hvl,hvb,hwl,hwb] at nr1 np1 nv1 nw1
      obtain ⟨hr,hrl2,hrb2,hpl2,hpb2,hvl2,hvb2,hwl2,hwb2⟩ :=
        zero_cut_nine _ _ _ _ _ _ _ _ _ _ _ _ nr1 np1 nv1 nw1
      exact ⟨hr,by simp only [Cut,hrl2,hrb2,hpl2,hpb2,hvl2,hvb2,hwl2,hwb2]⟩
    · simp [Cut] at hOther
      obtain ⟨hrl,hrb,hpl,hpb,hvl,hvb,hwl,hwb⟩ := hOther
      simp only [hrl,hrb,hpl,hpb,hvl,hvb,hwl,hwb] at nr1 np1 nv1 nw1
      exact False.elim (other_cut_nine_impossible _ _ _ _ _ _ _ _ _ _ _ _
        hRBound nr1 np1 nv1 nw1)
  obtain ⟨hz1,hzl2,hzb1,hzb2⟩ := growing_after_ten_zero _ _ _ _ _
    (by simpa only [hStep.1] using c1)
  simp only [hz1,hzl2,hzb1,hzb2] at c2
  have nr2 := nongrowing_cell R P J (j + 2) hc.r_bound
    hn2 hc.r_sym hc.r_nongrowing (hc.r_columns _ hn2)
  have np2 := nongrowing_cell P V J (j + 2) hc.p_bound
    hn2 hc.p_sym hc.p_nongrowing (hc.p_columns _ hn2)
  have nv2 := nongrowing_cell V W J (j + 2) hc.v_bound
    hn2 hc.v_sym hc.v_nongrowing (hc.v_columns _ hn2)
  have nw2 := nongrowing_cell W H J (j + 2) hc.w_bound
    hn2 hc.w_sym hc.w_nongrowing (hc.w_columns _ hn2)
  have hCut := hStep.2
  simp [Cut] at hCut
  obtain ⟨hrl2,hrb2,hpl2,hpb2,hvl2,hvb2,hwl2,hwb2⟩ := hCut
  simp only [Nat.add_assoc,Nat.reduceAdd,hrl2,hrb2,hpl2,hpb2,hvl2,hvb2,hwl2,hwb2]
    at nr2 np2 nv2 nw2
  obtain ⟨hRLower,hRUpper⟩ := after_zero_nine_bounds _ _ _ _ _ _ _ _ _ _ _ _ _
    hTwo nr2 np2 nv2 nw2
  have hz2 := growing_after_nine_small _ _ _ _ ⟨hRLower,hRUpper⟩ c2
  have hFour : Z (j - 2) = 1 ∧ Z (j - 2 + 1) = 9 ∧
      Z (j - 2 + 2) = 10 ∧ Z (j - 2 + 3) = 9 := by
    simpa only [hQ1,hQ2,hQ3]
      using And.intro hZ.1 (And.intro hZ.2.1 (And.intro hZj hz1))
  have hLower := growing_one_nine_ten_nine_lower Q Z (J - 2) (j - 2)
    hc.q_ad hc.q_growing hQjoin hQPositive hQFit hFour
  rw [hQ4] at hLower
  exact (by decide : ¬ (5 ≤ 2)) (Nat.le_trans hLower hz2)


theorem joint_nine_interval_bound
    (Q Z R P V W H : Nat → Nat) (J j n : Nat)
    (hc : Chain Q Z R P V W H J)
    (hj : 3 ≤ j) (hfit : j + 4 < J)
    (hZ : Z (j - 2) = 1 ∧ Z (j - 1) = 9 ∧ Z j = 10)
    (hStart : InteriorStart R P V W J j)
    (hBand : ∀ k, 0 < k → k < n → H (j + k) = 9)
    (hBoundary : H (j + n) = 16) :
    n ≤ 1 := by
  by_cases hSmall : n ≤ 1
  · exact hSmall
  · have hOne := hBand 1 (by decide) (by omega)
    have hTwo : H (j + 2) = 9 ∨ H (j + 2) = 16 := by
      by_cases hN : n = 2
      · exact Or.inr (by simpa only [hN] using hBoundary)
      · exact Or.inl (hBand 2 (by decide) (by omega))
    exact False.elim
      (joint_nine_second_escape Q Z R P V W H J j hc hj hfit hZ hStart hOne hTwo)

#print axioms growing_one_nine_ten_nine_lower
#print axioms joint_nine_second_escape
#print axioms joint_nine_interval_bound
end Direct196Overflow.AZeroGrowingTenthNineIntervalCore
