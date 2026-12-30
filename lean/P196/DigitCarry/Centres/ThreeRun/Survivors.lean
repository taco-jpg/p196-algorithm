import P196.DigitCarry.Centres.ThreeRun.FoldCounts

/-! Every one-step survivor of the three-run classification exits or
produces a palindromic actual output on its next addition. -/

namespace PaperThreeRun

open Agent109

def PalNext (q : List Nat) : Prop := (normalize q 0).reverse=normalize q 0

def Escapes (q : List Nat) : Prop := PalNext q ∨ 5≤runCount (stepWord q)

theorem low_three_pal (a b u v : Nat) (ha : a≤9) (hb : b≤9) :
    PalNext (three a b u v) := by
  unfold PalNext
  rw [normalize_three_low a b u v ha hb,three_reverse]

theorem low_one_pal (a L : Nat) (ha : a≤9) : PalNext (List.replicate L a) := by
  unfold PalNext
  rw [normalize_eq_norm,norm_low a L ha]
  simp [carryWord]

/-- The common survivor from equal reduced high symbols, and every
high one-run source, has this exact outer-singleton shape. -/
theorem ridge_escape (A W : Nat) (hA : 1≤A) (hA9 : A≤9) (hW : 4≤W) :
    Escapes (three A (2*A) 1 W) := by
  by_cases hlo : A≤4
  · exact Or.inl (low_three_pal A (2*A) 1 W (by omega) (by omega))
  · by_cases hnine : A=9
    · subst A
      right
      have hf := fold_case_IV 9 0 (W-1) (by decide) (by decide)
      rw [show W-1+1=W by omega] at hf
      rw [hf]
      exact neutralHigh_escape 9 0 (W-1) (by decide) (by decide) (by omega)
    · right
      have hf := fold_case_II A (2*A-10) 0 (W-2) (by omega) (by omega)
      rw [show 2*A-10+10=2*A by omega,show W-2+2=W by omega] at hf
      rw [hf]
      exact lowHigh_distinct_escape A (2*A-10) 0 (W-2) (by omega) (by omega)

/-- The zero-center high survivor immediately yields a palindrome. -/
theorem zero_survivor_pal (A V : Nat) (hA : A≤9) :
    PalNext (highFold A 0 0 V) := by
  rw [high_zero_shape]
  exact low_three_pal A 0 2 V hA (by omega)

/-- Family IIA includes the central-width-one boundary on its second step. -/
theorem IIA_escape (a V : Nat) (ha : 1≤a) (ha8 : a≤8) (hV : 1≤V) :
    Escapes (lowHighFold a a 0 V) := by
  rw [lowHigh_IIA_shape]
  by_cases hlo : a≤3
  · exact Or.inl (low_three_pal (2*a+1) (2*a+2) 2 V (by omega) (by omega))
  · by_cases hfour : a=4
    · subst a
      right
      have hf := fold_case_IV 1 1 (V-1) (by decide) (by decide)
      rw [show V-1+1=V by omega] at hf
      rw [hf]
      exact neutralHigh_escape 1 1 (V-1) (by decide) (by decide) (by omega)
    · right
      have hA : 1≤2*a-8 := by omega
      have hA9 : 2*a-8≤9 := by omega
      have hB : 1≤2*a-7 := by omega
      have hB9 : 2*a-7≤9 := by omega
      have hf := fold_case_VII (2*a-8) (2*a-7) 1 (V-1) hA hA9 hB hB9
      rw [show 2*a-8+9=2*a+1 by omega,show 2*a-7+9=2*a+2 by omega,
        show V-1+1=V by omega] at hf
      rw [hf]
      exact high_distinct_escape (2*a-8) (2*a-7) 1 (V-1)
        (by omega) (by omega) (Or.inl (by omega)) (by omega)

/-- Family IIB includes outer width one on its second step. -/
theorem IIB_escape (a U : Nat) (ha : 1≤a) (ha8 : a≤8) (hU : 1≤U) :
    Escapes (lowHighFold a a U 0) := by
  rw [lowHigh_IIB_shape]
  by_cases hlo : a≤4
  · exact Or.inl (low_three_pal (2*a) (2*a+1) U 4 (by omega) (by omega))
  · right
    have hA : 1≤2*a-9 := by omega
    have hA9 : 2*a-9≤9 := by omega
    have hB : 1≤2*a-8 := by omega
    have hB9 : 2*a-8≤9 := by omega
    have hf := fold_case_VII (2*a-9) (2*a-8) (U-1) 3 hA hA9 hB hB9
    rw [show 2*a-9+9=2*a by omega,show 2*a-8+9=2*a+1 by omega,
      show U-1+1=U by omega] at hf
    rw [hf]
    exact high_distinct_escape (2*a-9) (2*a-8) (U-1) 3
      (by omega) (by omega) (Or.inr (by omega)) (by omega)

theorem lowHigh_second_escape (a B U V : Nat) (ha : 1≤a) (ha8 : a≤8)
    (hwidth : 5≤2*(U+1)+(V+2)) (hc : runCount (lowHighFold a B U V)≤3) :
    Escapes (lowHighFold a B U V) := by
  obtain ⟨hab,hUV⟩ := (lowHigh_survivor_iff a B U V hwidth).mp hc
  subst B
  rcases hUV with rfl | rfl
  · exact IIA_escape a V ha ha8 (by omega)
  · exact IIB_escape a U ha ha8 (by omega)

theorem high_second_escape (A B U V : Nat) (hA : 1≤A) (hA9 : A≤9)
    (hwidth : 5≤2*(U+1)+(V+1)) (hc : runCount (highFold A B U V)≤3) :
    Escapes (highFold A B U V) := by
  rcases (high_survivor_iff A B U V (by omega) hwidth).mp hc with hAB | ⟨rfl,rfl⟩
  · subst B
    rw [high_equal_shape]
    exact ridge_escape A (2*U+V+2) hA hA9 (by omega)
  · exact Or.inl (zero_survivor_pal A V hA9)

end PaperThreeRun
