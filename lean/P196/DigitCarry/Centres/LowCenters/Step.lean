import P196.Bands.EighteenRuns.PopulationRenewal.AncestryExtinction

/-! REPORT_206: actual central-column inequalities. These use the unchanged
full-word decimal dynamics and include one-digit inputs. -/

namespace PaperLowCenters

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory

def center (q : Nat → Nat) (L : Nat) : Nat := q ((L-1)/2)

theorem center_index (L : Nat) (hL : 0 < L) : (L-1)/2 < L := by omega

theorem center_bound (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    center q L ≤ 18 := ha.2.2.1 _ (center_index L ha.1)

theorem high_carry (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i < L) (hx : 10 ≤ q i) : carry q (i+1) = 1 := by
  have hq := ha.2.2.1 i hi
  have hc := carry_bounded q L ha.2.2.1 i (by omega)
  change (q i + carry q i)/10 = 1
  omega

private theorem odd_overflow_arithmetic (x y e : Nat) (hx : 10 ≤ x)
    (hx' : x ≤ 18) (hy : y ≤ 18) (he : e ≤ 1) :
    (x+(y+e)/10)%10 + (y+1)%10 ≤ x := by
  by_cases hlo : y < 9
  · have hd : (y+e)/10 = 0 := by omega
    rw [hd]
    omega
  · by_cases hn : y = 9
    · subst y
      have hd : (9+e)/10 ≤ 1 := by omega
      omega
    · have hd : (y+e)/10 = 1 := by omega
      rw [hd]
      omega

/-- Monotonicity while high; on an even input or a nonoverflow step the
deficit from 18 at least doubles. -/
theorem high_center_step (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hx : 10 ≤ center q L) :
    center (nextColumns q L) (nextWidth q L) ≤ center q L ∧
    ((L % 2 = 0 ∨ carry q L = 0) →
      center (nextColumns q L) (nextWidth q L) + 18 ≤ 2*center q L) := by
  let m := (L-1)/2
  have hL := ha.1
  have hm : m < L := center_index L hL
  change 10 ≤ q m at hx
  have hq := ha.2.2.1 m hm
  have hc := carry_bounded q L ha.2.2.1 m (by omega)
  have hfinal := carry_bounded q L ha.2.2.1 L (by omega)
  have hright := high_carry q L m ha hm hx
  have hshape : L = 2*m+1 ∨ L = 2*m+2 := by dsimp [m]; omega
  by_cases hov : carry q L = 0
  · have hs := ha.2.2.2.1 m hm
    have hj : L-1-m < L := by omega
    have hhigh : 10 ≤ q (L-1-m) := by omega
    have hcj := carry_bounded q L ha.2.2.1 (L-1-m) (by omega)
    have hrightj := high_carry q L (L-1-m) ha hj hhigh
    have hind : L-1-m+1 = L-m := by omega
    rw [hind] at hrightj
    have he := next_column_no_overflow q L m hm ha.2.2.2.1 hov
    rw [hright, hrightj] at he
    have hw : nextWidth q L = L := by simp [nextWidth, hov]
    rw [hw]
    change nextColumns q L m ≤ q m ∧
      ((L % 2 = 0 ∨ carry q L = 0) → nextColumns q L m + 18 ≤ 2*q m)
    constructor <;> omega
  · have hov1 : carry q L = 1 := by omega
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hov]
    rw [hw]
    rcases hshape with hs | hs
    · have hi : (L+1-1)/2 = m := by omega
      simp only [center, hi]
      change nextColumns q L m ≤ q m ∧
        ((L % 2 = 0 ∨ carry q L = 0) → nextColumns q L m + 18 ≤ 2*q m)
      have hodd : L % 2 ≠ 0 := by omega
      refine ⟨?_, fun h => False.elim (h.elim hodd hov)⟩
      by_cases hm0 : m = 0
      · have hL1 : L = 1 := by omega
        have he := RunAncestry.next_overflow_zero q L ha hov1
        rw [hm0] at hx hq ⊢
        omega
      · have hn : m+1 < L := by omega
        have hy : q (m+1) = q (m-1) := by
          have h := ha.2.2.2.1 (m+1) hn
          have hi' : L-1-(m+1) = m-1 := by omega
          simpa only [hi'] using h
        have hyp := ha.2.2.1 (m-1) (by omega)
        have hcp := carry_bounded q L ha.2.2.1 (m-1) (by omega)
        have hp := RunAncestry.carry_pred q m (by omega)
        have he := odd_center_overflow q m (by simpa only [←hs] using hov1)
        have hout : extended q (2*m+1) (m+1) =
            (q (m-1)+1)%10 := by
          simp only [extended, show m+1 < 2*m+1 by omega, if_true, output, hy, hright]
        rw [hout, ←hs] at he
        rw [he, hp]
        exact odd_overflow_arithmetic (q m) (q (m-1)) (carry q (m-1)) hx hq hyp hcp
    · have hi : (L+1-1)/2 = m+1 := by omega
      simp only [center, hi]
      change nextColumns q L (m+1) ≤ q m ∧
        ((L % 2 = 0 ∨ carry q L = 0) → nextColumns q L (m+1)+18 ≤ 2*q m)
      have hn : m+1 < L := by omega
      have hsym : q (m+1) = q m := by
        have h := ha.2.2.2.1 m hm
        have hi' : L-1-m = m+1 := by omega
        rw [hi'] at h
        exact h.symm
      have hc2 := high_carry q L (m+1) ha hn (by omega)
      have hlen : L = 2*(m+1) := by omega
      have he := even_center_overflow q (m+1) (by simpa only [←hlen] using hov1)
      rw [←hlen] at he
      have ho : extended q L (m+1) = (q m+1)%10 := by
        simp only [extended, hn, if_true, output, hsym, hright]
      rw [ho] at he
      constructor <;> omega

/-- If a high value below 18 fails to decrease, that step must change an odd
width into an even width. -/
theorem high_nondecrease_forces_even (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hx : 10 ≤ center q L) (htop : center q L < 18)
    (he : center q L ≤ center (nextColumns q L) (nextWidth q L)) :
    nextWidth q L % 2 = 0 := by
  have h := high_center_step q L ha hx
  have hodd : L % 2 ≠ 0 := by
    intro hz
    have hd := h.2 (Or.inl hz)
    omega
  have hov : carry q L ≠ 0 := by
    intro hz
    have hd := h.2 (Or.inr hz)
    omega
  simp only [nextWidth, hov, if_false]
  omega

end PaperLowCenters
