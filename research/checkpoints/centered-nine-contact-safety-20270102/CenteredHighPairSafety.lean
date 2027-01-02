import P196.Foundations.LychrelDigitSums

/-!
Two consecutive nonpalindromic outputs from a high central pair of an
actual even-width decimal numeral. The original one-step palindrome
criterion is reused; no new reverse/add operation or abstract carry model.

This generalizes the flat exact centered-nine contact (central raw 17)
to every central raw sum at least 16. It is only a two-step guard, not a
renewal or Lychrel-existence theorem. Strict original-source Lean 4.19
replay passed locally; independent official kernel replay pending.
-/
namespace Fusion196.CenteredHighPairSafety
open DecimalDigits
set_option autoImplicit false
set_option warningAsError true

private theorem safe_of_high_column (d : Nat → Nat) (L i : Nat)
    (hL : 0 < L) (hd : ∀ j, j < L → d j ≤ 9)
    (hlead : 0 < d (L - 1)) (hi : i < L)
    (hhigh : 12 ≤ columnSum d L i) :
    ¬ Lychrel196.Palindrome (Lychrel196.step (value d L)) := by
  intro hp
  rcases (step_palindrome_iff d L hL hd hlead).mp hp with hs | ⟨_, hg⟩
  · have := hs i hi
    omega
  · have := hg i hi
    omega

/-- The next two literal reverse-and-add outputs are nonpalindromic if
the original even-width central pair has raw sum at least sixteen.
The proof handles the actual flat and growing widths separately. -/
theorem even_high_center_two_safe (d : Nat → Nat) (m : Nat)
    (hm : 0 < m) (hd : ∀ i, i < 2*m → d i ≤ 9)
    (hlead : 0 < d (2*m-1))
    (hhigh : 16 ≤ columnSum d (2*m) (m-1)) :
    ¬ Lychrel196.Palindrome (Lychrel196.step (value d (2*m))) ∧
    ¬ Lychrel196.Palindrome
      (Lychrel196.step (Lychrel196.step (value d (2*m)))) := by
  let q := columnSum d (2*m)
  have hL : 0 < 2*m := by omega
  have hq : ∀ i, i < 2*m → q i ≤ 18 :=
    columnSum_bounded d (2*m) hd
  have hcb := carry_bounded q (2*m) hq
  have hqhigh : 16 ≤ q (m-1) := hhigh
  have hsym : q m = q (m-1) := by
    have h := columnSum_symmetric d (2*m) m (by omega)
    rw [show 2*m-1-m=m-1 by omega] at h
    exact h
  have hcm : carry q m = 1 := by
    have h := column_equation q (m-1)
    rw [show m-1+1=m by omega] at h
    have ho := output_bounded q (m-1)
    have hb := hcb m (by omega)
    omega
  have hcm' : carry q (m+1) = 1 := by
    have h := column_equation q m
    have ho := output_bounded q m
    have hb := hcb (m+1) (by omega)
    omega
  have hlower : 6 ≤ output q (m-1) := by
    have h := column_equation q (m-1)
    rw [show m-1+1=m by omega, hcm] at h
    omega
  have hupper : 7 ≤ output q m := by
    have h := column_equation q m
    rw [hcm, hcm'] at h
    omega
  refine ⟨safe_of_high_column d (2*m) (m-1) hL hd hlead
    (by omega) (by omega), ?_⟩
  have hstep := step_value d (2*m) hd (Or.inr hlead)
  change Lychrel196.step (value d (2*m)) =
    value (output q) (2*m) + carry q (2*m) * 10^(2*m) at hstep
  by_cases hf : carry q (2*m) = 0
  · have heq : Lychrel196.step (value d (2*m)) =
        value (output q) (2*m) := by
      simpa only [hf, Nat.zero_mul, Nat.add_zero] using hstep
    rw [heq]
    have hl : 0 < output q (2*m-1) :=
      output_leading_positive d (2*m) hL hlead hf
    have hs : 12 ≤ columnSum (output q) (2*m) m := by
      change 12 ≤ output q m + output q (2*m-1-m)
      rw [show 2*m-1-m=m-1 by omega]
      omega
    exact safe_of_high_column (output q) (2*m) m hL
      (fun i _ => output_bounded q i) hl (by omega) hs
  · have hg : carry q (2*m) = 1 := by
      have hb := hcb (2*m) (by omega)
      omega
    have heq : Lychrel196.step (value d (2*m)) =
        value (extended q (2*m)) (2*m+1) :=
      hstep.trans (value_extended q (2*m)).symm
    rw [heq]
    have hbound : ∀ i, i < 2*m+1 → extended q (2*m) i ≤ 9 := by
      intro i _
      unfold extended
      split
      · exact output_bounded q i
      · omega
    have hl : 0 < extended q (2*m) (2*m+1-1) := by
      rw [show 2*m+1-1=2*m by omega]
      simp [extended, hg]
    have hs : 12 ≤ columnSum (extended q (2*m)) (2*m+1) m := by
      change 12 ≤ extended q (2*m) m + extended q (2*m) (2*m+1-1-m)
      rw [show 2*m+1-1-m=m by omega]
      have hlim : m<2*m := by omega
      simp only [extended, hlim, if_true]
      omega
    exact safe_of_high_column (extended q (2*m)) (2*m+1) m
      (by omega) hbound hl (by omega) hs

/-- Same guard applied to an actual canonical numeral, not padded
digits whose true width is smaller than the displayed width. -/
theorem canonical_even_high_center_two_safe (n : Nat) (d : Nat → Nat) (m : Nat)
    (hc : Canonical n d (2*m))
    (hhigh : 16 ≤ columnSum d (2*m) (m-1)) :
    ¬ Lychrel196.Palindrome (Lychrel196.step n) ∧
    ¬ Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) := by
  obtain ⟨hL,hd,hlead,hval⟩ := hc
  have h := even_high_center_two_safe d m (by omega) hd hlead hhigh
  simpa only [hval] using h

#print axioms even_high_center_two_safe
#print axioms canonical_even_high_center_two_safe
end Fusion196.CenteredHighPairSafety
