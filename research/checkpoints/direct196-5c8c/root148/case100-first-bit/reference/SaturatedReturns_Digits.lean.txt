import P196.RenewalSourceObstructions.SourceRigidity.Padded

/-! Canonical decimal digits and the exact low-block carry ledger. -/

namespace PaperSaturatedReturn

open DecimalDigits FoldedDecimal DecimalQuantitativeMass Lychrel196
open X07GuardBridge ExactLengthResidues

theorem canonical_unique (n : Nat) (d e : Nat → Nat) (L J : Nat)
    (hd : Canonical n d L) (he : Canonical n e J) :
    L = J ∧ ∀ i, i < L → d i = e i := by
  have hL := decimalLength_of_canonical n d L hd
  have hJ := decimalLength_of_canonical n e J he
  have h : L = J := hL.symm.trans hJ
  clear hL hJ
  subst J
  refine ⟨rfl, ?_⟩
  exact value_injective d e L hd.2.1 he.2.1 (hd.2.2.2.trans he.2.2.2.symm)

/-- Any canonical representation of the actual successor has the computed
width and the actual column outputs in all original positions. -/
theorem successor_digits (n : Nat) (d e : Nat → Nat) (L J : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J) :
    J = L + carry (columnSum d L) L ∧
      ∀ i, i < L → e i = output (columnSum d L) i := by
  rcases actual_overflow_cases d L hd.2.1 with hz | ho
  · have hn := canonical_next_no_overflow n d L hd hz
    obtain ⟨hw, hi⟩ := canonical_unique (step n) e (output (columnSum d L)) J L he hn
    refine ⟨by omega, ?_⟩
    intro i hil
    exact hi i (by omega)
  · have hn := canonical_next_overflow n d L hd ho
    obtain ⟨hw, hi⟩ := canonical_unique (step n) e (extended (columnSum d L) L) J (L+1) he hn
    refine ⟨by omega, ?_⟩
    intro i hil
    simpa only [extended, if_pos hil] using hi i (by omega)

theorem prefix_mod (d : Nat → Nat) (L K : Nat)
    (hd : ∀ i, i < L → d i ≤ 9) (hK : K ≤ L) :
    value d L % 10^K = value d K := by
  induction L generalizing K with
  | zero =>
    have hz : K = 0 := by omega
    subst K
    rfl
  | succ L ih =>
    by_cases he : K = L+1
    · subst K
      exact Nat.mod_eq_of_lt (value_lt_ten_pow d (L+1) hd)
    · have hk : K ≤ L := by omega
      have hp : 10^L % 10^K = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 10 hk)
      rw [value, Nat.add_mod, Nat.mul_mod, hp, Nat.mul_zero, Nat.zero_mod,
        Nat.add_zero, Nat.mod_mod]
      exact ih K (fun i hi => hd i (by omega)) hk

theorem canonical_prefix (n : Nat) (d : Nat → Nat) (L K : Nat)
    (hd : Canonical n d L) (hK : K ≤ L) : value d K = n % 10^K := by
  rw [←hd.2.2.2]
  exact (prefix_mod d L K hd.2.1 hK).symm

/-- The original source's equation B+R=B'+10^K*c_K, with the carry
and both block values computed from actual canonical digits. -/
theorem low_block_ledger (n : Nat) (d e : Nat → Nat) (L J K : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J) (hK : K ≤ L) :
    value d K + value (reflected d L) K =
      value e K + carry (columnSum d L) K * 10^K := by
  have hout := (successor_digits n d e L J hd he).2
  have hv : value e K = value (output (columnSum d L)) K := by
    apply value_congr
    intro i hi
    exact hout i (by omega)
  rw [hv]
  have hadd := value_add d (reflected d L) K
  change value (columnSum d L) K = value d K + value (reflected d L) K at hadd
  rw [←hadd]
  exact (value_output (columnSum d L) K).symm

theorem low_block_carry (n : Nat) (d e : Nat → Nat) (L J K : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J) (hK : K ≤ L) :
    carry (columnSum d L) K =
      (value d K + value (reflected d L) K) / 10^K := by
  have hw := (successor_digits n d e L J hd he).1
  have hb := value_lt_ten_pow e K (fun i hi => he.2.1 i (by omega))
  rw [low_block_ledger n d e L J K hd he hK,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 10)),
    Nat.div_eq_of_lt hb, Nat.zero_add]

end PaperSaturatedReturn
