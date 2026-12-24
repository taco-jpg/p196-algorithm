import P196.Periodic.ReturnConstraints.SaturatedReturn.Digits

namespace PaperSaturatedReturn

open DecimalDigits FoldedDecimal Lychrel196 X07GuardBridge

/-- A nonempty constant digit center after removing exactly K digits at
each end of a canonical word. -/
def Center (d : Nat → Nat) (L K c : Nat) : Prop :=
  2*K < L ∧ ∀ i, K ≤ i → i < L-K → d i = c

def Saturated (n K c : Nat) : Prop :=
  ∃ d L, Canonical n d L ∧ Center d L K c

def Extreme (c : Nat) : Prop := c = 0 ∨ c = 9

theorem center_columns (d : Nat → Nat) (L K c i : Nat)
    (hc : Center d L K c) (hi : K ≤ i) (hj : i < L-K) :
    columnSum d L i = 2*c := by
  have h1 := hc.2 i hi hj
  have h2 := hc.2 (L-1-i) (by omega) (by omega)
  simp only [columnSum, reflected, h1, h2]
  omega

theorem center_widen (d : Nat → Nat) (L K H c : Nat)
    (hc : Center d L K c) (hKH : K ≤ H) (hH : 2*H < L) :
    Center d L H c := by
  refine ⟨hH, ?_⟩
  intro i hi hj
  exact hc.2 i (by omega) (by omega)

/-- Every column strictly beyond the first central reset emits the same
saturated digit, independent of either end block and of full overflow. -/
theorem center_interior (n : Nat) (d e : Nat → Nat) (L J K c i : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J)
    (hs : Center d L K c) (hc : Extreme c)
    (hi : K+1 ≤ i) (hj : i < L-K) : e i = c := by
  have h0 := center_columns d L K c (i-1) hs (by omega) (by omega)
  have h1 := center_columns d L K c i hs (by omega) hj
  have hb := carry_bounded (columnSum d L) L (columnSum_bounded d L hd.2.1)
    (i-1) (by omega)
  have hp : i-1+1 = i := by omega
  have hcarry : carry (columnSum d L) i =
      (columnSum d L (i-1)+carry (columnSum d L) (i-1))/10 := by
    have h : carry (columnSum d L) (i-1+1) =
        (columnSum d L (i-1)+carry (columnSum d L) (i-1))/10 := rfl
    simpa only [hp] using h
  rw [(successor_digits n d e L J hd he).2 i (by omega), output, hcarry, h0, h1]
  rcases hc with hc | hc <;> subst c <;> omega

theorem center_step (n : Nat) (d e : Nat → Nat) (L J K c : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J)
    (hs : Center d L K c) (hc : Extreme c) (hJ : 2*(K+1) < J) :
    Center e J (K+1) c := by
  have hw := (successor_digits n d e L J hd he).1
  have hb := carry_bounded (columnSum d L) L (columnSum_bounded d L hd.2.1) L (by omega)
  refine ⟨hJ, ?_⟩
  intro i hi hj
  exact center_interior n d e L J K c i hd he hs hc hi (by omega)

theorem center_no_switch (n : Nat) (d e : Nat → Nat) (L J K c c' : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J)
    (hs : Center d L K c) (ht : Center e J K c') (hc : Extreme c)
    (hL : 2*K+2 ≤ L) : c' = c := by
  have hw := (successor_digits n d e L J hd he).1
  have h1 := center_interior n d e L J K c (K+1) hd he hs hc (by omega) (by omega)
  have h2 := ht.2 (K+1) (by omega) (by omega)
  omega

theorem value_units_le (d : Nat → Nat) (K : Nat) (hK : 0 < K) :
    d 0 ≤ value d K := by
  cases K with
  | zero => omega
  | succ K => rw [value_shift]; omega

theorem reverse_block_bounds (n : Nat) (d : Nat → Nat) (L K : Nat)
    (hd : Canonical n d L) (hK : 0 < K) :
    0 < value (reflected d L) K ∧ value (reflected d L) K < 10^K := by
  have hu := value_units_le (reflected d L) K hK
  have hl := hd.2.2.1
  have hp : 0 < L := hd.1
  have he : reflected d L 0 = d (L-1) := by simp [reflected]
  refine ⟨by omega, ?_⟩
  apply value_lt_ten_pow
  intro i _
  exact hd.2.1 _ (by omega)

theorem zero_increment (n : Nat) (d e : Nat → Nat) (L J K : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J)
    (hs : Center d L K 0) (ht : Center e J K 0) (hK : 0 < K) :
    value d K + 1 ≤ value e K := by
  have h0 := center_columns d L K 0 K hs (by omega) (by have h:=hs.1; omega)
  have h1 := ht.2 K (by omega) (by have h:=ht.1; omega)
  have ho := (successor_digits n d e L J hd he).2 K (by have h:=hs.1; omega)
  have hb := carry_bounded (columnSum d L) L (columnSum_bounded d L hd.2.1) K
    (by have h:=hs.1; omega)
  have hz : carry (columnSum d L) K = 0 := by
    simp only [output, h0] at ho
    omega
  have hv := low_block_ledger n d e L J K hd he (by have h:=hs.1; omega)
  have hr := (reverse_block_bounds n d L K hd hK).1
  rw [hz, Nat.zero_mul, Nat.add_zero] at hv
  omega

theorem nine_decrement (n : Nat) (d e : Nat → Nat) (L J K : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e J)
    (hs : Center d L K 9) (ht : Center e J K 9) (hK : 0 < K) :
    value e K + 1 ≤ value d K := by
  have h0 := center_columns d L K 9 K hs (by omega) (by have h:=hs.1; omega)
  have h1 := ht.2 K (by omega) (by have h:=ht.1; omega)
  have ho := (successor_digits n d e L J hd he).2 K (by have h:=hs.1; omega)
  have hb := carry_bounded (columnSum d L) L (columnSum_bounded d L hd.2.1) K
    (by have h:=hs.1; omega)
  have hz : carry (columnSum d L) K = 1 := by
    simp only [output, h0] at ho
    omega
  have hv := low_block_ledger n d e L J K hd he (by have h:=hs.1; omega)
  have hr := (reverse_block_bounds n d L K hd hK).2
  rw [hz, Nat.one_mul] at hv
  omega

end PaperSaturatedReturn
