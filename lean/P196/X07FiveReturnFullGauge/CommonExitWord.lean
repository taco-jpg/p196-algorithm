import P196.X07FiveReturnFullGauge.Main

/-!
The literal complement word at the common T3/T5 next-exit quotient.
This module only binds a numeric complement to its entire bounded digit
list and excludes the full T5 signed-word fibre. The known scalar chain
and its ordinary-orbit interpretation are supplied by their own modules.

Canonical digit recovery is reused after appending the same leading one
to two padded words. No numeric-prefix bridge or next-exit dynamics is
imported or reproved here.
-/

namespace X07FiveReturnFullGauge

open Agent120.Neutral PaperX07PalindromicSources

private theorem append_one_canonical (A : List Nat)
    (ha : ∀ a ∈ A, a < 10) : Canonical 10 (A ++ [1]) := by
  refine ⟨?_, ?_⟩
  · intro a hm
    have hm' : a ∈ A ∨ a = 1 := by simpa using hm
    rcases hm' with hmem | heq
    · exact ha a hmem
    · subst a
      decide
  · have hlast : (A ++ [1]).getLast? = some 1 := by
      rw [List.getLast?_append] <;> rfl
    rw [hlast]
    decide

/-- Fixed padding is retained by first adding a common nonzero leading
digit, then consuming the established canonical digit recovery theorem. -/
private theorem bounded_value_injective (A B : List Nat)
    (ha : ∀ a ∈ A, a < 10) (hb : ∀ b ∈ B, b < 10)
    (hl : A.length = B.length) (hv : val 10 A = val 10 B) : A = B := by
  have hv' : val 10 (A ++ [1]) = val 10 (B ++ [1]) := by
    simp only [val_append, val_cons, val_nil, Nat.mul_zero,
      Nat.add_zero, Nat.mul_one, hv, hl]
  have hd := congrArg (digits 10) hv'
  rw [digits_val 10 (by decide) (A ++ [1]) (append_one_canonical A ha),
    digits_val 10 (by decide) (B ++ [1]) (append_one_canonical B hb)] at hd
  have hr := congrArg List.reverse hd
  simp only [List.reverse_append] at hr
  have htail : A.reverse = B.reverse := (List.cons.inj hr).2
  have hback := congrArg List.reverse htail
  simpa only [List.reverse_reverse] using hback

private def exitComplementDigits (n : Nat) : List Nat :=
  [8, 7] ++ List.replicate n 9 ++ [1, 1]

private theorem exit_complement_bounded (n : Nat) :
    ∀ a ∈ exitComplementDigits n, a < 10 := by
  intro a ha
  simp [exitComplementDigits, List.mem_append, List.mem_replicate] at ha
  omega

private theorem exit_complement_value (n : Nat) :
    val 10 (exitComplementDigits n) = 12 * 10^(n+2) - 22 := by
  have hn := X07FiveReturn.value_nines n
  unfold exitComplementDigits
  simp [val_append, Nat.pow_add]
  omega

private theorem exit_complement_prefix (n : Nat) :
    (signedDifferences (exitComplementDigits n)).take 2 = [7, 6] := by
  unfold exitComplementDigits signedDifferences
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.reverse_replicate, List.append_assoc] <;> rfl

/-- Every bounded k-place realization of the numeric complement is the
same full padded word. The width-four boundary is included. -/
theorem common_exit_complement_word (k : Nat) (A : List Nat)
    (hk : 4 ≤ k) (ha : ∀ a ∈ A, a < 10) (hl : A.length = k)
    (hv : val 10 A = 12 * 10^(k-2) - 22) :
    A = [8, 7] ++ List.replicate (k-4) 9 ++ [1, 1] := by
  have hbLen : (exitComplementDigits (k-4)).length = k := by
    simp only [exitComplementDigits, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate]
    omega
  have hbVal : val 10 (exitComplementDigits (k-4)) =
      12 * 10^(k-2) - 22 := by
    simpa only [show k-4+2 = k-2 by omega] using exit_complement_value (k-4)
  exact bounded_value_injective A (exitComplementDigits (k-4)) ha
    (exit_complement_bounded (k-4)) (hl.trans hbLen.symm) (hv.trans hbVal.symm)

/-- The signed prefix belongs to the actual bounded complement word,
without supplying any independent numeric-prefix or ancestry hypothesis. -/
theorem common_exit_complement_signed_prefix (k : Nat) (A : List Nat)
    (hk : 4 ≤ k) (ha : ∀ a ∈ A, a < 10) (hl : A.length = k)
    (hv : val 10 A = 12 * 10^(k-2) - 22) :
    (signedDifferences A).take 2 = [7, 6] := by
  rw [common_exit_complement_word k A hk ha hl hv]
  exact exit_complement_prefix (k-4)

/-- At the same actual exponent, the common exit quotient cannot realize
the full T5 source predicate. For k=4 the source's own width bound already
prevents membership; all larger widths use the actual complement witness. -/
theorem common_exit_no_full_five_source (k : Nat) (hk : 4 ≤ k) :
    ¬ FamilySource k (88 * 10^(k-2) + 22) := by
  intro hs
  obtain ⟨hmin, _, A, hA, hq⟩ := hs
  have hw : k-5+5 = k := by omega
  have hl := realization_length (k-5) A hA
  rw [hw] at hl
  have hqA : 10^k - val 10 A = 88 * 10^(k-2) + 22 := by
    simpa only [gaugeQuotient, hw] using hq
  have hc := PaperX07Renewal.comp_value A hA.1
  rw [hl] at hc
  have hpower : 10^k = 100 * 10^(k-2) := by
    calc
      10^k = 10^((k-2)+2) := congrArg (fun t : Nat => (10 : Nat)^t) (by omega)
      _ = 100 * 10^(k-2) := by
        rw [Nat.pow_add]
        simp only [show 10^2 = 100 by decide, Nat.mul_comm]
  have hv : val 10 A = 12 * 10^(k-2) - 22 := by omega
  have hp := common_exit_complement_signed_prefix k A hk hA.1 hl hv
  have he : (signedDifferences A).take 2 = (pattern (k-5)).take 2 :=
    congrArg (fun w : List Int => w.take 2) hA.2
  rw [hp] at he
  simp [pattern] at he

/-- Original-width form matching the existing common T3/T5 exit notation,
including h=3. This supplies no new assertion about the preceding dynamics. -/
theorem next_exit_no_full_five_source_from_word (h : Nat) (hh : 3 ≤ h) :
    ¬ FamilySource (h+1) (88 * 10^(h-1) + 22) := by
  simpa only [show h+1-2 = h-1 by omega] using
    common_exit_no_full_five_source (h+1) (by omega)

end X07FiveReturnFullGauge

#print axioms X07FiveReturnFullGauge.common_exit_complement_word
#print axioms X07FiveReturnFullGauge.common_exit_complement_signed_prefix
#print axioms X07FiveReturnFullGauge.common_exit_no_full_five_source
#print axioms X07FiveReturnFullGauge.next_exit_no_full_five_source_from_word
