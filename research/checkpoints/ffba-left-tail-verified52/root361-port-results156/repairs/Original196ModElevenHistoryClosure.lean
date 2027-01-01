import P196.Original196ModElevenHistoryDomain

/-!
Forward closure of the exact original196 history domain.
The physical image guard uses the full coefficient value modulo11.
Equal complete folded words are transported only through admissible
symmetric original sources. Every startup case is retained.
-/

namespace Agent107.FoldedTransducer.ModElevenHistoryClosure

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer.FirstCountFourModEleven
open Agent107.FoldedTransducer.ModElevenHistoryDomain

/-- Accepted numeric modular preservation transfers to the original
coefficient update through exact canonical representations. -/
theorem admissible_next_value_mod11_zero
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hz : value q L % 11 = 0) :
    value (nextColumns q L) (nextWidth q L) % 11 = 0 := by
  obtain ⟨n, d, hn, hCan, hRep⟩ := valid_word_realizable q L
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  have hValue := step_eq_word_value n d q L hCan hRep
  obtain ⟨e, hNextCan, hNextRep⟩ := representation_next n d q L hCan hRep
  have hNextValue := step_eq_word_value (Lychrel196.step n) e
    (nextColumns q L) (nextWidth q L) hNextCan hNextRep
  have hUpdate : Lychrel196.step (value q L) =
      value (nextColumns q L) (nextWidth q L) :=
    (congrArg Lychrel196.step hValue).symm.trans hNextValue
  have hd : 11 ∣ value q L := Nat.dvd_of_mod_eq_zero hz
  have hs : Lychrel196.step (value q L) % 11 = 0 :=
    Nat.mod_eq_zero_of_dvd (AstraModular.step_preserves_dvd11 (value q L) hd)
  exact (congrArg (fun n : Nat => n % 11) hUpdate).symm.trans hs

private theorem foldPrefix_congr
    (L : Nat) (q r : Nat → Nat) (h : ∀ i, i < L → q i = r i) :
    foldPrefix L q = foldPrefix L r := by
  have hf : (fun i : Fin (L / 2) => q i.val) =
      (fun i : Fin (L / 2) => r i.val) := by
    funext i
    have hd := Nat.div_le_self L 2
    exact h i.val (by have := i.isLt; omega)
  have hp : List.ofFn (fun i : Fin (L / 2) => q i.val) =
      List.ofFn (fun i : Fin (L / 2) => r i.val) :=
    congrArg (fun f : Fin (L / 2) → Nat => List.ofFn f) hf
  have hc : inputCenter L q = inputCenter L r := by
    by_cases he : L % 2 = 0
    · simp only [inputCenter, if_pos he]
    · have hm := Nat.mod_lt L (by decide : 0 < 2)
      have hd := Nat.mod_add_div L 2
      have hi : L / 2 < L := by omega
      have hh := congrArg (fun n : Nat => (some n : Option Nat)) (h (L / 2) hi)
      simpa only [inputCenter, if_neg he] using hh
  change (⟨List.ofFn (fun i : Fin (L / 2) => q i.val), inputCenter L q⟩ : Word) =
    ⟨List.ofFn (fun i : Fin (L / 2) => r i.val), inputCenter L r⟩
  rw [hp] <;> rw [hc]

/-- A complete folded word determines the original width and every
coefficient inside that width when both sources are admissible. -/
private theorem admissible_foldPrefix_injective
    (L M : Nat) (q r : Nat → Nat) (hq : Admissible L q) (hr : Admissible M r)
    (heq : foldPrefix L q = foldPrefix M r) :
    L = M ∧ ∀ i, i < L → q i = r i := by
  have hp := congrArg (fun w : Word => w.pairs.length) heq
  change (List.ofFn (fun i : Fin (L / 2) => q i.val)).length =
    (List.ofFn (fun i : Fin (M / 2) => r i.val)).length at hp
  simp only [List.length_ofFn] at hp
  have hc := congrArg Word.center heq
  change inputCenter L q = inputCenter M r at hc
  have hLm := Nat.mod_lt L (by decide : 0 < 2)
  have hMm := Nat.mod_lt M (by decide : 0 < 2)
  have hLd := Nat.mod_add_div L 2
  have hMd := Nat.mod_add_div M 2
  have hWidth : L = M := by
    by_cases hL : L % 2 = 0
    · by_cases hM : M % 2 = 0
      · omega
      · have hf : (none : Option Nat) = some (r (M / 2)) := by
          simpa only [inputCenter, if_pos hL, if_neg hM] using hc
        cases hf
    · by_cases hM : M % 2 = 0
      · have hf : (some (q (L / 2)) : Option Nat) = none := by
          simpa only [inputCenter, if_neg hL, if_pos hM] using hc
        cases hf
      · omega
  subst M
  refine ⟨rfl, ?_⟩
  have hLow : ∀ i, i < L / 2 → q i = r i := by
    intro i hi
    have hh := congrArg (fun w : Word => w.pairs.getD i 0) heq
    change (List.ofFn (fun j : Fin (L / 2) => q j.val)).getD i 0 =
      (List.ofFn (fun j : Fin (L / 2) => r j.val)).getD i 0 at hh
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dif_pos hi, Option.getD_some] using hh
  intro i hi
  by_cases hLeft : i < L / 2
  · exact hLow i hLeft
  · by_cases hRight : L - 1 - i < L / 2
    · exact (hq.2.2.2.1 i hi).trans
        ((hLow (L - 1 - i) hRight).trans (hr.2.2.2.1 i hi).symm)
    · have hIndex : i = L / 2 := by omega
      have hOdd : L % 2 ≠ 0 := by omega
      have hSome : (some (q (L / 2)) : Option Nat) = some (r (L / 2)) := by
        simpa only [inputCenter, if_neg hOdd] using hc
      have hCenter : q (L / 2) = r (L / 2) :=
        congrArg (fun o : Option Nat => o.getD 0) hSome
      simpa only [hIndex] using hCenter

private theorem foldPrefix_step_congr
    (L M : Nat) (q r : Nat → Nat) (hq : Admissible L q) (hr : Admissible M r)
    (heq : foldPrefix L q = foldPrefix M r) :
    foldPrefix (nextWidth q L) (nextColumns q L) =
      foldPrefix (nextWidth r M) (nextColumns r M) := by
  obtain ⟨hWidth, hCoeffs⟩ := admissible_foldPrefix_injective L M q r hq hr heq
  subst M
  have hCarry : carry q L = carry r L :=
    carry_congr_upto q r L hCoeffs L (Nat.le_refl L)
  have hNextWidth : nextWidth q L = nextWidth r L := by
    simp only [nextWidth, hCarry]
  have hNextCoeffs : ∀ i, i < nextWidth q L →
      nextColumns q L i = nextColumns r L i := by
    intro i hi
    by_cases hz : carry q L = 0
    · have hz' : carry r L = 0 := hCarry.symm.trans hz
      have hiL : i < L := by
        simpa only [nextWidth, if_pos hz] using hi
      have hm : L - 1 - i < L := by omega
      have hLeft := output_congr_upto q r L hCoeffs i hiL
      have hRight := output_congr_upto q r L hCoeffs (L - 1 - i) hm
      simp only [nextColumns, if_pos hz, if_pos hz', columnSum, reflected]
      calc
        output q i + output q (L - 1 - i) =
            output r i + output q (L - 1 - i) := by rw [hLeft]
        _ = output r i + output r (L - 1 - i) := by rw [hRight]
    · have hz' : carry r L ≠ 0 := by
        intro h
        exact hz (hCarry.trans h)
      have hLeft := extended_congr_upto q r L hCoeffs i
      have hRight := extended_congr_upto q r L hCoeffs (L + 1 - 1 - i)
      simp only [nextColumns, if_neg hz, if_neg hz', columnSum, reflected]
      calc
        extended q L i + extended q L (L + 1 - 1 - i) =
            extended r L i + extended q L (L + 1 - 1 - i) := by rw [hLeft]
        _ = extended r L i + extended r L (L + 1 - 1 - i) := by rw [hRight]
  calc
    foldPrefix (nextWidth q L) (nextColumns q L) =
        foldPrefix (nextWidth q L) (nextColumns r L) :=
      foldPrefix_congr (nextWidth q L) (nextColumns q L) (nextColumns r L) hNextCoeffs
    _ = foldPrefix (nextWidth r L) (nextColumns r L) := by rw [hNextWidth]

private theorem startup_exact (w : Word) (hw : w ∈ startup) :
    ∃ i : Fin 6, foldPrefix (iterPairs seed196Columns 3 i.val).1
      (iterPairs seed196Columns 3 i.val).2 = w := by
  simp only [startup, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h0 | h1 | h2 | h3 | h4 | h5
  · subst w
    exact ⟨⟨0, by decide⟩, by decide⟩
  · subst w
    exact ⟨⟨1, by decide⟩, by decide⟩
  · subst w
    exact ⟨⟨2, by decide⟩, by decide⟩
  · subst w
    exact ⟨⟨3, by decide⟩, by decide⟩
  · subst w
    exact ⟨⟨4, by decide⟩, by decide⟩
  · subst w
    exact ⟨⟨5, by decide⟩, by decide⟩

/-- Exact physical-image membership is preserved for every admissible
representative of the same complete folded word. -/
theorem mod_eleven_image_forward_closed
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hImage : ModElevenImage (foldPrefix L q)) :
    ModElevenImage (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  obtain ⟨M, r, hAdmissible, hZero, hWord⟩ := hImage
  have hNextAdmissible := NormalizationBridge.admissible_next r M hAdmissible
  have hNextZero := admissible_next_value_mod11_zero M r hAdmissible hZero
  obtain ⟨hWidth, hCoeffs⟩ := admissible_foldPrefix_injective
    L (nextWidth r M) q (nextColumns r M) ha hNextAdmissible hWord.symm
  have hValue : value q L = value (nextColumns r M) (nextWidth r M) := by
    calc
      value q L = value (nextColumns r M) L :=
        value_congr q (nextColumns r M) L hCoeffs
      _ = value (nextColumns r M) (nextWidth r M) := by rw [hWidth]
  have hZeroQ : value q L % 11 = 0 :=
    (congrArg (fun n : Nat => n % 11) hValue).trans hNextZero
  exact ⟨L, q, ha, hZeroQ, rfl⟩

/-- The exact original history domain is forward closed for all admissible
sources. The original six startup words are handled explicitly. -/
theorem history_domain_forward_closed
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hDomain : HistoryDomain (foldPrefix L q)) :
    HistoryDomain (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  rcases hDomain with hStartup | hImage
  · obtain ⟨i, hWord⟩ := startup_exact (foldPrefix L q) hStartup
    have hSeed : Admissible 3 seed196Columns :=
      NormalizationBridge.canonical_admissible
        196 DecimalWidthGrowth.digits196 3 seed196_canonical
    have hOriginal := CarryHistory.iterPairs_admissible seed196Columns 3 i.val hSeed
    have hStep := foldPrefix_step_congr
      (iterPairs seed196Columns 3 i.val).1 L
      (iterPairs seed196Columns 3 i.val).2 q hOriginal ha hWord
    have hNext := ModElevenHistoryDomain.literal_all_times (i.val + 1)
    change HistoryDomain
      (foldPrefix
        (nextWidth (iterPairs seed196Columns 3 i.val).2
          (iterPairs seed196Columns 3 i.val).1)
        (nextColumns (iterPairs seed196Columns 3 i.val).2
          (iterPairs seed196Columns 3 i.val).1)) at hNext
    exact Eq.mp (congrArg HistoryDomain hStep) hNext
  · exact Or.inr (mod_eleven_image_forward_closed L q ha hImage)

#print axioms admissible_next_value_mod11_zero
#print axioms mod_eleven_image_forward_closed
#print axioms history_domain_forward_closed

end Agent107.FoldedTransducer.ModElevenHistoryClosure
