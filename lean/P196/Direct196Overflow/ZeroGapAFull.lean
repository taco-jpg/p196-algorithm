import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ZeroGapAValue
import P196.Direct196Overflow.ForwardPrefix

/-! Complete A: exact full-word symmetry, the existing actual196 W3 guard,
and ordinary values. No inverse closure or trajectory is regenerated. -/
namespace Direct196Overflow.ZeroGapAFull
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge Agent124.CodeCert Agent124.Forward
open Direct196Overflow.ZeroGapBValue
set_option Elab.async false
set_option maxRecDepth 100000

def zeroFive (m : Nat) : List Nat :=
  14 :: 5 :: (List.replicate (m + 1) 0 ++ [5,14])
def zeroFourteen (m : Nat) : List Nat :=
  14 :: 14 :: (List.replicate (m + 1) 0 ++ [14,14])
def nineFourteen (m : Nat) : List Nat :=
  14 :: 14 :: (List.replicate (m + 1) 9 ++ [14,14])

private theorem row_tail (q : Nat → Nat) (m x c a b : Nat)
    (ha : Admissible (m + 5) q)
    (hp : wordPrefix q (m + 5) =
      14 :: x :: c :: (List.replicate m c ++ [a,b])) :
    a = x ∧ b = 14 := by
  let w := 14 :: x :: c :: (List.replicate m c ++ [a,b])
  have h0 : q 0 = 14 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) w hp 0 (by omega)
  have h1 : q 1 = x := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) w hp 1 (by omega)
  have hta : w.getD (m + 3) 0 = a := by
    change (List.replicate m c ++ [a,b]).getD m 0 = a
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp
  have htb : w.getD (m + 4) 0 = b := by
    change (List.replicate m c ++ [a,b]).getD (m + 1) 0 = b
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp only [List.length_replicate]
    rw [show m + 1 - m = 1 by omega] <;> rfl
  have hqa := (ZeroGapBWhole.prefix_value q (m + 5) w hp
    (m + 3) (by omega)).trans hta
  have hqb := (ZeroGapBWhole.prefix_value q (m + 5) w hp
    (m + 4) (by omega)).trans htb
  have hs0 := ha.2.2.2.1 0 (by omega)
  have hs1 := ha.2.2.2.1 1 (by omega)
  rw [h0, show m + 5 - 1 - 0 = m + 4 by omega, hqb] at hs0
  rw [h1, show m + 5 - 1 - 1 = m + 3 by omega, hqa] at hs1
  exact ⟨hs1.symm, hs0.symm⟩

private theorem nine_odd (q : Nat → Nat) (m : Nat)
    (ha : Admissible (m + 5) q)
    (hp : wordPrefix q (m + 5) = nineFourteen m) :
    m % 2 = 1 := by
  by_cases ho : m % 2 = 1
  · exact ho
  · exfalso
    have hmod := Nat.mod_lt m (show 0 < 2 by decide)
    have he : m % 2 = 0 := by omega
    let i := (m + 5) / 2
    have hi : i < m + 5 := by dsimp [i]; omega
    have hlo : 2 ≤ i := by dsimp [i]; omega
    have hmid : i - 2 < m + 1 := by dsimp [i]; omega
    have hc : i = m + 5 - 1 - i := by dsimp [i]; omega
    have hv := ZeroGapBWhole.prefix_value q (m + 5) (nineFourteen m) hp i hi
    have hn : (nineFourteen m).getD i 0 = 9 := by
      unfold nineFourteen
      rw [show i = (i - 2) + 2 by omega]
      change (List.replicate (m + 1) 9 ++ [14,14]).getD (i - 2) 0 = 9
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hmid)]
      simp [List.getElem?_replicate, hmid]
    have hqi := hv.trans hn
    have hpar := ha.2.2.2.2 i hi hc
    rw [hqi] at hpar
    omega

/-- At the actual full predecessor width, reflection leaves three of the
existing ASecond rows. The nine-filled case has odd m. -/
theorem source_classification (q : Nat → Nat) (m : Nat)
    (ha : Admissible (m + 5) q) (hhead : q 0 = 14)
    (hrows : wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsZero m) :
    wordPrefix q (m + 5) = zeroFive m ∨
    wordPrefix q (m + 5) = zeroFourteen m ∨
    (m % 2 = 1 ∧ wordPrefix q (m + 5) = nineFourteen m) := by
  simp [ZeroGapASecond.rowsZero, ZeroGapASecond.join] at hrows
  rcases hrows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have hv : q 0 = 2 := by
      simpa using ZeroGapBWhole.prefix_value q (m + 5) _ h0 0 (by omega)
    omega
  · rcases row_tail q m 5 0 5 5 ha h1 with ⟨ha',hb'⟩
    omega
  · exact Or.inl (by simpa [zeroFive, List.replicate_succ] using h2)
  · rcases row_tail q m 5 0 14 5 ha h3 with ⟨ha',hb'⟩
    omega
  · rcases row_tail q m 5 0 14 14 ha h4 with ⟨ha',hb'⟩
    omega
  · rcases row_tail q m 14 0 5 5 ha h5 with ⟨ha',hb'⟩
    omega
  · rcases row_tail q m 14 0 5 14 ha h6 with ⟨ha',hb'⟩
    omega
  · rcases row_tail q m 14 0 14 5 ha h7 with ⟨ha',hb'⟩
    omega
  · exact Or.inr (Or.inl (by simpa [zeroFourteen, List.replicate_succ] using h8))
  · rcases row_tail q m 14 9 14 5 ha h9 with ⟨ha',hb'⟩
    omega
  · have hn : wordPrefix q (m + 5) = nineFourteen m := by
      simpa [nineFourteen, List.replicate_succ] using h10
    exact Or.inr (Or.inr ⟨nine_odd q m ha hn,hn⟩)

private theorem excluded_zeroFive :
    lookupC Agent124.FwdW3.fset (SevenColumn.Certificate.wordCode [14,5,0]) = none := by
  decide +kernel

private theorem forms_length (m : Nat) :
    (zeroFourteen m).length = m + 5 ∧
    (nineFourteen m).length = m + 5 := by
  constructor <;>
    simp only [zeroFourteen, nineFourteen, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil] <;> omega

private theorem zero_value (m : Nat) :
    wordValue (zeroFourteen m) = 154 * (10 ^ (m + 3) + 1) := by
  have hp : 10 ^ (m + 3) = 10 ^ (m + 1) * 100 := by
    change 10 ^ ((m + 1) + 2) = 10 ^ (m + 1) * 10 ^ 2
    exact Nat.pow_add _ _ _
  unfold zeroFourteen
  rw [wordValue_cons, wordValue_cons, zero_prefix, hp]
  change 14 + 10 * (14 + 10 * (10 ^ (m + 1) * 154)) =
    154 * (10 ^ (m + 1) * 100 + 1)
  omega

private theorem nine_value (m : Nat) :
    wordValue (nineFourteen m) = 155 * 10 ^ (m + 3) + 54 := by
  have hr := nine_prefix (m + 1) [14,14]
  change wordValue (List.replicate (m + 1) 9 ++ [14,14]) + 1 =
    10 ^ (m + 1) * 155 at hr
  have hp : 10 ^ (m + 3) = 10 ^ (m + 1) * 100 := by
    change 10 ^ ((m + 1) + 2) = 10 ^ (m + 1) * 10 ^ 2
    exact Nat.pow_add _ _ _
  unfold nineFourteen
  rw [wordValue_cons, wordValue_cons, hp]
  omega

private theorem no_late_zeroFive (t m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d (m + 5)) (ht : 100 ≤ t)
    (hp : wordPrefix (columnSum d (m + 5)) (m + 5) = zeroFive m) :
    False := by
  have htake := congrArg (fun w : List Nat => w.take 3) hp
  have hk : 3 ≤ m + 5 := by omega
  have hprojection :
      (wordPrefix (columnSum d (m + 5)) (m + 5)).take 3 =
        wordPrefix (columnSum d (m + 5)) 3 := by
    simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
      Nat.min_eq_left hk]
  change (wordPrefix (columnSum d (m + 5)) (m + 5)).take 3 =
    (zeroFive m).take 3 at htake
  rw [hprojection] at htake
  have hpre : wordPrefix (columnSum d (m + 5)) 3 = [14,5,0] := by
    simpa [zeroFive, List.replicate_succ] using htake
  have hmem := (ForwardPrefix.late_prefix_mem t (m + 5) d hcan ht).2
  unfold Mem at hmem
  rw [hpre, excluded_zeroFive] at hmem
  exact Bool.false_ne_true hmem

/-- A complete A word at actual196 time at least102 has one of two exact
ordinary preceding values. The canonical source at t-2, its overflowing
carry and its complete coefficient word are retained. -/
theorem actual196_full_previous_values (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0) :
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (m + 5) ∧
      DecimalDigits.carry (columnSum f (m + 5)) (m + 5) = 1 ∧
      ((wordPrefix (columnSum f (m + 5)) (m + 5) = zeroFourteen m ∧
        orbit 196 (t - 1) = 154 * (10 ^ (m + 3) + 1)) ∨
       (m % 2 = 1 ∧
        wordPrefix (columnSum f (m + 5)) (m + 5) = nineFourteen m ∧
        orbit 196 (t - 1) = 155 * 10 ^ (m + 3) + 54)) := by
  obtain ⟨e,he,_,hcases,_⟩ :=
    ZeroGap196Strong.previous_A_prefix t (m + 6) m 0 d
      (by omega) hcan (Or.inl rfl) (by omega) hp
  have hsource : wordPrefix (columnSum e (m + 6)) (m + 5) =
      ZeroGapA.source m 10 := by
    rcases hcases with h | h
    · exact h.2
    · have hb := h.1
      omega
  obtain ⟨f,hf,hcarry,hhead,hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix (t - 1) (m + 6) m 10 e
      (by omega) hm (by omega) he (Or.inl rfl) hsource
  have hw : m + 6 - 1 = m + 5 := by omega
  have htt : (t - 1) - 1 = t - 2 := by omega
  rw [hw, htt] at hf
  rw [hw] at hcarry hhead hrows
  have hzero : wordPrefix (columnSum f (m + 5)) (m + 5) ∈
      ZeroGapASecond.rowsZero m := by
    rcases hrows with h | h
    · exact h.2
    · have hb := h.1
      omega
  have hstep := step_eq_word_value (orbit 196 (t - 2)) f
    (columnSum f (m + 5)) (m + 5) hf (fun _ _ => rfl)
  change orbit 196 ((t - 2) + 1) =
    value (columnSum f (m + 5)) (m + 5) at hstep
  rw [show (t - 2) + 1 = t - 1 by omega] at hstep
  have hclass := source_classification (columnSum f (m + 5)) m
    (canonical_admissible _ _ _ hf) hhead hzero
  refine ⟨f,hf,hcarry,?_⟩
  rcases hclass with hbad | hzero | ⟨hodd,hnine⟩
  · exact False.elim (no_late_zeroFive (t - 2) m f hf (by omega) hbad)
  · refine Or.inl ⟨hzero,?_⟩
    exact hstep.trans
      ((ZeroGapAValue.prefix_wordValue (columnSum f (m + 5)) (m + 5)
        (zeroFourteen m) hzero (forms_length m).1).trans (zero_value m))
  · refine Or.inr ⟨hodd,hnine,?_⟩
    exact hstep.trans
      ((ZeroGapAValue.prefix_wordValue (columnSum f (m + 5)) (m + 5)
        (nineFourteen m) hnine (forms_length m).2).trans (nine_value m))

#print axioms source_classification
#print axioms actual196_full_previous_values

end Direct196Overflow.ZeroGapAFull
