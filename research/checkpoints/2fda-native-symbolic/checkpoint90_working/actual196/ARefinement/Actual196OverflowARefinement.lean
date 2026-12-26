import P196.Actual196OverflowPredecessor
import P196.Direct196Overflow.AFirstHitReducedCoverage
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
# A same-orbit refinement of the overflowing first-palindrome A branch

This file derives an actual-history consequence from the recovered
ZeroGapASecondActual theorem and the full-word overflow predecessor
restriction. It does not replace the old exact inverse classification.

An actual A-source with a nonempty zero gap already has an actual
overflowing predecessor, by the old theorem. If its complete coefficient
word belongs to Blocks, the new full-word restriction makes that same
word ShortBlocks. In particular the A follower11, whose preceding
A-source has an internal coefficient15, cannot precede an overflowing
palindrome on the decimal196 orbit.

The final theorem removes that follower11 alternative from the old
first-hit coverage, retains the actual A-source witness and its complete
ShortBlocks condition, and leaves the entire old B alternative unchanged.
The A follower0 branch and the B branch are not excluded here. No temporal
ReturningRightCap, bounded ancestry or decimal196 conjecture is asserted.

SOURCE ONLY: all new sources remain strict pending. The first actual196
three-source run failed in data restoration before target Lean invocation.
-/

namespace OverflowPalindromeARefinement

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowPalindromeBlocks
open OverflowPalindromePredecessor Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- Finite word equality uses only the physical coefficient interval. -/
private theorem word_congr_upto (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) :
    ∀ i n, i + n ≤ L → word q i n = word r i n := by
  intro i n
  induction n generalizing i with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hfit
      simp only [word]
      rw [h i (by omega), ih (i + 1) (by omega)]

private theorem value_mem_word (q : Nat → Nat) :
    ∀ n i j, i ≤ j → j < i + n → q j ∈ word q i n := by
  intro n
  induction n with
  | zero =>
      intro i j hlow hhigh
      omega
  | succ n ih =>
      intro i j hlow hhigh
      change q j ∈ q i :: word q (i + 1) n
      apply List.mem_cons.mpr
      by_cases heq : j = i
      · exact Or.inl (congrArg q heq)
      · exact Or.inr (ih (i + 1) j (by omega) (by omega))

private theorem short_word_avoids_fifteen (xs : List Nat)
    (h : ShortBlocks xs) : 15 ∉ xs := by
  induction h with
  | nil => simp
  | zero _ ih =>
      intro hm
      rcases List.mem_cons.mp hm with heq | htail
      · omega
      · exact ih htail
  | short _ ih =>
      intro hm
      simp only [List.mem_cons] at hm
      rcases hm with heq | heq | heq | htail
      · omega
      · omega
      · omega
      · exact ih htail

/-- Canonical uniqueness identifies the computed next word with the given
canonical witness of that very ordinary successor, including both mirrors. -/
private theorem next_columns_of_canonicals (n : Nat)
    (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W) :
    nextWidth (columnSum d L) L = W ∧
      ∀ i, i < W →
        nextColumns (columnSum d L) L i = columnSum e W i := by
  obtain ⟨f,hf,hrep⟩ :=
    representation_next n d (columnSum d L) L hd (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hf he
  rw [hwidth] at hrep hdigits
  refine ⟨hwidth,?_⟩
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum, reflected]
  rw [hdigits i hi, hdigits (W - 1 - i) (by omega)]

/-- The complete grammar is attached to the actual earlier canonical
witness, not to an independently selected symbolic predecessor. -/
private theorem previous_actual_blocks (t L : Nat) (d e : Nat → Nat)
    (ht : 0 < t)
    (hd : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    Blocks (word (columnSum e L) 0 L) := by
  have htime : (t - 1) + 1 = t := by omega
  have hstep : Canonical (step (orbit 196 (t - 1))) d L := by
    change Canonical (orbit 196 ((t - 1) + 1)) d L
    simpa only [htime] using hd
  obtain ⟨hwidth,hcolumns⟩ :=
    next_columns_of_canonicals (orbit 196 (t - 1)) e d L L he hstep
  have hcarry : DecimalDigits.carry (nextColumns (columnSum e L) L) L = 1 :=
    (carry_congr_upto (nextColumns (columnSum e L) L) (columnSum d L)
      L hcolumns L (Nat.le_refl L)).trans hc
  have hover : DecimalDigits.carry (nextColumns (columnSum e L) L)
      (nextWidth (columnSum e L) L) = 1 := by
    simpa only [hwidth] using hcarry
  have htime2 : (t - 1) + 2 = t + 1 := by omega
  have hpal2 : Palindrome (orbit 196 ((t - 1) + 2)) := by
    simpa only [htime2] using hpal
  exact actual196_overflow_source_blocks (t - 1) L e he hpal2 hover

private theorem source_follower (m a : Nat) :
    (ZeroGapA.source m a).getD (m + 4) 0 = a := by
  change (List.replicate m 0 ++ [5,a]).getD (m + 1) 0 = a
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  rw [List.length_replicate, show m + 1 - m = 1 by omega] <;> simp

/-- Derived same-orbit restriction. The old A-source theorem supplies the
actual overflowing predecessor at time t-1 and width L-1. The complete
current Blocks word consequently lies in ShortBlocks, with the computed
next word still identified with the very same canonical current witness. -/
theorem actual_A_source_short_blocks (t L m a : Nat) (d : Nat → Nat)
    (ht : 1 < t) (hm : 1 ≤ m) (hfit : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (ha : a = 10 ∨ a = 15)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.source m a)
    (hb : Blocks (word (columnSum d L) 0 L)) :
    ShortBlocks (word (columnSum d L) 0 L) ∧
      ∃ f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        nextWidth (columnSum f (L - 1)) (L - 1) = L ∧
        ∀ i, i < L →
          nextColumns (columnSum f (L - 1)) (L - 1) i =
            columnSum d L i := by
  obtain ⟨f,hf,hcarry,_hhead,_hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix t L m a d
      ht hm hfit hcan ha hp
  have htime : (t - 1) + 1 = t := by omega
  have hstep : Canonical (step (orbit 196 (t - 1))) d L := by
    change Canonical (orbit 196 ((t - 1) + 1)) d L
    simpa only [htime] using hcan
  obtain ⟨hwidth,hcolumns⟩ :=
    next_columns_of_canonicals (orbit 196 (t - 1)) f d (L - 1) L hf hstep
  have hlength : (L - 1) + 1 = L := by omega
  have hword :
      word (nextColumns (columnSum f (L - 1)) (L - 1)) 0 ((L - 1) + 1) =
        word (columnSum d L) 0 L := by
    rw [hlength]
    exact word_congr_upto
      (nextColumns (columnSum f (L - 1)) (L - 1)) (columnSum d L)
      L hcolumns 0 L (by omega)
  have hb' : Blocks
      (word (nextColumns (columnSum f (L - 1)) (L - 1)) 0 ((L - 1) + 1)) := by
    simpa only [hword] using hb
  have hshort := overflow_predecessor_short_blocks
    (columnSum f (L - 1)) (L - 1)
    (canonical_admissible (orbit 196 (t - 1)) f (L - 1) hf)
    hcarry hb'
  refine ⟨?_,f,hf,hcarry,hwidth,hcolumns⟩
  simpa only [hword] using hshort

/-- The actual A follower11 branch cannot produce an overflowing
palindrome. Its actual previous A-source contains the internal symbol15,
but that entire source must be ShortBlocks by its actual overflow ancestor. -/
theorem actual_A_eleven_palindrome_impossible (t L m : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hfit : m + 5 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 11)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) : False := by
  obtain ⟨e,he,_hce,hsource,hwidth⟩ :=
    ZeroGap196Strong.previous_A_prefix t L m 11 d
      (by omega) hcan (Or.inr rfl) hfit hp
  have hsource15 :
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 := by
    rcases hsource with ⟨hzero,_⟩ | ⟨_,hfifteen⟩
    · omega
    · exact hfifteen
  have hwide : 2 * m + 10 ≤ L := by
    rcases hwidth with ⟨_,hzero⟩ | ⟨hzero,_⟩ | ⟨_,hbound⟩
    · omega
    · omega
    · exact hbound
  have hb := previous_actual_blocks t L d e (by omega) hcan he hc hpal
  have hshort := (actual_A_source_short_blocks (t - 1) L m 15 e
    (by omega) hm (by omega) he (Or.inr rfl) hsource15 hb).1
  have hvalue : columnSum e L (m + 4) = 15 :=
    (ZeroGapBWhole.prefix_value (columnSum e L) (m + 5)
      (ZeroGapA.source m 15) hsource15 (m + 4) (by omega)).trans
        (source_follower m 15)
  have hmem : 15 ∈ word (columnSum e L) 0 L := by
    have h := value_mem_word (columnSum e L) L 0 (m + 4)
      (Nat.zero_le _) (by omega)
    simpa only [hvalue] using h
  exact short_word_avoids_fifteen _ hshort hmem

/-- Refine the existing overflowing first-hit coverage. Only the A
follower0 branch survives on the A side. Its actual source at t-1 is a
complete ShortBlocks word; the source at t-2 is canonical at width L-1
with actual carry1. The old B alternative, including its width/centre
alternative, is retained literally. Neither surviving branch is ruled out. -/
theorem actual_first_hit_overflow_reduced_A_or_B (t L : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m, 4 ≤ m ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
        2 * m + 9 ≤ L ∧
        ShortBlocks (word (columnSum e L) 0 L) ∧
        ∃ f : Nat → Nat,
          Canonical (orbit 196 (t - 2)) f (L - 1) ∧
          DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
          nextWidth (columnSum f (L - 1)) (L - 1) = L ∧
          ∀ i, i < L →
            nextColumns (columnSum f (L - 1)) (L - 1) i =
              columnSum e L i) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L)) := by
  rcases AFirstHitReducedCoverage.actual_first_hit_overflow_gap_coverage
    t L d ht hcan hc hfirst hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,he,hce,hsource,hwidth⟩ := hA
    rcases hb with hzero | heleven
    · subst b
      have hsource10 :
          wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 := by
        rcases hsource with ⟨_,hsource10⟩ | ⟨hbad,_⟩
        · exact hsource10
        · omega
      have hwide : 2 * m + 9 ≤ L := by
        rcases hwidth with ⟨_,hbound⟩ | ⟨hbad,_⟩
        · exact hbound
        · omega
      have hb' := previous_actual_blocks t L d e (by omega) hcan he hc hpal
      obtain ⟨hshort,f,hf,hcf,hwf,hcolumns⟩ :=
        actual_A_source_short_blocks (t - 1) L m 10 e
          (by omega) (by omega) (by omega) he (Or.inl rfl) hsource10 hb'
      have htime : (t - 1) - 1 = t - 2 := by omega
      have hf' : Canonical (orbit 196 (t - 2)) f (L - 1) := by
        simpa only [htime] using hf
      exact Or.inl ⟨m,hm,hfit,hprefix,e,he,hce,hsource10,hwide,
        hshort,f,hf',hcf,hwf,hcolumns⟩
    · subst b
      exact False.elim
        (actual_A_eleven_palindrome_impossible t L m d
          (by omega) (by omega) hcan hfit hprefix hc hpal)
  · exact Or.inr hB

#print axioms actual_A_source_short_blocks
#print axioms actual_A_eleven_palindrome_impossible
#print axioms actual_first_hit_overflow_reduced_A_or_B

end OverflowPalindromeARefinement
