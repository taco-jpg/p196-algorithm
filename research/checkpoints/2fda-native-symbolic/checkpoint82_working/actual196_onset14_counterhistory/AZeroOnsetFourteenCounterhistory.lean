import P196.Actual196AZeroAlternatingRise

/-!
# A genuine residue-compatible onset-fourteen counterhistory

This file does not assert any entry from decimal196. It supplies one
ordinary numeric orbit with six genuine transitions and a first
palindrome at step6. Its last four predecessors satisfy the exact
current A0 carry-island conditions with m=7, i=12, j=14 and onset14/9.
The preceding value is also an actual reverse-and-add image.

Thus a seed-independent exclusion of onset14 from these local history
conditions is false. Matching the modulo9/11 cycle and the coarse
width bounds at prospective ages102..108 does not supply the missing
102-step ancestry from196. All new claims remain source-only.
-/

namespace AZeroOnsetFourteenCounterhistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open OverflowPalindromeBlocks OverflowPalindromePredecessor
open Actual196AZeroAlternatingRise

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def seed : Nat := 42555555559239483294444444424

def sDigit (i : Nat) : Nat :=
  ([4,2,4,4,4,4,4,4,4,4,9,2,3,8,4,9,3,2,9,5,5,5,5,5,5,5,5,2,4] : List Nat).getD i 0

def hDigit (i : Nat) : Nat :=
  ([8,4,9,9,9,9,9,9,9,9,8,5,6,7,9,7,7,4,8,0,0,0,0,0,0,0,0,5,8] : List Nat).getD i 0

def gDigit (i : Nat) : Nat :=
  ([6,0,0,0,0,0,0,0,0,0,7,0,4,5,9,5,4,0,7,0,0,0,0,0,0,0,0,0,7,1] : List Nat).getD i 0

def fDigit (i : Nat) : Nat :=
  ([7,7,0,0,0,0,0,0,0,0,7,7,4,9,4,5,0,5,7,7,0,0,0,0,0,0,0,0,7,7] : List Nat).getD i 0

def eDigit (i : Nat) : Nat :=
  ([4,5,1,0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,5,5,1,0,0,0,0,0,0,0,4,5,1] : List Nat).getD i 0

def dDigit (i : Nat) : Nat :=
  ([5,0,6,0,0,0,0,0,0,0,5,0,6,0,0,0,0,0,5,0,6,0,0,0,0,0,0,0,5,0,6] : List Nat).getD i 0

def p : Nat → Nat := columnSum fDigit 30
def q : Nat → Nat := columnSum gDigit 30
def r : Nat → Nat := columnSum hDigit 29

def widthAt (k : Nat) : Nat :=
  ([29,29,30,30,31,31,32] : List Nat).getD k 0

private theorem bounded_of_fin {P : Nat → Prop} (n : Nat)
    (h : ∀ i : Fin n, P i.val) :
    ∀ i, i < n → P i := by
  intro i hi
  exact h ⟨i,hi⟩

private theorem numeric_values :
    orbit seed 1 = 85000000008477976589999999948 ∧
    orbit seed 2 = 170000000007045954070000000006 ∧
    orbit seed 3 = 770000000077505494770000000077 ∧
    orbit seed 4 = 1540000000155000000540000000154 ∧
    orbit seed 5 = 6050000000605000006050000000605 ∧
    orbit seed 6 = 11110000001111000011110000001111 := by decide

private theorem canonical_sDigit :
    Canonical 42555555559239483294444444424 sDigit 29 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_of_fin 29 (by decide)

private theorem canonical_hDigit :
    Canonical 85000000008477976589999999948 hDigit 29 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_of_fin 29 (by decide)

private theorem canonical_gDigit :
    Canonical 170000000007045954070000000006 gDigit 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_of_fin 30 (by decide)

private theorem canonical_fDigit :
    Canonical 770000000077505494770000000077 fDigit 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_of_fin 30 (by decide)

private theorem canonical_eDigit :
    Canonical 1540000000155000000540000000154 eDigit 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_of_fin 31 (by decide)

private theorem canonical_dDigit :
    Canonical 6050000000605000006050000000605 dDigit 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_of_fin 31 (by decide)

/-- These are the actual canonical digits of one numeric history,
not unrelated realizations of folded coefficient words. -/
private theorem canonical_history :
    Canonical (orbit seed 0) sDigit 29 ∧
    Canonical (orbit seed 1) hDigit 29 ∧
    Canonical (orbit seed 2) gDigit 30 ∧
    Canonical (orbit seed 3) fDigit 30 ∧
    Canonical (orbit seed 4) eDigit 31 ∧
    Canonical (orbit seed 5) dDigit 31 := by
  exact ⟨
    (by simpa only [orbit,seed] using canonical_sDigit),
    (by simpa only [numeric_values.1] using canonical_hDigit),
    (by simpa only [numeric_values.2.1] using canonical_gDigit),
    (by simpa only [numeric_values.2.2.1] using canonical_fDigit),
    (by simpa only [numeric_values.2.2.2.1] using canonical_eDigit),
    (by simpa only [numeric_values.2.2.2.2.1] using canonical_dDigit)⟩

private theorem actual_rows :
    (∀ a, a < 29 → nextColumns (columnSum sDigit 29) 29 a =
      columnSum hDigit 29 a) ∧
    (∀ a, a < 30 → nextColumns r 29 a = q a) ∧
    (∀ a, a < 30 → nextColumns q 30 a = p a) ∧
    (∀ a, a < 31 → nextColumns p 30 a = columnSum eDigit 31 a) ∧
    (∀ a, a < 31 → nextColumns (columnSum eDigit 31) 31 a =
      columnSum dDigit 31 a) := by
  exact ⟨bounded_of_fin 29 (by decide),
    bounded_of_fin 30 (by decide),
    bounded_of_fin 30 (by decide),
    bounded_of_fin 31 (by decide),
    bounded_of_fin 31 (by decide)⟩

private theorem source_short_blocks :
    ShortBlocks (word (columnSum eDigit 31) 0 31) := by
  change ShortBlocks [5,10,5,0,0,0,0,0,0,0,5,10,5,0,0,0,0,0,5,10,5,0,0,0,0,0,0,0,5,10,5]
  exact ShortBlocks.short (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.short (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.short (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.zero (ShortBlocks.short (ShortBlocks.nil)))))))))))))))))))))))

private theorem island_certificate :
    NineHoldingIsland p q r 30 12 12 14 := by
  refine ⟨?_, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · unfold Actual196AZeroInterior.CarryIsland
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, by decide, by decide, by decide, by decide⟩
    · exact bounded_of_fin 12 (by decide)
    · have h : ∀ n : Fin 13,
          carry q n.val = 0 ∧ carry q (30 - n.val) = 0 := by decide
      intro n hn
      exact h ⟨n,by omega⟩
  · have h : ∀ n : Fin 15, carry q n.val = 0 := by decide
    intro n hn
    exact h ⟨n,by omega⟩
  · intro s hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;> decide

/-- There is no earlier palindrome anywhere in this complete short
numeric orbit. This does not assert a first hit for orbit196. -/
theorem counterhistory_first_palindrome :
    (∀ k, k < 6 → ¬ Palindrome (orbit seed k)) ∧
    Palindrome (orbit seed 6) := by
  refine ⟨?_, by decide⟩
  exact bounded_of_fin 6 (by decide)

/-- The exact A0 profile, the same canonical predecessors, the true
computed rows and the original earliest-rise predicate all coexist
with onset14/9 and the even centre coefficient18. -/
theorem counterhistory_exact_canonical_rows :
    Canonical (orbit seed 0) sDigit 29 ∧
    Canonical (orbit seed 1) hDigit 29 ∧
    Canonical (orbit seed 2) gDigit 30 ∧
    Canonical (orbit seed 3) fDigit 30 ∧
    Canonical (orbit seed 4) eDigit 31 ∧
    Canonical (orbit seed 5) dDigit 31 ∧
    carry (columnSum sDigit 29) 29 = 0 ∧
    carry r 29 = 1 ∧ carry q 30 = 0 ∧ carry p 30 = 1 ∧
    carry (columnSum eDigit 31) 31 = 0 ∧
    carry (columnSum dDigit 31) 31 = 1 ∧
    wordPrefix (columnSum dDigit 31) 12 = ZeroGapA.target 7 0 ∧
    wordPrefix (columnSum eDigit 31) 12 = ZeroGapA.source 7 10 ∧
    wordPrefix p 12 = Actual196AZeroNineRun.middleRow 7 14 14 ∧
    ShortBlocks (word (columnSum eDigit 31) 0 31) ∧
    NineHoldingIsland p q r 30 12 12 14 ∧
    q 14 = 14 ∧ p 14 = 9 ∧ r 14 = 18 ∧
    fDigit 12 = 4 ∧ fDigit 17 = 5 ∧
    (∀ a, a < 12 → fDigit a = fDigit (29 - a)) ∧
    (∀ a, a < 29 → nextColumns (columnSum sDigit 29) 29 a =
      columnSum hDigit 29 a) ∧
    (∀ a, a < 30 → nextColumns r 29 a = q a) ∧
    (∀ a, a < 30 → nextColumns q 30 a = p a) ∧
    (∀ a, a < 31 → nextColumns p 30 a = columnSum eDigit 31 a) ∧
    (∀ a, a < 31 → nextColumns (columnSum eDigit 31) 31 a =
      columnSum dDigit 31 a) := by
  rcases canonical_history with ⟨hs,hh,hg,hf,he,hd⟩
  exact ⟨hs,hh,hg,hf,he,hd,
    by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,source_short_blocks,island_certificate,
    by decide,by decide,by decide,by decide,by decide,
    bounded_of_fin 12 (by decide),actual_rows.1,
    actual_rows.2.1,actual_rows.2.2.1,actual_rows.2.2.2.1,
    actual_rows.2.2.2.2⟩

/-- This history satisfies the necessary residue cycle and the coarse
canonical196 width inequalities at these prospective ages. The
statement supplies no entry from196 at any of those ages. -/
theorem counterhistory_residue_and_width_compatibility :
    seed ≠ 196 ∧ seed % 99 = 88 ∧
    ∀ k, k < 7 →
      orbit seed k % 11 = 0 ∧
      orbit seed k % 9 = (7 * 2 ^ (102 + k)) % 9 ∧
      102 + k + 11 ≤ 4 * widthAt k ∧
      2 * widthAt k ≤ 102 + k + 7 := by
  refine ⟨by decide, by decide, ?_⟩
  exact bounded_of_fin 7 (by decide)

/-- The current same-row hypotheses cannot exclude onset14 for every
seed. Any actual196 exclusion must use an additional fact about its
earlier history, beyond these exact canonical carry and word facts. -/
theorem seed_independent_onset14_exclusion_false :
    ¬ (∀ p' q' r' : Nat → Nat,
      Admissible 30 p' → Admissible 30 q' → Admissible 29 r' →
      carry p' 30 = 1 → carry q' 30 = 0 → carry r' 29 = 1 →
      (∀ a, a < 30 → nextColumns q' 30 a = p' a) →
      (∀ a, a < 30 → nextColumns r' 29 a = q' a) →
      ShortBlocks (word (nextColumns p' 30) 0 31) →
      p' 0 = 14 →
      NineHoldingIsland p' q' r' 30 12 12 14 →
      q' 14 ≠ 14) := by
  intro hall
  have hp : Admissible 30 p :=
    canonical_admissible _ _ _ canonical_fDigit
  have hq : Admissible 30 q :=
    canonical_admissible _ _ _ canonical_gDigit
  have hr : Admissible 29 r :=
    canonical_admissible _ _ _ canonical_hDigit
  have hword : word (nextColumns p 30) 0 31 =
      word (columnSum eDigit 31) 0 31 := by decide
  have hshort : ShortBlocks (word (nextColumns p 30) 0 31) := by
    rw [hword]
    exact source_short_blocks
  exact hall p q r hp hq hr (by decide) (by decide) (by decide)
    actual_rows.2.2.1 actual_rows.2.1 hshort (by decide)
    island_certificate (by decide)

#print axioms counterhistory_first_palindrome
#print axioms counterhistory_exact_canonical_rows
#print axioms counterhistory_residue_and_width_compatibility
#print axioms seed_independent_onset14_exclusion_false

end AZeroOnsetFourteenCounterhistory
