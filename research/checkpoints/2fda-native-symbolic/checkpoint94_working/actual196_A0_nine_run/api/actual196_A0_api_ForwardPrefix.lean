import P196.Agent124ForwardInvariant.A124W3Final

/-!
# Actual 196 overflow predecessors: reuse of the existing three-column invariant

This module consumes Agent124.FwdW3.closed/init unchanged.  It does not build
or enumerate a new closure.  The only finite reductions are two lookups in the
already accepted 4194-key tree.

For an actual palindromic successor of an actual iterate of 196, with an actual
overflow in that last step, the first three source pair sums must be
[11,0,11] or [11,11,0].  This is a necessary condition on the overflow event.
It does not exclude all palindromes with any particular leading digits, and it
does not establish either surviving event or the full 196 conjecture.
-/

namespace Direct196Overflow.ForwardPrefix

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization NormalizationBridge
open SevenColumnProjection SevenColumn.Certificate
open SevenColumnKernel.PalindromeBridge
open Agent124.CodeCert Agent124.Forward

set_option maxRecDepth 100000

private theorem wordPrefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0, q 1, q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

set_option maxHeartbeats 0 in
/-- Two exact lookups in the previously checked forward invariant. -/
theorem excluded_pair_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [11,0,0]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [11,11,11]) = none := by
  constructor <;> decide +kernel

/-- Every canonical representation of the actual 196 orbit after time 100
has the same three-column projection covered by the existing invariant. -/
theorem late_prefix_mem (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) :
    3 ≤ L ∧
      Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 100 + s := ⟨t - 100, by omega⟩
  have hcan' : Canonical (orbit N100 s) d L := by
    simpa only [LychrelCertificates.orbit_add, orbit196_100] using hcan
  have hadm : Admissible 47 q100 :=
    canonical_admissible N100 d100 47 canonical100
  obtain ⟨e, he, hrep⟩ :=
    iterPairs_representation N100 d100 q100 47 s canonical100
      (fun _ _ => rfl)
  obtain ⟨hwidth, hdigit⟩ := canonical_unique hcan' he
  have hL : 3 ≤ L := by
    have hge := iterPairs_width_ge q100 47 s
    omega
  have hcolumns : ∀ i, i < L →
      columnSum d L i = (iterPairs q100 47 s).2 i := by
    intro i hi
    have him : L - 1 - i < L := by omega
    calc
      columnSum d L i = columnSum e L i := by
        simp only [columnSum, reflected]
        rw [hdigit i hi, hdigit (L - 1 - i) him]
      _ = (iterPairs q100 47 s).2 i := by
        have hri := hrep i (by omega)
        simpa only [← hwidth] using hri
  have hprefix : wordPrefix (columnSum d L) 3 =
      wordPrefix (iterPairs q100 47 s).2 3 := by
    simp only [wordPrefix_eq_range_map]
    apply List.map_congr_left
    intro i hi
    apply hcolumns
    have hir := List.mem_range.mp hi
    omega
  have hm : Mem Agent124.FwdW3.fset
      (wordPrefix (iterPairs q100 47 s).2 3) :=
    invariant (by decide) (by decide) Agent124.FwdW3.closed
      q100 47 hadm (by decide) Agent124.FwdW3.init s
  refine ⟨hL, ?_⟩
  rw [hprefix]
  exact hm

/-- A hypothetical overflowing palindrome step on the actual 196 orbit has
only these two possible first-three source pair sums.  The hypotheses retain
the actual final carry and the actual successor palindrome. -/
theorem overflowing_palindrome_prefix (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    wordPrefix (columnSum d L) 3 = [11,0,11] ∨
      wordPrefix (columnSum d L) 3 = [11,11,0] := by
  by_cases ht : t + 1 ≤ 100
  · exact False.elim (no_palindrome_through_100 (t + 1) ht hpal)
  have ht100 : 100 ≤ t := by omega
  obtain ⟨hL, hm⟩ := late_prefix_mem t L d hcan ht100
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  obtain ⟨h0, hword⟩ :=
    (step_palindrome_iff_overflow d L hcan.1 hcan.2.1
      hcan.2.2.1 hc).mp hpvalue
  have h1 := hword 1 (by omega)
  have h2 := hword 2 (by omega)
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · have hpref : wordPrefix (columnSum d L) 3 = [11,0,0] := by
        simp only [wordPrefix_three, h0, h1, h2]
      unfold Mem at hm
      rw [hpref, excluded_pair_prefixes.1] at hm
      exact False.elim (Bool.false_ne_true hm)
    · exact Or.inl (by simp only [wordPrefix_three, h0, h1, h2])
  · rcases h2 with h2 | h2
    · exact Or.inr (by simp only [wordPrefix_three, h0, h1, h2])
    · have hpref : wordPrefix (columnSum d L) 3 = [11,11,11] := by
        simp only [wordPrefix_three, h0, h1, h2]
      unfold Mem at hm
      rw [hpref, excluded_pair_prefixes.2] at hm
      exact False.elim (Bool.false_ne_true hm)

#print axioms excluded_pair_prefixes
#print axioms late_prefix_mem
#print axioms overflowing_palindrome_prefix

end Direct196Overflow.ForwardPrefix
