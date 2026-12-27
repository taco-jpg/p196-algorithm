import P196.Actual196BSecondNongrowingElevenAncestryCore

/-!
Four genuine predecessors exclude the prefix [9,14,1,2].
The exact short equations are the formal form of a carry-port derivation,
not a new inverse-query census. No assumption is imposed on later columns.

For the saved growing family this excludes the b2=b3=0 subfamily.
Every actual statement retains the same canonical row, four prior times,
and enough width for the four-column predecessor interface.
Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneFourColumnObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_eleven (q : Nat → Nat) :
    wordPrefix q 11 = [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9,q 10] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The admitted predecessor argument specialized to four columns. -/
theorem actual_previous_four_columns (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L ≤ K+1 ∧ wordPrefix (columnSum e K) 4 ∈
        pred2 (wordPrefix (columnSum d L) 4) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L ≤ K+1 := by omega
  have hK : 4 ≤ K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 4
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 4 =
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

private theorem checked_first :
    pred2 [9,14,1,2] = [[4,17,0,1]] := by
  rfl

private theorem checked_second :
    pred2 [4,17,0,1] = [[2,8,10,0]] := by
  rfl

private theorem checked_third :
    pred2 [2,8,10,0] = [[1,4,5,0]] := by
  rfl

private theorem checked_fourth :
    pred2 [1,4,5,0] = [] := by
  rfl

/-- The restriction is on the same four outer columns of the actual row. -/
theorem actual_nine_fourteen_one_two_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,14,1,2]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_four_columns t L d (by omega) (by omega) hd
  rw [hp,checked_first] at he_mem
  have he_prefix : wordPrefix (columnSum e K) 4 = [4,17,0,1] :=
    List.eq_of_mem_singleton he_mem
  obtain ⟨f,J,hf,hKJ,hf_mem⟩ :=
    actual_previous_four_columns (t-1) K e (by omega) (by omega) he
  rw [he_prefix,checked_second] at hf_mem
  have hf_prefix : wordPrefix (columnSum f J) 4 = [2,8,10,0] :=
    List.eq_of_mem_singleton hf_mem
  obtain ⟨g,I,hg,hJI,hg_mem⟩ :=
    actual_previous_four_columns ((t-1)-1) J f (by omega) (by omega) hf
  rw [hf_prefix,checked_third] at hg_mem
  have hg_prefix : wordPrefix (columnSum g I) 4 = [1,4,5,0] :=
    List.eq_of_mem_singleton hg_mem
  obtain ⟨_h,_H,_hh,_hIH,hh_mem⟩ :=
    actual_previous_four_columns (((t-1)-1)-1) I g (by omega) (by omega) hg
  rw [hg_prefix,checked_fourth] at hh_mem
  exact List.not_mem_nil hh_mem

/-- The last seven parameters are unrestricted; only the first four matter. -/
theorem actual_family_zero_zero_impossible
    (t L b4 b5 b6 b7 b8 b9 b10 : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 =
      [9,14,1,2,4+9*b4,2+9*b5,8+9*b6,8+9*b7,1+9*b8,8+9*b9,1+9*b10]) :
    False := by
  have hfirst := congrArg (List.take 4) hp
  rw [prefix_eleven] at hfirst
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3] =
    [9,14,1,2] at hfirst
  apply actual_nine_fourteen_one_two_impossible t L d ht hL hd
  rw [prefix_four]
  exact hfirst

/-- Every actual member must escape the b2=b3=0 subfamily. -/
theorem actual_family_bit_escape
    (t L b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 8 ≤ L)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 =
      [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10]) :
    b2 = 1 ∨ b3 = 1 := by
  by_cases h2z : b2 = 0
  · by_cases h3z : b3 = 0
    · subst b2
      subst b3
      exact False.elim
        (actual_family_zero_zero_impossible t L b4 b5 b6 b7 b8 b9 b10 d
          ht hL hd hp)
    · exact Or.inr (by omega)
  · exact Or.inl (by omega)

#print axioms actual_family_bit_escape

end Actual196BSecondNongrowingRootOneFourColumnObstruction
