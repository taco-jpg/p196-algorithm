import P196.Actual196BSecondNongrowingRootOneFourColumnObstruction

/-!
The fifth column excludes the remaining b2=0, b3=1 half.
Three forced nongrowing predecessors have fifth coefficient3+b4.
Their next growing predecessor would emit at least9 there.
The short equations below formalize that uniform binary-parameter argument.

The result retains the same actual canonical row and four genuine prior times.
No inverse-query enumeration or global root1 exclusion is used.
Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneLowBitExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneFourColumnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_eleven (q : Nat → Nat) :
    wordPrefix q 11 = [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9,q 10] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The same canonical predecessor, specialized to five columns. -/
theorem actual_previous_five_columns (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L ≤ K+1 ∧ wordPrefix (columnSum e K) 5 ∈
        pred2 (wordPrefix (columnSum d L) 5) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L ≤ K+1 := by omega
  have hK : 5 ≤ K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

/-- Two values of one bit encode the same uniform four-stage obstruction. -/
theorem five_column_chain (b : Nat) (hb : b ≤ 1) :
    pred2 [9,14,1,11,4+9*b] = [[4,17,0,5,12+4*b]] ∧
      pred2 [4,17,0,5,12+4*b] = [[2,8,10,2,6+2*b]] ∧
      pred2 [2,8,10,2,6+2*b] = [[1,4,5,1,3+b]] ∧
      pred2 [1,4,5,1,3+b] = [] := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem actual_nine_fourteen_one_eleven_impossible
    (t L b : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 9 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,14,1,11,4+9*b]) : False := by
  obtain ⟨h0,h1,h2,h3⟩ := five_column_chain b hb
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_five_columns t L d (by omega) (by omega) hd
  rw [hp,h0] at he_mem
  have he_prefix : wordPrefix (columnSum e K) 5 = [4,17,0,5,12+4*b] :=
    List.eq_of_mem_singleton he_mem
  obtain ⟨f,J,hf,hKJ,hf_mem⟩ :=
    actual_previous_five_columns (t-1) K e (by omega) (by omega) he
  rw [he_prefix,h1] at hf_mem
  have hf_prefix : wordPrefix (columnSum f J) 5 = [2,8,10,2,6+2*b] :=
    List.eq_of_mem_singleton hf_mem
  obtain ⟨g,I,hg,hJI,hg_mem⟩ :=
    actual_previous_five_columns ((t-1)-1) J f (by omega) (by omega) hf
  rw [hf_prefix,h2] at hg_mem
  have hg_prefix : wordPrefix (columnSum g I) 5 = [1,4,5,1,3+b] :=
    List.eq_of_mem_singleton hg_mem
  obtain ⟨_h,_H,_hh,_hIH,hh_mem⟩ :=
    actual_previous_five_columns (((t-1)-1)-1) I g (by omega) (by omega) hg
  rw [hg_prefix,h3] at hh_mem
  exact List.not_mem_nil hh_mem

theorem actual_family_zero_one_impossible
    (t L b4 b5 b6 b7 b8 b9 b10 : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 9 ≤ L) (h4 : b4 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 =
      [9,14,1,11,4+9*b4,2+9*b5,8+9*b6,8+9*b7,1+9*b8,8+9*b9,1+9*b10]) :
    False := by
  have hfirst := congrArg (List.take 5) hp
  rw [prefix_eleven] at hfirst
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [9,14,1,11,4+9*b4] at hfirst
  apply actual_nine_fourteen_one_eleven_impossible t L b4 d ht hL h4 hd
  rw [prefix_five]
  exact hfirst

/-- All actual members of the same eleven-word family have b2=1. -/
theorem actual_family_first_bit_one
    (t L b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 9 ≤ L)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 =
      [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10]) :
    b2 = 1 := by
  have he := actual_family_bit_escape t L b2 b3 b4 b5 b6 b7 b8 b9 b10 d
    ht (by omega) h2 h3 hd hp
  by_cases h2z : b2 = 0
  · have h3e : b3 = 1 := by omega
    subst b2
    subst b3
    exact False.elim
      (actual_family_zero_one_impossible t L b4 b5 b6 b7 b8 b9 b10 d
        ht hL h4 hd hp)
  · omega

#print axioms actual_family_first_bit_one

end Actual196BSecondNongrowingRootOneLowBitExclusion
