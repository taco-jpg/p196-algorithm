import P196.Actual196BSecondNongrowingRootOneLowFifthContinuation

/-!
The first binary port in the low fifth-row continuation must vanish.
The proof uses the [5,18] obstruction and the SAME actual third predecessor.
All actual rows, widths, and forward columns are retained.
This is a source candidate; independent review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthFirstPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- No positive compatible predecessor can emit the two-column prefix [5,18]. -/
theorem five_eighteen_impossible (s : List Nat)
    (h : LongCompatible [5,18] s) : False := by
  cases h with
  | noOverflow _hpositive hno =>
      cases hno with
      | cons _ha _hz hy hv tail0 =>
          cases tail0 with
          | cons _ha1 _hz1 hy1 hv1 _tail1 =>
              simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv hy1 hv1
              omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [18] _ 14 1 1 at tail0
      cases tail0 with
      | cons _ha1 hz1 hy1 hv1 _tail1 =>
          have hb := growing_output_bounds 5 1 18 _ _
            (by decide) hz1 hy1 hv1
          omega

/-- The obstruction applies to every positive actual time of width at least three. -/
theorem actual_five_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [5,18]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 2
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 2 =
      wordPrefix (columnSum d L) 2 := by
    rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]
  rw [himage,hp] at hactual
  exact five_eighteen_impossible _ hactual

private theorem eleven_seventeen_nongrowing_witness :
    NoOverflow [11,17] [5,18] 0 0 := by
  apply NoOverflow.cons (z := 1)
  · decide
  · decide
  · decide
  · decide
  · apply NoOverflow.cons (z := 1)
    · decide
    · decide
    · decide
    · decide
    · exact NoOverflow.nil _ _

/-- A positive actual row cannot have a nongrowing image beginning with [11,17]. -/
theorem actual_nongrowing_image_eleven_seventeen_impossible
    (t K : Nat) (e : Nat → Nat)
    (ht : 0 < t) (hK : 3 ≤ K)
    (he : Canonical (orbit 196 t) e K)
    (ho : DecimalDigits.carry (columnSum e K) K = 0)
    (h0 : nextColumns (columnSum e K) K 0 = 11)
    (h1 : nextColumns (columnSum e K) K 1 = 17) : False := by
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hactual := actual_noOverflow q K 0 2 ha (by omega) ho
  simp only [Nat.sub_zero] at hactual
  rw [ho] at hactual
  change NoOverflow (wordPrefix (nextColumns q K) 2) (wordPrefix q 2) 0 0
    at hactual
  rw [prefix_two,h0,h1] at hactual
  have hsafety : ∀ v, v ∈ [11,17] → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    all_goals exact ⟨by decide,by decide,by decide⟩
  have hsource := interior_nongrowing_unique [11,17]
    (wordPrefix q 2) [5,18] 0 0 hsafety
    (by decide) (by decide) hactual eleven_seventeen_nongrowing_witness
  exact actual_five_eighteen_impossible t K e ht hK he hsource

/-- The same actual chain has first port zero, with both remaining ports retained. -/
theorem actual_low_fifth_first_port_zero
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,1,16,4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,10,17,11] ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧
        nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum g H) H = 1 ∧
        (∃ c2 c3, c2 ≤ 1 ∧ c3 ≤ 1 ∧ (c2 = 0 → c3 = 0) ∧
          wordPrefix (columnSum g H) 4 = [11,8,9+9*c2,2+9*c3]) ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 0 := by
  obtain ⟨e,K,he,hwidth,hcols,ho,hsource,
      g,H,hg,hgwidth,hgcols,hgo,hshape,h,N,hh,hhwidth,hhcols,hho⟩ :=
    actual_low_fifth_zero_three_modes t L d (by omega) hL hd hp
  obtain ⟨c1,c2,c3,hc1,hc2,hc3,hjoint,hprefix⟩ := hshape
  have hmaxK : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hmaxH : nextWidth (columnSum g H) H ≤ H+1 := by
    unfold nextWidth
    split <;> omega
  have hmaxN : nextWidth (columnSum h N) N ≤ N+1 := by
    unfold nextWidth
    split <;> omega
  have hN : 3 ≤ N := by omega
  have hH : 2 ≤ H := by omega
  have hc1zero : c1 = 0 := by
    by_cases hn : c1 = 0
    · exact hn
    · apply False.elim
      have hc1one : c1 = 1 := by omega
      have hg0 := congrArg (fun w : List Nat => w.headD 0) hprefix
      have hg1 := congrArg (fun w : List Nat => w.getD 1 0) hprefix
      change columnSum g H 0 = 11 at hg0
      change columnSum g H 1 = 8+9*c1 at hg1
      have hh0 : nextColumns (columnSum h N) N 0 = 11 :=
        (hhcols 0 (by omega)).trans hg0
      have hh1 : nextColumns (columnSum h N) N 1 = 17 := by
        rw [hhcols 1 (by omega),hg1,hc1one]
      exact actual_nongrowing_image_eleven_seventeen_impossible
        (t-3) N h (by omega) hN hh hho hh0 hh1
  refine ⟨e,K,he,hwidth,hcols,ho,hsource,
    g,H,hg,hgwidth,hgcols,hgo,?_,
    h,N,hh,hhwidth,hhcols,hho⟩
  refine ⟨c2,c3,hc2,hc3,?_,?_⟩
  · intro hc2zero
    exact (hjoint hc2zero).2
  · simpa only [hc1zero,Nat.mul_zero,Nat.add_zero] using hprefix

#print axioms five_eighteen_impossible
#print axioms actual_five_eighteen_impossible
#print axioms actual_nongrowing_image_eleven_seventeen_impossible
#print axioms actual_low_fifth_first_port_zero

end Actual196BSecondNongrowingRootOneLowFifthFirstPort
