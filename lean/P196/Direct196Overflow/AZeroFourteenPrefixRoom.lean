import P196.Direct196Overflow.FirstHitEarlierHistory
import P196.Direct196Overflow.ZeroGapBWhole

/-!
The existing sevens/zeros G prefix excludes every other value at both ends
of the SAME symmetric row. A selected in-range coefficient outside that
prefix alphabet therefore leaves an explicit number of ordinary columns. The canonical transfer identifies the already
selected G row by the original canonical uniqueness theorem.
-/
namespace Direct196Overflow.AZeroFourteenPrefixRoom
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem sevens_zero_prefix_values
    (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m+3) = [7,7] ++ List.replicate (m+1) 0)
    (i : Nat) (hi : i < m+3) : q i = 7 ∨ q i = 0 := by
  have value := ZeroGapBWhole.prefix_value q (m+3)
    ([7,7] ++ List.replicate (m+1) 0) hp i hi
  cases i with
  | zero =>
    exact Or.inl (by simpa using value)
  | succ i =>
    cases i with
    | zero =>
      exact Or.inl (by simpa using value)
    | succ j =>
      apply Or.inr
      change q (j+2) = (List.replicate (m+1) 0).getD j 0 at value
      have fit : j < m+1 := by omega
      simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,fit] using value

/-- Any in-range value outside0/7 lies outside the prefix and its reflected copy. -/
theorem sevens_zero_nonprefix_room
    (q : Nat → Nat) (W m k v : Nat)
    (ha : Admissible W q)
    (hp : wordPrefix q (m+3) = [7,7] ++ List.replicate (m+1) 0)
    (hk : k < W) (hv : q k = v) (hv7 : v ≠ 7) (hv0 : v ≠ 0) :
    m+3 ≤ k ∧ k+(m+3) < W := by
  have lower : m+3 ≤ k := by
    by_cases front : k < m+3
    · have values := sevens_zero_prefix_values q m hp k front
      omega
    · omega
  have reflected_value : q (W-1-k) = v :=
    (ha.2.2.2.1 k hk).symm.trans hv
  have reflected_lower : m+3 ≤ W-1-k := by
    by_cases front : W-1-k < m+3
    · have values := sevens_zero_prefix_values q m hp (W-1-k) front
      omega
    · omega
  exact ⟨lower,by omega⟩

/-- Original G14 specialization of the shared reflected-prefix proof. -/
theorem sevens_zero_fourteen_room
    (q : Nat → Nat) (W m k : Nat)
    (ha : Admissible W q)
    (hp : wordPrefix q (m+3) = [7,7] ++ List.replicate (m+1) 0)
    (hk : k < W) (h14 : q k = 14) :
    m+3 ≤ k ∧ k+(m+3) < W := by
  exact sevens_zero_nonprefix_room q W m k 14 ha hp hk h14
    (by decide) (by decide)

/-- The original earlier history transfers this bound to an already selected
canonical G row; no alternative output-history witness is returned. -/
theorem earlier_history_nonprefix_room
    (t L m k v : Nat) (f g : Nat → Nat)
    (hg : Canonical (orbit 196 (t-3)) g (L-1))
    (hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f)
    (hk : k < L-1) (hv : columnSum g (L-1) k = v)
    (hv7 : v ≠ 7) (hv0 : v ≠ 0) :
    m+3 ≤ k ∧ k+(m+3) < L-1 := by
  obtain ⟨g0,_h0,_i0,_j0,_k0,_l0,_p0,_r0,hcan,_carry,hOriginalPrefix,_route,_ports,_maps⟩ :=
    hhistory
  have same := (SevenColumnKernel.PalindromeBridge.canonical_unique hg hcan.1).2
  have partner_fit : (L-1)-1-k < L-1 := by omega
  have same_column : columnSum g (L-1) k = columnSum g0 (L-1) k := by
    change g k+g ((L-1)-1-k) = g0 k+g0 ((L-1)-1-k)
    rw [same k hk,same ((L-1)-1-k) partner_fit]
  exact sevens_zero_nonprefix_room (columnSum g0 (L-1)) (L-1) m k v
    (NormalizationBridge.canonical_admissible _ _ _ hcan.1)
    hOriginalPrefix.1 hk (same_column.symm.trans hv) hv7 hv0

/-- Original canonical G14 specialization, with the same supplied row. -/
theorem earlier_history_fourteen_room
    (t L m k : Nat) (f g : Nat → Nat)
    (hg : Canonical (orbit 196 (t-3)) g (L-1))
    (hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f)
    (hk : k < L-1) (h14 : columnSum g (L-1) k = 14) :
    m+3 ≤ k ∧ k+(m+3) < L-1 := by
  exact earlier_history_nonprefix_room t L m k 14 f g hg hhistory hk h14
    (by decide) (by decide)

#print axioms sevens_zero_fourteen_room
#print axioms earlier_history_fourteen_room
#print axioms sevens_zero_nonprefix_room
#print axioms earlier_history_nonprefix_room
end Direct196Overflow.AZeroFourteenPrefixRoom
