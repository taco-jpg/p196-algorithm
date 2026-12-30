import P196.Direct196Nongrowth.IncomingOneSevenThirdBound

/-! SOURCE_ONLY_UNCOMPILED. Canonical transfer of the incoming (1,7) third bound.
Only the literal first-two-column conjunction appears in the public types.
The exact canonical-agreement proof is copied privately from PrefixObstruction;
all its suppliers are accepted Foundation APIs, so the draft module is not imported. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal
namespace P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound

private theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i := by
  have hw : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical n d L hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical n e W he)
  subst W
  have hdigits := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  refine ⟨rfl, ?_⟩
  intro i hi
  simp only [columnSum, reflected]
  rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]

private theorem one_seven_width_ge_four (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hPrefix : 3≤L ∧ q 0=1 ∧ q 1=7) :
    4≤L := by
  by_cases hThree : L=3
  · have hCenter : 1=L-1-1 := by omega
    have hEven := hq.2.2.2.2 1 (by omega) hCenter
    rw [hPrefix.2.2] at hEven
    omega
  · omega

theorem positive_step_one_seven_third_bound
    (n : Nat) (hn : 0<n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (step n) d L)
    (hPrefix : 3≤L ∧ columnSum d L 0=1 ∧ columnSum d L 1=7) :
    columnSum d L 2≤16 := by
  obtain ⟨e,N,he⟩ := canonical_exists n hn
  let p : Nat → Nat := columnSum e N
  have hp : Admissible N p := NormalizationBridge.canonical_admissible n e N he
  obtain ⟨a,ha,hRep⟩ := representation_next n e p N he (fun _ _ => rfl)
  obtain ⟨hWidth,hColumns⟩ := canonical_columns_agree
    (step n) a d (nextWidth p N) L ha hd
  have hOutputWidth : 3≤nextWidth p N := by omega
  have hN : 2≤N := by
    unfold nextWidth at hOutputWidth
    split at hOutputWidth <;> omega
  have hSame (j : Nat) (hj : j<nextWidth p N) :
      nextColumns p N j=columnSum d L j :=
    (hRep j hj).symm.trans (hColumns j hj)
  have hOutputPrefix : nextColumns p N 0=1 ∧ nextColumns p N 1=7 :=
    ⟨(hSame 0 (by omega)).trans hPrefix.2.1,
      (hSame 1 (by omega)).trans hPrefix.2.2⟩
  have hBound := IncomingOneSevenThirdBound.incoming_one_seven_third_bound
    p N hp hN hOutputPrefix
  rw [← hSame 2 (by omega)]
  exact hBound

theorem actual196_one_seven_third_bound
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hPrefix : 3≤L ∧ columnSum d L 0=1 ∧ columnSum d L 1=7) :
    columnSum d L 2≤16 := by
  cases t with
  | zero =>
      have hAdmissible := NormalizationBridge.canonical_admissible
        (orbit 196 0) d L hd
      have hFour : 4≤L := one_seven_width_ge_four
        (columnSum d L) L hAdmissible hPrefix
      obtain ⟨e,W,he,hLower,hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds 0
      have hWidths := canonical_columns_agree (orbit 196 0) d e L W hd he
      have hWidth : L=W := hWidths.1
      omega
  | succ k =>
      exact positive_step_one_seven_third_bound
        (orbit 196 k) (orbit_positive 196 (by decide) k) d L hd hPrefix

end P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound
