import P196.Direct196Nongrowth.Earlier000OlderSixNineRaw
import P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
import P196.Direct196Overflow.ZeroGapASecondActual

/-! Source-only consumer of the accepted actual [3,4] third-coordinate profile.
The SAME actual [6,9,3+4*epsilon] row has a growing immediate predecessor.
No closed return, terminal branch exclusion, or P196 conclusion is claimed. -/
namespace P196.Direct196Nongrowth.Earlier000OlderSixNineActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization Agent124.FastPred
open Actual196FourteenSourceNineReturnSlice
open P196.Direct196Nongrowth.Earlier000OlderSixNineRaw

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem below_six (L : Nat) (hL : 6 ≤ L) :
    4 ≤ L ∧ 3 ≤ L ∧ 0 < L ∧ 1 < L ∧ 2 < L := by
  omega

private theorem before_six (K L : Nat) (hL : 6 ≤ L) (hKL : L ≤ K+1) :
    5 ≤ K := by
  omega

private theorem binary_nonzero (x : Nat) (hx : x ≤ 1) (hn : x ≠ 0) :
    x = 1 := by
  omega

private theorem bounded_three_four (x : Nat)
    (h : x = 8 ∨ x = 9 ∨ x = 10) : x ≤ 10 := by
  omega

private theorem large_odd_third (epsilon x : Nat)
    (heq : x = 11+2*epsilon) (hbound : x ≤ 10) : False := by
  omega

private theorem actual_three_four_third_bound
    (t K : Nat) (p : Nat → Nat)
    (hp : Canonical (orbit 196 t) p K) (hK : 6 ≤ K)
    (h0 : columnSum p K 0 = 3) (h1 : columnSum p K 1 = 4) :
    columnSum p K 2 ≤ 10 := by
  obtain ⟨_ht,q,J,_hq,_ha,_hJ,_hc,_hJW,_hJm,_hJl,_hw,_hm,
    a,c,e,_haBit,_hcBit,_heBit,_hae,_hce,_hee,
    _hpref,_hlow,_hback,_hem2,_hem3,_htrans,hcases⟩ :=
    P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_three_four_growing_profile
      t K p hp hK h0 h1
  exact bounded_three_four _ (hcases.elim
    (fun h => Or.inl h.1)
    (fun h => h.elim (fun h => Or.inr (Or.inl h.1))
      (fun h => Or.inr (Or.inr h.1))))

theorem actual196_six_nine_odd_third_incoming_grows
    (t L epsilon : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hepsilon : epsilon ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 6)
    (h1 : columnSum d L 1 = 9)
    (h2 : columnSum d L 2 = 3+4*epsilon) :
    ∃ p K, Canonical (orbit 196 (t-1)) p K ∧
      Admissible K (columnSum p K) ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum p K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum p K) K i = columnSum d L i) ∧
      carry (columnSum p K) K = 1 := by
  have hactive := below_six L hL
  have ht := actual_width_four_positive t L d hactive.1 hd
  obtain ⟨p,K,hp,hWidth,hMap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum p K
  have ha : Admissible K q := canonical_admissible _ _ _ hp
  change nextWidth q K = L at hWidth
  have hK5 : 5 ≤ K := before_six K L hL
    (by simpa only [hWidth] using Agent124.PrefixK.nextWidth_le_succ q K)
  have he0 : nextColumns q K 0 = 6 := (hMap 0 hactive.2.2.1).trans h0
  have he1 : nextColumns q K 1 = 9 := (hMap 1 hactive.2.2.2.1).trans h1
  have he2 : nextColumns q K 2 = 3+4*epsilon :=
    (hMap 2 hactive.2.2.2.2).trans h2
  have hCarry : carry q K = 1 := by
    by_cases hFlat : carry q K = 0
    · have hKL : K = L := by simpa only [nextWidth,hFlat,if_pos] using hWidth
      have hK6 : 6 ≤ K := hKL.symm ▸ hL
      have hPrefix := prefix_three (nextColumns q K)
      rw [he0,he1,he2] at hPrefix
      have hNo := nongrowing_prefix q K 3 [6,9,3+4*epsilon] ha
        (Nat.le_trans (by decide : 3 ≤ 6) hK6) hFlat hPrefix
      have hSource := six_nine_odd_third_nongrowing_source
        epsilon hepsilon (wordPrefix q 3) hNo
      have hQ0 := congrArg (fun s : List Nat => s.getD 0 0) hSource
      have hQ1 := congrArg (fun s : List Nat => s.getD 1 0) hSource
      have hQ2 := congrArg (fun s : List Nat => s.getD 2 0) hSource
      change q 0 = 3 at hQ0
      change q 1 = 4 at hQ1
      change q 2 = 11+2*epsilon at hQ2
      have hBound := actual_three_four_third_bound (t-1) K p hp hK6 hQ0 hQ1
      exact False.elim (large_odd_third epsilon (q 2) hQ2 hBound)
    · exact binary_nonzero _ (carry_bounded q K ha.2.2.1 K (Nat.le_refl K)) hFlat
  have hKL : K+1 = L := by
    simpa only [nextWidth,hCarry,Nat.one_ne_zero,if_false] using hWidth
  exact ⟨p,K,hp,ha,hKL,hK5,hWidth,hMap,hCarry⟩

#print axioms actual196_six_nine_odd_third_incoming_grows
end P196.Direct196Nongrowth.Earlier000OlderSixNineActual
