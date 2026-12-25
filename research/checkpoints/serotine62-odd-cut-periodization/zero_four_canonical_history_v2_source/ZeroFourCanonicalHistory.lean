import P196.Actual196NongrowthAdjacency.ZeroFourWidthTwelve

/-! Source only; no compilation or replay is claimed.
One canonical input and its actual eighth iterate, with all intervening
rows bound to the original update. No actual196 orbit membership claim. -/
namespace P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem represented_nongrowth_palindrome_small
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hc : carry q L = 0) (hpal : Palindrome (step n)) :
    ∀ i, i < L → q i ≤ 9 := by
  have hcarry : carry (columnSum d L) L = 0 :=
    (carry_congr_upto (columnSum d L) q L hrep L (Nat.le_refl L)).trans hc
  have hp : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  have hs := (step_palindrome_iff_no_overflow d L hcan.1 hcan.2.1
    hcan.2.2.1 hcarry).mp hp
  intro i hi
  rw [←hrep i hi]
  exact hs i hi

private theorem advance_state (P : Nat → Nat) (K k W : Nat) (q : Nat → Nat)
    (h : iterPairs P K k = (W,q)) :
    iterPairs P K (k+1) = (nextWidth q W,nextColumns q W) := by
  simp only [iterPairs,h]

/-- Recover the complete final-column bound from the original canonical history. -/
theorem canonical_eighth_zero_four_context
    (n : Nat) (d : Nat → Nat) (K : Nat) (hcan : Canonical n d K) :
    let P := columnSum d K
    let U := nextColumns P K
    let L := nextWidth P K
    3 ≤ L →
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    carry (nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
      (L+1)) (L+1) = 0 →
    Palindrome (orbit n 8) →
    4 ≤ K ∧
    ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
        (L+1) i ≤ 9 := by
  dsimp only
  intro hL3 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hg hA hB hS hpal
  let P := columnSum d K
  let U := nextColumns P K
  let L := nextWidth P K
  let A := nextColumns (Q U L) L
  let B := nextColumns A (L+1)
  let S := nextColumns B (L+1)
  have hPd : Admissible K P :=
    NormalizationBridge.canonical_admissible n d K hcan
  have hUd : Admissible L U := NormalizationBridge.admissible_next P K hPd
  have hUzero : U 0 = 1 := (outer_chain U L hUd hL3 hcU hcT hcR hQ0).1
  have hone : (1 : Nat) ≠ U 2 := by
    rcases hUtwo with h10 | h11 <;> omega
  have hseven : (7 : Nat) ≠ U 2 := by
    rcases hUtwo with h10 | h11 <;> omega
  have hK4 : 4 ≤ K := DecimalPrefixObstruction.input_width_ge_four
    P K 1 7 (U 2) hPd ⟨hL3,hUzero,hUone,rfl⟩ hone hseven
  have hwU : nextWidth U L = L := by simp only [nextWidth,hcU,if_true]
  have hwT : nextWidth (T U L) L = L := by simp only [nextWidth,hcT,if_true]
  have hwR : nextWidth (R U L) L = L := by simp only [nextWidth,hcR,if_true]
  have hwQ : nextWidth (Q U L) L = L+1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false]
  have hwA : nextWidth A (L+1) = L+1 := by simp only [nextWidth,hA,if_true]
  have hwB : nextWidth B (L+1) = L+1 := by simp only [nextWidth,hB,if_true]
  have hs1 : iterPairs P K 1 = (L,U) := rfl
  have hs2 : iterPairs P K 2 = (L,T U L) := by
    simpa only [hwU,T] using advance_state P K 1 L U hs1
  have hs3 : iterPairs P K 3 = (L,R U L) := by
    simpa only [hwT,R] using advance_state P K 2 L (T U L) hs2
  have hs4 : iterPairs P K 4 = (L,Q U L) := by
    simpa only [hwR,Q] using advance_state P K 3 L (R U L) hs3
  have hs5 : iterPairs P K 5 = (L+1,A) := by
    simpa only [hwQ,A] using advance_state P K 4 L (Q U L) hs4
  have hs6 : iterPairs P K 6 = (L+1,B) := by
    simpa only [hwA,B] using advance_state P K 5 (L+1) A hs5
  have hs7 : iterPairs P K 7 = (L+1,S) := by
    simpa only [hwB,S] using advance_state P K 6 (L+1) B hs6
  obtain ⟨e,he,hrep⟩ := iterPairs_representation n d P K 7 hcan (fun _ _ => rfl)
  rw [hs7] at he hrep
  have hstepPal : Palindrome (step (orbit n 7)) := hpal
  have hsmall : ∀ i, i < L+1 → S i ≤ 9 :=
    represented_nongrowth_palindrome_small (orbit n 7) e S (L+1) he hrep hS hstepPal
  exact ⟨hK4,hsmall⟩

/-- Canonical numeric transport; the existing prefix theorem supplies the predecessor width. -/
theorem canonical_eighth_palindrome_zero_four
    (n : Nat) (d : Nat → Nat) (K : Nat) (hcan : Canonical n d K) :
    let P := columnSum d K
    let U := nextColumns P K
    let L := nextWidth P K
    3 ≤ L →
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    carry (nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
      (L+1)) (L+1) = 0 →
    Palindrome (orbit n 8) →
    carry P K = 1 ∧ P 0 = 10 ∧ (P 1 = 6 ∨ P 1 = 15) ∧
    P 2 = 13 ∧ P 3 = 9 ∧ carry P (K-4) = 0 ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) := by
  dsimp only
  intro hL3 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hg hA hB hS hpal
  have hPd : Admissible K (columnSum d K) :=
    NormalizationBridge.canonical_admissible n d K hcan
  obtain ⟨hK4,hsmall⟩ := canonical_eighth_zero_four_context n d K hcan
    hL3 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hg hA hB hS hpal
  exact ZeroFourWithPredecessor.same_history_with_predecessor
    (columnSum d K) K hPd hK4 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo
    hg hA hB (hsmall 2 (by omega))

/-- Same canonical history, complete sixth correlations and the strengthened width. -/
theorem canonical_eighth_palindrome_zero_four_sixth
    (n : Nat) (d : Nat → Nat) (K : Nat) (hcan : Canonical n d K) :
    let P := columnSum d K
    let U := nextColumns P K
    let L := nextWidth P K
    3 ≤ L →
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    carry (nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
      (L+1)) (L+1) = 0 →
    Palindrome (orbit n 8) →
    12 ≤ K ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) ∧
    (((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (5,15,4,0,1,1) ∧
      ((U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (6,9,1,0,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (7,5,0,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (7,9,1,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (8,14,1,0,0))) ∨
     ((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (6,16,13,1,0,0) ∧
      ((U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (9,5,1,1,1) ∨
       (U 5,Q U L 5,carry U (L-6),carry (T U L) (L-6),carry (R U L) (L-6))
          = (11,14,0,0,0)))) := by
  dsimp only
  intro hL3 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hg hA hB hS hpal
  have hPd : Admissible K (columnSum d K) :=
    NormalizationBridge.canonical_admissible n d K hcan
  obtain ⟨hK4,hsmall⟩ := canonical_eighth_zero_four_context n d K hcan
    hL3 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hg hA hB hS hpal
  have hs2 := hsmall 2 (by omega)
  have hTwelve := ZeroFourWidthTwelve.same_history_width_ge_twelve
    (columnSum d K) K hPd hK4 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo
    hg hA hB hs2
  have hCases := ZeroFourSixthCases.same_history_correlated_sixth
    (columnSum d K) K hPd hK4 hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo
    hg hA hB hs2
  exact ⟨hTwelve,hCases.2⟩

#print axioms canonical_eighth_zero_four_context
#print axioms canonical_eighth_palindrome_zero_four
#print axioms canonical_eighth_palindrome_zero_four_sixth

end P196.Actual196NongrowthAdjacency.ZeroFourCanonicalHistory
