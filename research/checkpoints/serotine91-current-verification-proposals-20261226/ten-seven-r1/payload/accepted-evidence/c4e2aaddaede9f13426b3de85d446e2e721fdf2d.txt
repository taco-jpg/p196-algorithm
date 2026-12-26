import P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth
import P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts

/-! SAME-row index9 continuation with actual reflection and center parity.
The entire prior conclusion is retained, with no extra public premise.
Source parents and target remain contingent on original native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem reflected_nine_block_width
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 12 ≤ L)
    (hu5 : u 5 = 14) (hu6 : u 6 = 9) (hu7 : u 7 = 9) (hu8 : u 8 = 9) :
    16 ≤ L := by
  by_cases hwide : 16 ≤ L
  · exact hwide
  have hcases : L = 12 ∨ L = 13 ∨ L = 14 ∨ L = 15 := by omega
  rcases hcases with h12 | h13 | h14 | h15
  · have h := hu.2.2.2.1 6 (by omega)
    have hi : L-1-6 = 5 := by omega
    rw [hi,hu6,hu5] at h
    omega
  · have h := hu.2.2.2.2 6 (by omega) (by omega)
    rw [hu6] at h
    omega
  · have h := hu.2.2.2.1 8 (by omega)
    have hi : L-1-8 = 5 := by omega
    rw [hi,hu8,hu5] at h
    omega
  · have h := hu.2.2.2.2 7 (by omega) (by omega)
    rw [hu7] at h
    omega

theorem actual196_future_tenth_cuts
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)
    (hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)
    (hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+7))) :
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (((10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
    (u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9) ∧
    (Q 5 = 16 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 0) ∧
    (Q 5 = 17 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 1)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      11 ≤ L ∧ u 7 = 9 ∧ T 7 = 9 ∧ R 7 = 9 ∧
      carry u (L-8) = 0 ∧ carry T (L-8) = 1 ∧
      carry R (L-8) = Q 5 - 16 ∧
      carry u 8 = 1 ∧ carry T 8 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      12 ≤ L ∧ u 8 = 9 ∧ T 8 = 9 ∧ R 8 = 9 ∧
      carry u (L-9) = 0 ∧ carry T (L-9) = 1 ∧
      carry R (L-9) = Q 5 - 16 ∧
      carry u 9 = 1 ∧ carry T 9 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      16 ≤ L ∧ u 9 = 9 ∧ T 9 = 9 ∧ R 9 = 9 ∧
      carry u (L-10) = 0 ∧ carry T (L-10) = 1 ∧
      carry R (L-10) = Q 5 - 16 ∧
      carry u 10 = 1 ∧ carry T 10 = 0) := by
  have hparent := ElevenSixFourteenFutureNinthCuts.actual196_future_ninth_cuts
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hu : Admissible L u := NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  refine ⟨hparent,?_⟩
  intro hhigh
  have hu6 : u 6 = 9 := by
    rcases hhigh with h16 | h17
    · exact (hparent.1.1.2.2.2.1 h16).1
    · exact (hparent.1.1.2.2.2.2 h17).1
  have hu7 : u 7 = 9 := (hparent.1.2 hhigh).2.1
  obtain ⟨hL12,hu8,_hT8,_hR8,hUB9,hTB9,hRB9,hUL9,hTL9⟩ := hparent.2 hhigh
  obtain ⟨hL13,hIncoming⟩ :=
    ElevenSixFourteenIncomingTenth.actual196_tenth_restriction t d L hd hL hp hu6 hu7 hu8
  change u 9 ≤ 2 ∨ u 9 = 9 at hIncoming
  have hRange : u 9 ≤ 3 ∨ u 9 = 9 := by
    rcases hIncoming with hsmall | hnine
    · exact Or.inl (by omega)
    · exact Or.inr hnine
  have hTransport := ElevenSixFourteenFutureEighthCuts.physical_reflected_nine_transport
    u L 9 hu (by omega) hcU hcT hUL9 hUB9 hTL9 hTB9 hRange
  obtain ⟨hu9,hUB10,hT9,hTB10,hR9,hRBEq,hUL10,hTL10⟩ := hTransport
  change carry u (L-10) = 0 at hUB10
  change carry T (L-10) = 1 at hTB10
  change carry R (L-9) = carry R (L-10) at hRBEq
  change carry R (L-9) = Q 5 - 16 at hRB9
  have hu5 := congrArg (fun w : List Nat => w[5]!) hp
  change u 5 = 14 at hu5
  have hL16 := reflected_nine_block_width u L hu hL12 hu5 hu6 hu7 hu8
  exact ⟨hL16,hu9,hT9,hR9,hUB10,hTB10,hRBEq.symm.trans hRB9,hUL10,hTL10⟩

#print axioms reflected_nine_block_width
#print axioms actual196_future_tenth_cuts
end P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts
