import P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth
import P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts

/-! SAME-row index8 continuation. The entire parent conclusion is retained.
No public age, room, or future premise is added. Both source parents and this
target remain contingent on original native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_future_ninth_cuts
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
    ((10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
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
      carry u 9 = 1 ∧ carry T 9 = 0) := by
  have hparent := ElevenSixFourteenFutureEighthCuts.actual196_future_eighth_cuts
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
    · exact (hparent.1.2.2.2.1 h16).1
    · exact (hparent.1.2.2.2.2 h17).1
  obtain ⟨_hL11,hu7,_hT7,_hR7,hUB8,hTB8,hRB8,hUL8,hTL8⟩ := hparent.2 hhigh
  obtain ⟨hL12,hIncoming⟩ :=
    ElevenSixFourteenIncomingNinth.actual196_ninth_restriction t d L hd hL hp hu6 hu7
  change u 8 ≤ 3 ∨ u 8 = 9 at hIncoming
  have hTransport := ElevenSixFourteenFutureEighthCuts.physical_reflected_nine_transport
    u L 8 hu (by omega) hcU hcT hUL8 hUB8 hTL8 hTB8 hIncoming
  obtain ⟨hu8,hUB9,hT8,hTB9,hR8,hRBEq,hUL9,hTL9⟩ := hTransport
  change carry u (L-9) = 0 at hUB9
  change carry T (L-9) = 1 at hTB9
  change carry R (L-8) = carry R (L-9) at hRBEq
  change carry R (L-8) = Q 5 - 16 at hRB8
  exact ⟨hL12,hu8,hT8,hR8,hUB9,hTB9,hRBEq.symm.trans hRB8,hUL9,hTL9⟩

#print axioms actual196_future_ninth_cuts
end P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts
