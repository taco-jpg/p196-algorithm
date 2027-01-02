import P196.OriginalCountObserver.StageThirtyThreeWords
import P196.Original196FirstCountFourModEleven

/-!
The shared stage33 cell is reached by the original literal seed.
The numeric prefix uses the already recorded original values, with one
ordinary kernel check per step. Canonical representation and digit
uniqueness then identify the SAME iterPairs state without recursively
evaluating its nested column functions.
-/
namespace P196.OriginalCountObserver.StageThirtyThreeLiteralEntry

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent107.FoldedTransducer.FirstCountFourModEleven

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem numeric_stage33 :
    Lychrel196.orbit 196 33 = 17653692772973576 := by
  have h0 : Lychrel196.orbit 196 0 = 196 := rfl
  have h1 : Lychrel196.orbit 196 1 = 887 := by
    change Lychrel196.step (Lychrel196.orbit 196 0) = 887
    rw [h0]
    decide
  have h2 : Lychrel196.orbit 196 2 = 1675 := by
    change Lychrel196.step (Lychrel196.orbit 196 1) = 1675
    rw [h1]
    decide
  have h3 : Lychrel196.orbit 196 3 = 7436 := by
    change Lychrel196.step (Lychrel196.orbit 196 2) = 7436
    rw [h2]
    decide
  have h4 : Lychrel196.orbit 196 4 = 13783 := by
    change Lychrel196.step (Lychrel196.orbit 196 3) = 13783
    rw [h3]
    decide
  have h5 : Lychrel196.orbit 196 5 = 52514 := by
    change Lychrel196.step (Lychrel196.orbit 196 4) = 52514
    rw [h4]
    decide
  have h6 : Lychrel196.orbit 196 6 = 94039 := by
    change Lychrel196.step (Lychrel196.orbit 196 5) = 94039
    rw [h5]
    decide
  have h7 : Lychrel196.orbit 196 7 = 187088 := by
    change Lychrel196.step (Lychrel196.orbit 196 6) = 187088
    rw [h6]
    decide
  have h8 : Lychrel196.orbit 196 8 = 1067869 := by
    change Lychrel196.step (Lychrel196.orbit 196 7) = 1067869
    rw [h7]
    decide
  have h9 : Lychrel196.orbit 196 9 = 10755470 := by
    change Lychrel196.step (Lychrel196.orbit 196 8) = 10755470
    rw [h8]
    decide
  have h10 : Lychrel196.orbit 196 10 = 18211171 := by
    change Lychrel196.step (Lychrel196.orbit 196 9) = 18211171
    rw [h9]
    decide
  have h11 : Lychrel196.orbit 196 11 = 35322452 := by
    change Lychrel196.step (Lychrel196.orbit 196 10) = 35322452
    rw [h10]
    decide
  have h12 : Lychrel196.orbit 196 12 = 60744805 := by
    change Lychrel196.step (Lychrel196.orbit 196 11) = 60744805
    rw [h11]
    decide
  have h13 : Lychrel196.orbit 196 13 = 111589511 := by
    change Lychrel196.step (Lychrel196.orbit 196 12) = 111589511
    rw [h12]
    decide
  have h14 : Lychrel196.orbit 196 14 = 227574622 := by
    change Lychrel196.step (Lychrel196.orbit 196 13) = 227574622
    rw [h13]
    decide
  have h15 : Lychrel196.orbit 196 15 = 454050344 := by
    change Lychrel196.step (Lychrel196.orbit 196 14) = 454050344
    rw [h14]
    decide
  have h16 : Lychrel196.orbit 196 16 = 897100798 := by
    change Lychrel196.step (Lychrel196.orbit 196 15) = 897100798
    rw [h15]
    decide
  have h17 : Lychrel196.orbit 196 17 = 1794102596 := by
    change Lychrel196.step (Lychrel196.orbit 196 16) = 1794102596
    rw [h16]
    decide
  have h18 : Lychrel196.orbit 196 18 = 8746117567 := by
    change Lychrel196.step (Lychrel196.orbit 196 17) = 8746117567
    rw [h17]
    decide
  have h19 : Lychrel196.orbit 196 19 = 16403234045 := by
    change Lychrel196.step (Lychrel196.orbit 196 18) = 16403234045
    rw [h18]
    decide
  have h20 : Lychrel196.orbit 196 20 = 70446464506 := by
    change Lychrel196.step (Lychrel196.orbit 196 19) = 70446464506
    rw [h19]
    decide
  have h21 : Lychrel196.orbit 196 21 = 130992928913 := by
    change Lychrel196.step (Lychrel196.orbit 196 20) = 130992928913
    rw [h20]
    decide
  have h22 : Lychrel196.orbit 196 22 = 450822227944 := by
    change Lychrel196.step (Lychrel196.orbit 196 21) = 450822227944
    rw [h21]
    decide
  have h23 : Lychrel196.orbit 196 23 = 900544455998 := by
    change Lychrel196.step (Lychrel196.orbit 196 22) = 900544455998
    rw [h22]
    decide
  have h24 : Lychrel196.orbit 196 24 = 1800098901007 := by
    change Lychrel196.step (Lychrel196.orbit 196 23) = 1800098901007
    rw [h23]
    decide
  have h25 : Lychrel196.orbit 196 25 = 8801197801088 := by
    change Lychrel196.step (Lychrel196.orbit 196 24) = 8801197801088
    rw [h24]
    decide
  have h26 : Lychrel196.orbit 196 26 = 17602285712176 := by
    change Lychrel196.step (Lychrel196.orbit 196 25) = 17602285712176
    rw [h25]
    decide
  have h27 : Lychrel196.orbit 196 27 = 84724043932847 := by
    change Lychrel196.step (Lychrel196.orbit 196 26) = 84724043932847
    rw [h26]
    decide
  have h28 : Lychrel196.orbit 196 28 = 159547977975595 := by
    change Lychrel196.step (Lychrel196.orbit 196 27) = 159547977975595
    rw [h27]
    decide
  have h29 : Lychrel196.orbit 196 29 = 755127757721546 := by
    change Lychrel196.step (Lychrel196.orbit 196 28) = 755127757721546
    rw [h28]
    decide
  have h30 : Lychrel196.orbit 196 30 = 1400255515443103 := by
    change Lychrel196.step (Lychrel196.orbit 196 29) = 1400255515443103
    rw [h29]
    decide
  have h31 : Lychrel196.orbit 196 31 = 4413700670963144 := by
    change Lychrel196.step (Lychrel196.orbit 196 30) = 4413700670963144
    rw [h30]
    decide
  have h32 : Lychrel196.orbit 196 32 = 8827391431036288 := by
    change Lychrel196.step (Lychrel196.orbit 196 31) = 8827391431036288
    rw [h31]
    decide
  have h33 : Lychrel196.orbit 196 33 = 17653692772973576 := by
    change Lychrel196.step (Lychrel196.orbit 196 32) = 17653692772973576
    rw [h32]
    decide
  exact h33

private def stage33Digits (i : Nat) : Nat :=
  [6, 7, 5, 3, 7, 9, 2, 7, 7, 2, 9, 6, 3, 5, 6, 7, 1].getD i 0

private theorem stage33_canonical :
    Canonical 17653692772973576 stage33Digits 17 := by
  have hd : ∀ i : Fin 17, stage33Digits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hd ⟨i, hi⟩

/-- The exact temporal clock33, for every original canonical
representation of196. No finite-fibre premise occurs. -/
theorem canonical_stage33
    (d q : Nat → Nat) (L : Nat)
    (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) :
    foldPrefix (iterPairs q L 33).1 (iterPairs q L 33).2 =
      StageThirtyThreeWords.targetWord := by
  obtain ⟨e, he, hr⟩ :=
    iterPairs_representation 196 d q L 33 hCan hRep
  rw [numeric_stage33] at he
  have hw : (iterPairs q L 33).1 = 17 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ stage33_canonical)
  have he17 : Canonical 17653692772973576 e 17 := by
    rw [← hw]
    exact he
  have hd : ∀ i, i < 17 → e i = stage33Digits i :=
    value_injective e stage33Digits 17 he17.2.1 stage33_canonical.2.1
      (he17.2.2.2.trans stage33_canonical.2.2.2.symm)
  have hq : ∀ i, i < 17 →
      (iterPairs q L 33).2 i = columnSum stage33Digits 17 i := by
    intro i hi
    have hiw : i < (iterPairs q L 33).1 := by
      rw [hw]
      exact hi
    have h := (hr i hiw).symm
    rw [hw] at h
    calc
      (iterPairs q L 33).2 i = columnSum e 17 i := h
      _ = columnSum stage33Digits 17 i := by
        unfold columnSum reflected
        rw [hd i hi, hd (17 - 1 - i) (by omega)]
  have hf : foldPrefix (iterPairs q L 33).1 (iterPairs q L 33).2 =
      foldPrefix 17 (columnSum stage33Digits 17) := by
    unfold foldPrefix
    rw [hw]
    congr 1
    · apply congrArg (fun f : Fin (17 / 2) → Nat => List.ofFn f)
      funext i
      exact hq i.val (Nat.lt_trans i.isLt (by decide))
    · change some ((iterPairs q L 33).2 8) =
        some (columnSum stage33Digits 17 8)
      exact congrArg some (hq 8 (by decide))
  exact hf.trans (by decide :
    foldPrefix 17 (columnSum stage33Digits 17) =
      StageThirtyThreeWords.targetWord)

/-- Closed equality for the same seed definition used by the existing
all-clock history and full-signature singleton theorems. -/
theorem literal196_stage33 :
    foldPrefix (iterPairs seed196Columns 3 33).1
      (iterPairs seed196Columns 3 33).2 =
      StageThirtyThreeWords.targetWord :=
  canonical_stage33 DecimalWidthGrowth.digits196 seed196Columns 3
    seed196_canonical (fun _ _ => rfl)

#print axioms numeric_stage33
#print axioms canonical_stage33
#print axioms literal196_stage33

end P196.OriginalCountObserver.StageThirtyThreeLiteralEntry
