import P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111
import P196.Direct196Nongrowth.ElevenOuterEighteenTwoNongrowth

/-! Compose the SAME six ordinary196 rows; preserve the full prior14-clause
clock history and all ten two-nongrowth clauses, with27 correlated older cases. -/
namespace P196.Direct196Nongrowth.ActualElevenFifthIncomingClock00111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def retainedQuadruples : List (Word × Word × Word × Word) := [([9,16,11,9,12],[18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([9,16,11,9,12],[18,7,13,5,7],[9,3,16,12,3],[4,11,17,15,11]),([9,16,11,9,12],[18,7,13,14,7],[9,3,16,16,13],[4,11,17,17,16]),([9,16,11,9,12],[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,12],[18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([9,16,11,9,12],[18,16,13,14,7],[9,8,6,17,3],[4,14,2,18,11]),([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,13],[18,7,13,5,8],[9,3,16,12,3],[4,11,17,15,11]),([9,16,11,9,13],[18,7,13,14,8],[9,3,16,16,13],[4,11,17,17,16]),([9,16,11,9,13],[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,13],[18,16,13,14,8],[9,8,6,17,3],[4,14,2,18,11]),([9,16,11,9,14],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,14],[18,7,4,5,18],[9,3,12,2,9],[4,11,15,10,14]),([9,16,11,9,14],[18,7,13,5,9],[9,3,16,12,4],[4,11,17,15,11]),([9,16,11,9,14],[18,7,13,5,9],[9,3,16,12,9],[4,11,17,15,14]),([9,16,11,9,14],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,4]),([9,16,11,9,14],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([9,16,11,9,14],[18,16,4,14,18],[9,8,2,7,9],[4,14,0,13,14]),([9,16,11,9,14],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([9,16,11,9,14],[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,15],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,15],[18,7,13,5,9],[9,3,16,12,4],[4,11,17,15,11]),([9,16,11,9,15],[18,7,13,5,9],[9,3,16,12,9],[4,11,17,15,14]),([9,16,11,9,15],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,4]),([9,16,11,9,15],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([9,16,11,9,15],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])]

private theorem checked_targets :
    ElevenGrandparentGrowth.retainedPairs.all (fun p =>
      decide (p.2 ∈ ElevenOuterEighteenTwoNongrowth.outerTargets)) = true := by decide

private theorem checked_join :
    ElevenGrandparentGrowth.retainedPairs.all (fun p =>
      ElevenOuterEighteenTwoNongrowth.retainedTriples.all (fun q =>
        decide (p.2 ≠ q.1 ∨ (p.1,q.1,q.2.1,q.2.2) ∈ retainedQuadruples))) = true := by
  decide

theorem actual196_incoming_clock00111
    (t : Nat) (c b f a e d : Nat → Nat) (C B U V W L r : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    (ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ElevenGrandparentGrowth.retainedPairs ∧
      6 ≤ B ∧ U = B ∧ columnSum b B 0 = 9 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum b B) (B-1) = 0 ∧
      [carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]) ∧
    (6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧
      carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0 ∧
      columnSum f U 0 = 18 ∧ columnSum b B 0 = 9 ∧ columnSum c C 0 = 4 ∧
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ ElevenOuterEighteenTwoNongrowth.retainedTriples) ∧
    L = C+3 ∧
    [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ retainedQuadruples := by
  obtain ⟨hhistory,hgrand,hU,houter,hgf,hVU,hLU,hpairs,
      hOldB,hOldUB,hOldB0,hOldGB,hback,hclock4⟩ :=
    ActualElevenFifthIncomingClock0111.actual196_incoming_clock0111
      t b f a e d B U V W L r hb hf ha he hd hL hr0 hr1 hcurrent
  have htarget : wordPrefix (columnSum f U) 5 ∈
      ElevenOuterEighteenTwoNongrowth.outerTargets :=
    of_decide_eq_true ((List.all_eq_true.mp checked_targets)
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) hpairs)
  have hsC : (t-3)-2 = t-5 := by omega
  have hsB : (t-3)-1 = t-4 := by omega
  have hc' : Canonical (orbit 196 ((t-3)-2)) c C := by
    simpa only [hsC] using hc
  have hb' : Canonical (orbit 196 ((t-3)-1)) b B := by
    simpa only [hsB] using hb
  obtain ⟨hC,hB,hUB,hBC,hzeroC,hzeroB,hF0,hB0,hC0,htriples⟩ :=
    ElevenOuterEighteenTwoNongrowth.actual196_history
      (t-3) c b f C B U hc' hb' hf (by omega) htarget
  have hga : carry (columnSum a V) V = 1 :=
    hhistory.2.2.2.2.2.2.1
  have hinc : P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
      (columnSum e W) W L 11 := hhistory.2.2.2.2.1
  have hge : carry (columnSum e W) W = 1 := hinc.2.2.1
  have hclock5 :
      [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] := by
    rw [hzeroC,hzeroB,hgf,hga,hge]
  have hjoin := (List.all_eq_true.mp checked_join)
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) hpairs
  have hchoice : wordPrefix (columnSum f U) 5 ≠ wordPrefix (columnSum f U) 5 ∨
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ retainedQuadruples :=
    of_decide_eq_true ((List.all_eq_true.mp hjoin)
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) htriples)
  have hquad :
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ retainedQuadruples := by
    rcases hchoice with hbad | hgood
    · exact False.elim (hbad rfl)
    · exact hgood
  exact ⟨⟨hhistory,hgrand,hU,houter,hgf,hVU,hLU,hpairs,
      hOldB,hOldUB,hOldB0,hOldGB,hback,hclock4⟩,
    ⟨hC,hB,hUB,hBC,hzeroC,hzeroB,hF0,hB0,hC0,htriples⟩,
    (by omega),hclock5,hquad⟩

#print axioms actual196_incoming_clock00111
end P196.Direct196Nongrowth.ActualElevenFifthIncomingClock00111
