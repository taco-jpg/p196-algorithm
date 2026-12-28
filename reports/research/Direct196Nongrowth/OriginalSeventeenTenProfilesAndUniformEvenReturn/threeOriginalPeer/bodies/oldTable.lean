import P196.Direct196Nongrowth.ActualElevenRefinedClock00111
import P196.Direct196Nongrowth.ElevenOlderTwoRankCuts

/-!
Two new saved-rank exclusions strengthen the SAME six supplied canonical rows.
The complete accepted parent statement is retained as the first conjunct.
The correlated tables narrow from11/14 to9/11, forcing the same f fourth
coefficient to equal5 and the correlated second/third pair to be(7,4) or(16,13).
No public age, future, or palindrome premise is added.
Source-only until both new modules have original strict verification.
-/
namespace P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def retainedTriples : List (Word × Word × Word) := [([18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])]

def retainedQuadruples : List (Word × Word × Word × Word) := [([9,16,11,9,12],[18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([9,16,11,9,12],[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,12],[18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,13],[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,14],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,14],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([9,16,11,9,14],[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,15],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,15],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])]

private theorem checked_filter :
    ActualElevenRefinedClock00111.retainedQuadruples.all (fun p =>
      decide (p.2.2.2 ∈ ElevenOlderTwoRankCuts.cutRoots ∨ p ∈ retainedQuadruples)) = true := by
  decide

private theorem checked_triple_filter :
    ActualElevenRefinedClock00111.retainedTriples.all (fun p =>
      decide (p.2.2 ∈ ElevenOlderTwoRankCuts.cutRoots ∨ p ∈ retainedTriples)) = true := by
  decide

private theorem checked_fourth_and_pair :
    retainedTriples.all (fun p => decide
      (p.1.getD 3 0 = 5 ∧
        ((p.1.getD 1 0 = 7 ∧ p.1.getD 2 0 = 4) ∨
          (p.1.getD 1 0 = 16 ∧ p.1.getD 2 0 = 13)))) = true := by
  decide

theorem actual196_incoming_clock00111_two_rank_refined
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
    ((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
        wordPrefix (columnSum c C) 5) ∈ ActualElevenRefinedClock00111.retainedTriples) ∧
    L = C+3 ∧
    [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ActualElevenRefinedClock00111.retainedQuadruples) ∧
    (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
      wordPrefix (columnSum c C) 5) ∈ retainedTriples ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ retainedQuadruples ∧
    columnSum f U 3 = 5 ∧
    ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) ∨
      (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13)) := by
  have hparent :=
    ActualElevenRefinedClock00111.actual196_incoming_clock00111_refined
      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  have ⟨_hclock,holder,_hLC,_hclock5,hquad⟩ := hparent
  obtain ⟨hC6,_hB6,_hUB,_hBC,_hc0,_hb0,_hf18,_hb9,_hc4,htriple⟩ := holder
  have hcut := ElevenOlderTwoRankCuts.actual196_no_cut_prefix
    (t-5) c C hc (by omega)
  have hchoice :
      wordPrefix (columnSum c C) 5 ∈ ElevenOlderTwoRankCuts.cutRoots ∨
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈
          retainedQuadruples :=
    of_decide_eq_true ((List.all_eq_true.mp checked_filter)
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) hquad)
  have hgood :
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈
          retainedQuadruples := by
    rcases hchoice with hbad | hgood
    · exact False.elim (hcut hbad)
    · exact hgood
  have htripleChoice :
      wordPrefix (columnSum c C) 5 ∈ ElevenOlderTwoRankCuts.cutRoots ∨
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ retainedTriples :=
    of_decide_eq_true ((List.all_eq_true.mp checked_triple_filter)
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) htriple)
  have hgoodTriple :
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ retainedTriples := by
    rcases htripleChoice with hbad | hgood
    · exact False.elim (hcut hbad)
    · exact hgood
  have hsignature := of_decide_eq_true
    ((List.all_eq_true.mp checked_fourth_and_pair)
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) hgoodTriple)
  change columnSum f U 3 = 5 ∧
    ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) ∨
      (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13)) at hsignature
  exact ⟨hparent,hgoodTriple,hgood,hsignature.1,hsignature.2⟩

#print axioms actual196_incoming_clock00111_two_rank_refined

end P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111
