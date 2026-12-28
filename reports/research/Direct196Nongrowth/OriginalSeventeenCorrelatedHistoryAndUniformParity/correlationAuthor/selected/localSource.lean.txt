import P196.Direct196Nongrowth.SelectedSeedReturnBinding
import P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111

/-! SOURCE_ONLY_UNCOMPILED.
Reuse the complete existing full24 theorem on one supplied actual record.
Only a projection of its already-retained eleven table entries is new.
The full original conclusion remains; table rows are not orbit witnesses. -/
namespace P196.Direct196Nongrowth.Original24SevenEightCorrelations
open Lychrel196 DecimalDigits FoldedDecimal
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open Audit295.Original24GlobalInterface
open P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def CorrelatedOriginal24History {tau : Nat} (q : Original24Inputs tau) : Prop :=
  ((ElevenFifthSamePredecessors.FifthHistory q.a q.e q.V q.W q.L q.r ∧
      wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7] ∧
      6 ≤ q.U ∧ columnSum q.f q.U 0 = 18 ∧ carry (columnSum q.f q.U) q.U = 1 ∧
      q.V = q.U+1 ∧ q.L = q.U+3 ∧
      (wordPrefix (columnSum q.a q.V) 5,wordPrefix (columnSum q.f q.U) 5) ∈
        ElevenGrandparentGrowth.retainedPairs ∧
      6 ≤ q.B ∧ q.U = q.B ∧ columnSum q.b q.B 0 = 9 ∧
      carry (columnSum q.b q.B) q.B = 0 ∧ carry (columnSum q.b q.B) (q.B-1) = 0 ∧
      [carry (columnSum q.b q.B) q.B,carry (columnSum q.f q.U) q.U,
        carry (columnSum q.a q.V) q.V,carry (columnSum q.e q.W) q.W] = [0,1,1,1]) ∧
    (6 ≤ q.C ∧ 6 ≤ q.B ∧ q.U = q.B ∧ q.B = q.C ∧
      carry (columnSum q.c q.C) q.C = 0 ∧ carry (columnSum q.b q.B) q.B = 0 ∧
      columnSum q.f q.U 0 = 18 ∧ columnSum q.b q.B 0 = 9 ∧ columnSum q.c q.C 0 = 4 ∧
      (wordPrefix (columnSum q.f q.U) 5,wordPrefix (columnSum q.b q.B) 5,
        wordPrefix (columnSum q.c q.C) 5) ∈ ActualElevenRefinedClock00111.retainedTriples) ∧
    q.L = q.C+3 ∧
    [carry (columnSum q.c q.C) q.C,carry (columnSum q.b q.B) q.B,carry (columnSum q.f q.U) q.U,
      carry (columnSum q.a q.V) q.V,carry (columnSum q.e q.W) q.W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum q.a q.V) 5,wordPrefix (columnSum q.f q.U) 5,
      wordPrefix (columnSum q.b q.B) 5,wordPrefix (columnSum q.c q.C) 5) ∈ ActualElevenRefinedClock00111.retainedQuadruples) ∧
    (wordPrefix (columnSum q.f q.U) 5,wordPrefix (columnSum q.b q.B) 5,
      wordPrefix (columnSum q.c q.C) 5) ∈ retainedTriples ∧
    (wordPrefix (columnSum q.a q.V) 5,wordPrefix (columnSum q.f q.U) 5,
      wordPrefix (columnSum q.b q.B) 5,wordPrefix (columnSum q.c q.C) 5) ∈ retainedQuadruples ∧
    columnSum q.f q.U 3 = 5 ∧
    ((columnSum q.f q.U 1 = 7 ∧ columnSum q.f q.U 2 = 4) ∨
      (columnSum q.f q.U 1 = 16 ∧ columnSum q.f q.U 2 = 13))

def sevenRows : List (List Nat × List Nat × List Nat) :=
  [([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),
   ([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),
   ([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])]

def eightRows : List (List Nat × List Nat × List Nat) :=
  [([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),
   ([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])]

def SevenEightCorrelation {tau : Nat} (q : Original24Inputs tau) : Prop :=
  (q.r = 7 ∧
    (wordPrefix (columnSum q.f q.U) 5, wordPrefix (columnSum q.b q.B) 5,
      wordPrefix (columnSum q.c q.C) 5) ∈ sevenRows) ∨
  (q.r = 8 ∧
    (wordPrefix (columnSum q.f q.U) 5, wordPrefix (columnSum q.b q.B) 5,
      wordPrefix (columnSum q.c q.C) 5) ∈ eightRows)

private theorem checked_seven_eight_projection :
    retainedQuadruples.all (fun p => decide
      ((p.1 = [9,16,11,9,14] →
        (p.2.1, p.2.2.1, p.2.2.2) ∈ sevenRows) ∧
       (p.1 = [9,16,11,9,15] →
        (p.2.1, p.2.2.1, p.2.2.2) ∈ eightRows))) = true := by
  decide

theorem original24_seven_eight_correlations
    (tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r) :
    CorrelatedOriginal24History q ∧ SevenEightCorrelation q := by
  have hHistory : CorrelatedOriginal24History q :=
    actual196_incoming_clock00111_two_rank_refined
      tau q.c q.b q.f q.a q.e q.d q.C q.B q.U q.V q.W q.L q.r
      q.hc q.hb q.hf q.ha q.he q.hd q.hL q.hr0 q.hr1 q.hcurrent
  have hA : wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7] :=
    hHistory.1.1.2.1
  have hQuad :
      (wordPrefix (columnSum q.a q.V) 5, wordPrefix (columnSum q.f q.U) 5,
        wordPrefix (columnSum q.b q.B) 5, wordPrefix (columnSum q.c q.C) 5)
        ∈ retainedQuadruples := hHistory.2.2.1
  have hProjection := of_decide_eq_true
    ((List.all_eq_true.mp checked_seven_eight_projection)
      (wordPrefix (columnSum q.a q.V) 5, wordPrefix (columnSum q.f q.U) 5,
        wordPrefix (columnSum q.b q.B) 5, wordPrefix (columnSum q.c q.C) 5) hQuad)
  have hCases : q.r = 7 ∨ q.r = 8 := by
    have hUpper := q.hr1
    omega
  refine ⟨hHistory, ?_⟩
  rcases hCases with hSeven | hEight
  · refine Or.inl ⟨hSeven, ?_⟩
    apply hProjection.1
    simpa only [hSeven] using hA
  · refine Or.inr ⟨hEight, ?_⟩
    apply hProjection.2
    simpa only [hEight] using hA

#print axioms original24_seven_eight_correlations
end P196.Direct196Nongrowth.Original24SevenEightCorrelations
