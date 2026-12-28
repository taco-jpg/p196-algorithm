import P196.Direct196Nongrowth.BoundaryFourInverseRows

/-!
SOURCE_ONLY_UNCOMPILED.
Combine the two new boundary rows with three existing ancestry exclusions.
Every application concerns the supplied SAME canonical row. No inverse row
or old rank certificate is recomputed in this aggregate theorem.
-/
namespace P196.Direct196Nongrowth.BoundaryFourRankReuse
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

def fourParents : List Word :=
  [[4,18,0,10,0],[4,18,0,10,5],[4,18,5,0,1],
   [4,18,5,0,5],[4,18,5,4,15]]

theorem numeric_after_three_no_four_parent
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ fourParents) := by
  intro hbad
  have hNew := BoundaryFourInverseRows.numeric_after_three_no_new_four_parent
    n t hn ht d L hd hL
  have hOld := ElevenGrandparentGrowth.numeric_after_three_no_cut_prefix
    n t hn ht d L hd hL
  have hGrand := GrandparentNongrowthFiveCuts.numeric_after_three_no_cut_prefix
    n t hn ht d L hd hL
  have hcases :
      wordPrefix (columnSum d L) 5 = [4,18,0,10,0] ∨
      wordPrefix (columnSum d L) 5 = [4,18,0,10,5] ∨
      wordPrefix (columnSum d L) 5 = [4,18,5,0,1] ∨
      wordPrefix (columnSum d L) 5 = [4,18,5,0,5] ∨
      wordPrefix (columnSum d L) 5 = [4,18,5,4,15] := by
    simpa only [fourParents, List.mem_cons, List.mem_singleton] using hbad
  rcases hcases with hFirst | hSecond | hThird | hFourth | hFifth
  · apply hNew
    rw [hFirst]
    decide
  · apply hOld
    rw [hSecond]
    decide
  · apply hOld
    rw [hThird]
    decide
  · apply hNew
    rw [hFourth]
    decide
  · apply hGrand
    rw [hFifth]
    decide

#print axioms numeric_after_three_no_four_parent
end P196.Direct196Nongrowth.BoundaryFourRankReuse
