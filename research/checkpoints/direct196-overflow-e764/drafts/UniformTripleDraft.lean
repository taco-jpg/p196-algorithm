import P196.Agent117P2641.Agent124PrefixR

/-! Excluded research checkpoint requested before the fifth-column refinement.
This four-row certificate records the uniform admissible-source bound for
[11,11,11]. Its actual196 exclusion is already covered by Agent124.FwdW3;
that prior result is not presented as new. Compilation remains pending. -/
namespace Direct196Overflow.UniformTripleDraft
open FoldedDecimal OverflowCarryNormalization
open SevenColumn SevenColumn.Certificate SevenColumn.ShortBoundary
open Agent124.PrefixK Agent124.PrefixR
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def tree : RankTree :=
  .node 8964 [5,15,15] 2
    (.node 7921 [2,17,17] 1
      (.node 7390 [1,8,18] 0 .empty .empty) .empty)
    (.node 11050 [11,11,11] 3 .empty .empty)

theorem certificate_checked :
    CheckedRows tree (longPred 3) ∧
    (shortWordsK 3).all (fun w => (lookup tree (nextWord w)).isNone)=true ∧
    lookup tree [11,11,11]=some 3 := by
  constructor
  · unfold CheckedRows
    decide +kernel
  · constructor <;> decide +kernel

/-- The complete inverse chain has length3; short complete sources are also
covered. This is not a first-palindrome or actual196 theorem. -/
theorem uniform_ancestry (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hp : projectK 3 (iterPairs q L t).2 (iterPairs q L t).1=[11,11,11]) :
    t≤3 := by
  have rows : RowsClosed 3 (lookup tree) := by
    intro w r hb hr z hz
    exact checkedRows_closed certificate_checked.1 hr hz
  have short : ShortClosed 3 (lookup tree) := by
    intro w hw r hr
    have hn := List.all_eq_true.mp certificate_checked.2.1 w hw
    have he : lookup tree (nextWord w)=none := Option.isNone_iff_eq_none.mp hn
    rw [he] at hr
    contradiction
  have hr : lookup tree
      (projectK 3 (iterPairs q L t).2 (iterPairs q L t).1)=some 3 := by
    rw [hp]
    exact certificate_checked.2.2
  exact actual_iterPairs_rank_R (k:=3) (R:=lookup tree) (by decide)
    rows short q L ha t hr

#print axioms certificate_checked
#print axioms uniform_ancestry
end Direct196Overflow.UniformTripleDraft
