import P196.Agent117P2641.Agent124PrefixR

/-! A complete sixteen-row inverse certificate for the column prefix
[11,11,0,11]. The existing inverse transducer checks every possible predecessor,
including the 9-to-0 carry wrap. The existing rank theorem covers every width.
This does not classify the remaining binary-eleven prefixes. -/
namespace Direct196Overflow.Prefix11011
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.Certificate
open SevenColumn.ShortBoundary Agent124.PrefixK Agent124.PrefixR
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def target : List Nat := [11,11,0,11]

def tree : RankTree :=
  (.node 170217 [5,15,9,15] 6
    (.node 148331 [2,11,16,17] 1
      (.node 140394 [1,8,17,3] 4
        (.node 139335 [1,5,18,8] 0
          (.node 139311 [1,5,17,3] 0
            .empty
            .empty)
          .empty)
        (.node 148283 [2,11,14,7] 1
          .empty
          .empty))
      (.node 165886 [5,3,9,16] 2
        (.node 150449 [2,17,14,7] 5
          .empty
          .empty)
        (.node 165981 [5,3,14,16] 2
          .empty
          .empty)))
    (.node 212374 [11,18,5,11] 0
      (.node 209752 [11,11,0,11] 7
        (.node 201622 [10,7,9,13] 3
          .empty
          .empty)
        (.node 212365 [11,18,5,2] 0
          .empty
          .empty))
      (.node 212536 [11,18,14,2] 0
        (.node 212410 [11,18,7,9] 0
          .empty
          .empty)
        (.node 212545 [11,18,14,11] 0
          .empty
          .empty))))

/-- The first check uses the complete existing inverse, not a saved edge list.
The second covers every exact source of width below four, including growth
across the prefix boundary. The final lookup binds the stated target. -/
theorem certificate_checked :
    CheckedRows tree (longPred 4) ∧
    (shortWordsK 4).all (fun w => (lookup tree (nextWord w)).isNone)=true ∧
    lookup tree target=some 7 := by
  constructor
  · unfold CheckedRows
    decide +kernel
  · constructor <;> decide +kernel

private theorem rows_closed : RowsClosed 4 (lookup tree) := by
  intro w r hb hr q hq
  exact checkedRows_closed certificate_checked.1 hr hq

private theorem short_closed : ShortClosed 4 (lookup tree) := by
  intro w hw r hr
  have hn := List.all_eq_true.mp certificate_checked.2.1 w hw
  have he : lookup tree (nextWord w)=none := Option.isNone_iff_eq_none.mp hn
  rw [he] at hr
  contradiction

/-- No actual positive admissible word reaches this prefix after time seven.
This includes all short initial widths; no carry sequence is prescribed. -/
theorem iterated_prefix_ancestry (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hp : projectK 4 (iterPairs q L t).2 (iterPairs q L t).1=target) :
    t≤7 := by
  have hr : lookup tree (projectK 4 (iterPairs q L t).2 (iterPairs q L t).1)=some 7 := by
    rw [hp]
    exact certificate_checked.2.2
  exact actual_iterPairs_rank_R (k:=4) (R:=lookup tree) (by decide)
    rows_closed short_closed q L ha t hr

/-- Ordinary decimal ancestry bound with the canonical target representation.
Using projectK also retains the width requirement: a shorter word cannot equal
the four-cell target. No numeric-value/pair-word identification is assumed. -/
theorem ordinary_prefix_ancestry (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0<n) (hc : Canonical (orbit n t) d L)
    (hp : projectK 4 (columnSum d L) L=target) :
    t≤7 := by
  obtain ⟨d0,L0,h0⟩ := canonical_exists n hn
  let q0 := columnSum d0 L0
  have ha : Admissible L0 q0 := canonical_admissible n d0 L0 h0
  obtain ⟨e,he,hrep⟩ :=
    iterPairs_representation n d0 q0 L0 t h0 (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hc
  rw [←hwidth] at hp
  have hcols : ∀ i,i<(iterPairs q0 L0 t).1 →
      columnSum e (iterPairs q0 L0 t).1 i =
      columnSum d (iterPairs q0 L0 t).1 i := by
    intro i hi
    unfold columnSum reflected
    rw [hdigits i hi,hdigits ((iterPairs q0 L0 t).1-1-i) (by omega)]
  have hproject :
      projectK 4 (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1=target := by
    rw [←projectK_congr 4 (columnSum e (iterPairs q0 L0 t).1)
      (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1 hrep]
    rw [projectK_congr 4 (columnSum e (iterPairs q0 L0 t).1)
      (columnSum d (iterPairs q0 L0 t).1) (iterPairs q0 L0 t).1 hcols]
    exact hp
  exact iterated_prefix_ancestry q0 L0 t ha hproject

/-- A hypothetical palindrome in the actual196 orbit cannot have this prior
column prefix. The finite100 theorem closes the only possible time interval;
the result does not assert the full196 conjecture. -/
theorem no_196_palindrome_after_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) :
    projectK 4 (columnSum d L) L≠target := by
  intro hp
  have ht := ordinary_prefix_ancestry 196 t d L (by decide) hc hp
  exact no_palindrome_through_100 (t+1) (by omega) hpal

#print axioms certificate_checked
#print axioms iterated_prefix_ancestry
#print axioms ordinary_prefix_ancestry
#print axioms no_196_palindrome_after_prefix
end Direct196Overflow.Prefix11011
