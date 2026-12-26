import P196.Agent117P2641.Agent124PrefixR

/-! Three finite sixth-column refinements of the actual196 overflow branch
[11,11,0,0]. All94 long rows are reused from the saved bounded probe.
Every3969 admissible full source below width6 is checked; none enters the
ranked tree. The remaining all-zero extension is not excluded here. -/
namespace Direct196Overflow.Prefix1100Sixth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.Certificate
open SevenColumn.ShortBoundary Agent124.PrefixK Agent124.PrefixR
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def target (c : Fin 3) : List Nat :=
  if c.val=0 then [11,11,0,0,0,11]
  else if c.val=1 then [11,11,0,0,11,0]
  else [11,11,0,0,11,11]
def bound (c : Fin 3) : Nat :=
  if c.val=0 then 7 else if c.val=1 then 0 else 3

def tree : RankTree :=
  (.node 61446461 [5,15,9,9,15,5] 2
    (.node 53529221 [2,11,14,4,7,8] 1
      (.node 50299897 [1,5,18,7,17,0] 0
        (.node 50291698 [1,5,17,4,3,9] 0
          (.node 50291262 [1,5,17,2,18,10] 0
            (.node 50290809 [1,5,17,1,13,13] 0
              (.node 50290785 [1,5,17,1,12,8] 0
                .empty
                .empty)
              .empty)
            (.node 50291674 [1,5,17,4,2,4] 0
              (.node 50291503 [1,5,17,3,12,4] 0
                .empty
                .empty)
              .empty))
          (.node 50293516 [1,5,17,9,4,3] 0
            (.node 50293470 [1,5,17,9,1,14] 0
              (.node 50291721 [1,5,17,4,4,13] 0
                .empty
                .empty)
              .empty)
            (.node 50299874 [1,5,18,7,15,15] 0
              (.node 50293611 [1,5,17,9,9,3] 0
                .empty
                .empty)
              .empty)))
        (.node 50682684 [1,8,17,4,4,13] 4
          (.node 50681774 [1,8,17,1,13,15] 0
            (.node 50681748 [1,8,17,1,12,8] 0
              (.node 50300092 [1,5,18,8,8,5] 0
                .empty
                .empty)
              .empty)
            (.node 50682663 [1,8,17,4,3,11] 0
              (.node 50682636 [1,8,17,4,2,3] 0
                .empty
                .empty)
              .empty))
          (.node 50684479 [1,8,17,9,4,3] 0
            (.node 50684458 [1,8,17,9,3,1] 0
              (.node 50684432 [1,8,17,9,1,13] 0
                .empty
                .empty)
              .empty)
            (.node 53529174 [2,11,14,4,4,18] 1
              (.node 50684574 [1,8,17,9,9,3] 4
                .empty
                .empty)
              .empty))))
      (.node 54312894 [2,17,14,9,4,7] 1
        (.node 53531063 [2,11,14,9,9,7] 1
          (.node 53530610 [2,11,14,8,4,10] 1
            (.node 53530562 [2,11,14,8,2,0] 0
              (.node 53530127 [2,11,14,6,17,2] 1
                .empty
                .empty)
              .empty)
            (.node 53531017 [2,11,14,9,6,18] 1
              (.node 53530969 [2,11,14,9,4,8] 1
                .empty
                .empty)
              .empty))
          (.node 53547805 [2,11,16,17,16,10] 1
            (.node 53547398 [2,11,16,16,14,2] 1
              (.node 53547351 [2,11,16,16,11,12] 1
                .empty
                .empty)
              .empty)
            (.node 54311151 [2,17,14,4,7,12] 1
              (.node 54311099 [2,17,14,4,4,17] 1
                .empty
                .empty)
              .empty)))
        (.node 59885284 [5,3,9,17,4,1] 1
          (.node 59882506 [5,3,9,9,9,16] 2
            (.node 54312989 [2,17,14,9,9,7] 5
              (.node 54312946 [2,17,14,9,7,2] 1
                .empty
                .empty)
              .empty)
            (.node 59884396 [5,3,9,14,14,6] 2
              (.node 59882601 [5,3,9,9,14,16] 2
                .empty
                .empty)
              .empty))
          (.node 59918596 [5,3,14,14,9,6] 2
            (.node 59918501 [5,3,14,14,4,6] 2
              (.node 59885379 [5,3,9,17,9,1] 2
                .empty
                .empty)
              .empty)
            (.node 61446357 [5,15,9,9,9,15] 6
              (.node 59919408 [5,3,14,16,14,1] 2
                .empty
                .empty)
              .empty)))))
    (.node 76668013 [11,18,5,13,14,11] 0
      (.node 76664593 [11,18,5,4,5,11] 0
        (.node 76664154 [11,18,5,3,1,9] 0
          (.node 75716512 [11,11,0,0,0,11] 7
            (.node 72786077 [10,7,9,14,9,3] 3
              (.node 72784282 [10,7,9,9,9,13] 3
                .empty
                .empty)
              .empty)
            (.node 75716721 [11,11,0,0,11,11] 3
              (.node 75716710 [11,11,0,0,11,0] 0
                .empty
                .empty)
              .empty))
          (.node 76664495 [11,18,5,4,0,8] 0
            (.node 76664334 [11,18,5,3,10,18] 0
              (.node 76664163 [11,18,5,3,1,18] 0
                .empty
                .empty)
              .empty)
            (.node 76664584 [11,18,5,4,5,2] 0
              (.node 76664504 [11,18,5,4,0,17] 0
                .empty
                .empty)
              .empty)))
        (.node 76667744 [11,18,5,13,0,8] 0
          (.node 76667403 [11,18,5,12,1,9] 0
            (.node 76664764 [11,18,5,4,14,11] 0
              (.node 76664755 [11,18,5,4,14,2] 0
                .empty
                .empty)
              .empty)
            (.node 76667583 [11,18,5,12,10,18] 0
              (.node 76667412 [11,18,5,12,1,18] 0
                .empty
                .empty)
              .empty))
          (.node 76667842 [11,18,5,13,5,11] 0
            (.node 76667833 [11,18,5,13,5,2] 0
              (.node 76667753 [11,18,5,13,0,17] 0
                .empty
                .empty)
              .empty)
            (.node 76668004 [11,18,5,13,14,2] 0
              (.node 76667924 [11,18,5,13,9,17] 0
                .empty
                .empty)
              .empty))))
      (.node 76729134 [11,18,14,12,1,9] 0
        (.node 76726226 [11,18,14,4,0,8] 0
          (.node 76725885 [11,18,14,3,1,9] 0
            (.node 76683306 [11,18,7,18,2,9] 0
              (.node 76680057 [11,18,7,9,2,9] 0
                .empty
                .empty)
              .empty)
            (.node 76726065 [11,18,14,3,10,18] 0
              (.node 76725894 [11,18,14,3,1,18] 0
                .empty
                .empty)
              .empty))
          (.node 76726324 [11,18,14,4,5,11] 0
            (.node 76726315 [11,18,14,4,5,2] 0
              (.node 76726235 [11,18,14,4,0,17] 0
                .empty
                .empty)
              .empty)
            (.node 76726495 [11,18,14,4,14,11] 0
              (.node 76726486 [11,18,14,4,14,2] 0
                .empty
                .empty)
              .empty)))
        (.node 76729573 [11,18,14,13,5,11] 0
          (.node 76729475 [11,18,14,13,0,8] 0
            (.node 76729314 [11,18,14,12,10,18] 0
              (.node 76729143 [11,18,14,12,1,18] 0
                .empty
                .empty)
              .empty)
            (.node 76729564 [11,18,14,13,5,2] 0
              (.node 76729484 [11,18,14,13,0,17] 0
                .empty
                .empty)
              .empty))
          (.node 76729744 [11,18,14,13,14,11] 0
            (.node 76729735 [11,18,14,13,14,2] 0
              (.node 76729655 [11,18,14,13,9,17] 0
                .empty
                .empty)
              .empty)
            (.node 76745037 [11,18,16,18,2,9] 0
              .empty
              .empty))))))

/-- Complete long inverse checks, all exact short images, and exact target
ranks7,0,3. The saved edge lists are not trusted by this kernel check. -/
theorem certificate_checked :
    CheckedRows tree (longPred 6) ∧
    (shortWordsK 6).all (fun w => (lookup tree (nextWord w)).isNone)=true ∧
    ∀ c : Fin 3, lookup tree (target c)=some (bound c) := by
  constructor
  · unfold CheckedRows
    decide +kernel
  · constructor <;> decide +kernel

private theorem rows_closed : RowsClosed 6 (lookup tree) := by
  intro w r hb hr q hq
  exact checkedRows_closed certificate_checked.1 hr hq

private theorem short_closed : ShortClosed 6 (lookup tree) := by
  intro w hw r hr
  have hn := List.all_eq_true.mp certificate_checked.2.1 w hw
  have he : lookup tree (nextWord w)=none := Option.isNone_iff_eq_none.mp hn
  rw [he] at hr
  contradiction

/-- Uniform actual admissible-source bounds, including all shorter initial
widths. No actual inward carry sequence is replaced by an independent choice. -/
theorem iterated_prefix_ancestry (c : Fin 3) (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hp : projectK 6 (iterPairs q L t).2 (iterPairs q L t).1=target c) :
    t≤bound c := by
  have hr : lookup tree (projectK 6 (iterPairs q L t).2 (iterPairs q L t).1)=
      some (bound c) := by
    rw [hp]
    exact certificate_checked.2.2 c
  exact actual_iterPairs_rank_R (k:=6) (R:=lookup tree) (by decide)
    rows_closed short_closed q L ha t hr

/-- Exact ordinary-time bound with a canonical target representation.
The projection explicitly retains the actual width. -/
theorem ordinary_prefix_ancestry (n t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 3) (hn : 0<n) (hc : Canonical (orbit n t) d L)
    (hp : projectK 6 (columnSum d L) L=target c) :
    t≤bound c := by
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
      projectK 6 (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1=target c := by
    rw [←projectK_congr 6 (columnSum e (iterPairs q0 L0 t).1)
      (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1 hrep]
    rw [projectK_congr 6 (columnSum e (iterPairs q0 L0 t).1)
      (columnSum d (iterPairs q0 L0 t).1) (iterPairs q0 L0 t).1 hcols]
    exact hp
  exact iterated_prefix_ancestry c q0 L0 t ha hproject

/-- No hypothetical actual196 palindrome has any of these three preceding
six-column projections. The existing finite100 result closes every possible
time allowed by the certified ancestry bounds. -/
theorem no_196_palindrome_after_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 3) (hc : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) :
    projectK 6 (columnSum d L) L≠target c := by
  intro hp
  have ht := ordinary_prefix_ancestry 196 t d L c (by decide) hc hp
  have hb : bound c≤7 := by
    unfold bound
    split
    · omega
    · split <;> omega
  exact no_palindrome_through_100 (t+1) (by omega) hpal

#print axioms certificate_checked
#print axioms iterated_prefix_ancestry
#print axioms ordinary_prefix_ancestry
#print axioms no_196_palindrome_after_prefix
end Direct196Overflow.Prefix1100Sixth
