import P196.OriginalMotifNineRightCore

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifNineRightCore

/-! Complete imported types. SOURCE_ONLY_UNCOMPILED. -/

example : ∀ (a : Frame),
    Nat :=
  @P196.OriginalMotifNineRightCore.rightNineCount

example : ∀ (a : Frame),
    Frame :=
  @P196.OriginalMotifNineRightCore.rightNineCore

example : ∀ (a : Frame),
    a.right = motifPower [9] (rightNineCount a) ++ (rightNineCore a).right ∧
    (∀ S : List Nat, (rightNineCore a).right ≠ 9 :: S) ∧
    (rightNineCore a).left = a.left ∧
    (rightNineCore a).motif = a.motif ∧
    (rightNineCore a).center = a.center :=
  @P196.OriginalMotifNineRightCore.right_nine_core_spec

example : ∀ (a : Frame) (ha : a.motif = [9]) (k : Nat),
    a.word k = (rightNineCore a).word (k + rightNineCount a) :=
  @P196.OriginalMotifNineRightCore.right_nine_core_word

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (ha : a.motif = [9]) (hb : b.motif = [9])
    (hout : e.outMotif = [9]),
    ∃ v : MotifEdge (rightNineCore a) (rightNineCore b),
      v.overflow = e.overflow ∧ v.port = e.port ∧ v.finish = e.finish ∧
      v.outLeft = e.outLeft ∧ v.outMotif = e.outMotif ∧
      v.bridge = e.bridge ∧ v.leftAdded = e.leftAdded ∧
      rightNineCount a + v.rightAdded = e.rightAdded + rightNineCount b ∧
      rightNineCount a + v.added = e.added + rightNineCount b ∧
      e.outRight = motifPower [9] (rightNineCount a) ++ v.outRight :=
  @P196.OriginalMotifNineRightCore.nine_edge_right_core

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9]),
    ∃ v : ∀ j, j < p →
      MotifEdge (rightNineCore (f j)) (rightNineCore (f (j + 1))),
      rightNineCore (f p) = rightNineCore (f 0) ∧
      (∀ j, j ≤ p →
        (rightNineCore (f j)).left = (f j).left ∧
        (rightNineCore (f j)).motif = [9] ∧
        (rightNineCore (f j)).center = (f j).center ∧
        (∀ R : List Nat, (rightNineCore (f j)).right ≠ 9 :: R) ∧
        ∀ k : Nat, (f j).word k =
          (rightNineCore (f j)).word (k + rightNineCount (f j))) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outLeft = (e j hj).outLeft ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        rightNineCount (f j) + (v j hj).rightAdded =
          (e j hj).rightAdded + rightNineCount (f (j + 1)) ∧
        rightNineCount (f j) + (v j hj).added =
          (e j hj).added + rightNineCount (f (j + 1)) ∧
        (e j hj).outRight =
          motifPower [9] (rightNineCount (f j)) ++ (v j hj).outRight) ∧
      ∀ g h : Nat → Nat,
        (∀ j (hj : j < p), g j = (e j hj).added) →
        (∀ j (hj : j < p), h j = (v j hj).added) →
        budgetSum h p = budgetSum g p :=
  @P196.OriginalMotifNineRightCore.returned_nine_right_core

#print axioms P196.OriginalMotifNineRightCore.rightNineCount
#print axioms P196.OriginalMotifNineRightCore.rightNineCore
#print axioms P196.OriginalMotifNineRightCore.right_nine_core_spec
#print axioms P196.OriginalMotifNineRightCore.right_nine_core_word
#print axioms P196.OriginalMotifNineRightCore.nine_edge_right_core
#print axioms P196.OriginalMotifNineRightCore.returned_nine_right_core
