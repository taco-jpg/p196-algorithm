import P196.AdjacentDigitStatistics.AdjacentOnes.Transfers

namespace P196.PaperAdjacentOnes

def fifthRankCondition (fourth fifth : Trace) : Prop :=
  rankFifth fourth.stop fifth.stop ≤ rankFifth fourth.start fifth.start ∧
    (rankFifth fourth.stop fifth.stop = rankFifth fourth.start fifth.start →
      inS fourth.start fifth.start ∧ inS fourth.stop fifth.stop)
instance (fourth fifth : Trace) : Decidable (fifthRankCondition fourth fifth) :=
  inferInstanceAs (Decidable (_ ∧ (_ → _ ∧ _)))

def checkRank (a b : Bool) (x : Nat) : Bool :=
  (paths G (fourthInputs a b) x).all fun fourth =>
    (allPaths G fourth.ports).all fun fifth => decide (fifthRankCondition fourth fifth)

def checkSixth (a b : Bool) (x : Nat) : Bool :=
  (paths G (fourthInputs a b) x).all fun fourth =>
    (allPaths G fourth.ports).all fun fifth =>
      if inS fourth.start fifth.start ∧ inS fourth.stop fifth.stop then
        (allPaths G fifth.ports).all fun _ => decide (fourth.start=15 ∧ fourth.stop=9)
      else true

end P196.PaperAdjacentOnes
