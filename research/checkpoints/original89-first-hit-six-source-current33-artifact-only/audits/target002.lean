import P196.OriginalCountObserver.FirstHit89PrefixFamily

namespace P196.OriginalCountObserver.FirstHit89PrefixFamilyAudit

open Agent107.FoldedDFA
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.FirstHit89PrefixFamily

example : Fin 9 → Fin 11 → List (List Nat) :=
  P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3

example (xs : List Nat) (hx : Eligible 3 xs)
    (m : Fin 9) (r : Fin 11)
    (hm : massObserver.run massObserver.start xs = m)
    (hr : residueObserver.run residueObserver.start xs = r) :
    xs ∈ terminalFamily3 m r :=
  terminal_family_three_complete xs hx m r hm hr

example (q : Query CompactNode)
    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)
    (hEcho : ∀ xs, Eligible 3 xs →
      test q (run nextFast xs compactInitial) = true →
      massObserver.run massObserver.start xs = m ∧
      residueObserver.run residueObserver.start xs = r)
    (hCheck : (terminalFamily3 m r).all (fun xs =>
      decide (test q (run nextFast xs compactInitial) = true →
        xs ∈ answers)) = true) :
    Complete nextFast compactInitial 3 q answers :=
  terminal_family_three_checked q answers m r hEcho hCheck

#print axioms P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete
#print axioms P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked

end P196.OriginalCountObserver.FirstHit89PrefixFamilyAudit
