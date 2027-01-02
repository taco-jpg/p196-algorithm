import P196.OriginalCountObserver.FirstHit89

namespace P196.OriginalCountObserver.FirstHit89Audit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)

open P196.OriginalCountObserver.FirstHit89

theorem numeric_clocks :
    Lychrel196.orbit 89 13 = 159487405 ∧
    Lychrel196.orbit 89 23 = 1801200002107 ∧
    Lychrel196.orbit 89 24 = 8813200023188 := by
  exact P196.OriginalCountObserver.FirstHit89.numeric_clocks

theorem first_palindrome_at_24 :
    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧
    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k) := by
  exact P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24

theorem hit_target_ready : ModElevenReady hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89.hit_target_ready

theorem hit_target_shape :
    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧
    width hitTarget = 13 ∧ V hitTarget = 8813200023188 := by
  exact P196.OriginalCountObserver.FirstHit89.hit_target_shape

theorem hit_target_bad :
    BadWord (width hitTarget) (columns hitTarget) := by
  exact P196.OriginalCountObserver.FirstHit89.hit_target_bad

theorem hit_target_H10 : ModElevenHistory 10 hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89.hit_target_H10

theorem hit_target_safe5 : SafePredecessors 5 hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89.hit_target_safe5

theorem canonical_hit_target
    (d q : Nat → Nat) (L : Nat)
    (hCan : Canonical 89 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) :
    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89.canonical_hit_target d q L hCan hRep

#print axioms numeric_clocks
#print axioms first_palindrome_at_24
#print axioms hit_target_ready
#print axioms hit_target_shape
#print axioms hit_target_bad
#print axioms hit_target_H10
#print axioms hit_target_safe5
#print axioms canonical_hit_target

end P196.OriginalCountObserver.FirstHit89Audit
