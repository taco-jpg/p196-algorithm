import P196.OriginalCountObserver.SingletonPropagationDepthBoundary

namespace P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoBase
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.HistoryTenBadSingleton
open P196.OriginalCountObserver.SingletonPropagationDepthBoundary

example : ∀ {N : Nat}, DFA N → Word → Prop :=
  @P196.OriginalCountObserver.SingletonPropagationDepthBoundary.CountedReadySingleton

theorem keyed_same_count_predecessor {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K)
    (v w p : Word)
    (hc : v.pairs.length = w.pairs.length)
    (he : keyedPrefixObservation A M key v =
      keyedPrefixObservation A M key w)
    (hp : Ready p) (hv : v = stepWord p) :
    ∃ q : Word, Ready q ∧ w = stepWord q ∧
      q.pairs.length = p.pairs.length ∧
      key (M.run M.start q.pairs) = key (M.run M.start p.pairs) ∧
      q.center = p.center := by
  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.keyed_same_count_predecessor A M key v w p hc he hp hv

theorem full_raw_parent_observation (p v : Word) (hp : Ready p)
    (he : fullRawSignature v = fullRawSignature (stepWord p)) :
    ∃ q : Word, Ready q ∧ v = stepWord q ∧
      q.pairs.length = p.pairs.length ∧
      observation inner q = observation inner p := by
  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.full_raw_parent_observation p v hp he

theorem counted_singleton_step {B P : Nat}
    (A : DFA B) (M : DFA P) (p : Word)
    (hp : Ready p) (hs : CountedReadySingleton M p) :
    CountedReadySingleton (observer A M) (stepWord p) := by
  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.counted_singleton_step A M p hp hs

theorem bad_first_full_fibre_singleton (v : Word) (hv : Ready v)
    (he : fullRawSignature v = fullRawSignature (stepWord badTarget)) :
    v = stepWord badTarget := by
  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_first_full_fibre_singleton v hv he

theorem bad_second_full_fibre_singleton (v : Word) (hv : Ready v)
    (he : fullRawSignature v =
      fullRawSignature (stepWord (stepWord badTarget))) :
    v = stepWord (stepWord badTarget) := by
  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_second_full_fibre_singleton v hv he

#print axioms keyed_same_count_predecessor
#print axioms full_raw_parent_observation
#print axioms counted_singleton_step
#print axioms bad_first_full_fibre_singleton
#print axioms bad_second_full_fibre_singleton

end P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit
