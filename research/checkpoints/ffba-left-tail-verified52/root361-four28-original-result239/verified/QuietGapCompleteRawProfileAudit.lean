import P196.OriginalCountObserver.QuietGapCompleteRawProfile

namespace P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.QuietGapCompleteRawProfile

set_option autoImplicit false
set_option Elab.async false

theorem family_reached_exact {B P : Nat} (A : DFA B) (M : DFA P)
    (k : Nat) (n : Node B P) :
    reached A M (family (k+1)) n ↔ familyNodeProfile A M k n :=
  P196.OriginalCountObserver.QuietGapCompleteRawProfile.family_reached_exact A M k n

theorem keyed_family_profile_exact {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K) (k : Nat) :
    keyedPrefixObservation A M key (family (k+1)) =
      (familyKeyProfile A M key k,some 0) :=
  P196.OriginalCountObserver.QuietGapCompleteRawProfile.keyed_family_profile_exact A M key k

theorem family_pair_count (k : Nat) :
    (family k).pairs.length = 13 + k :=
  P196.OriginalCountObserver.QuietGapCompleteRawProfile.family_pair_count k

theorem family_carry_zero (k : Nat) :
    CarryParityFactor.prefixState (family k) = 0 :=
  P196.OriginalCountObserver.QuietGapCompleteRawProfile.family_carry_zero k

theorem full_raw_family_profile (k : Nat) :
    fullRawSignature (family (k+1)) =
      (13 + (k+1),(0 : Fin 8),
        (familyKeyProfile fullBase inner
          (decodedLayer fullBase fullBase) k,some 0)) :=
  P196.OriginalCountObserver.QuietGapCompleteRawProfile.full_raw_family_profile k

#print axioms P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit.family_reached_exact
#print axioms P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit.keyed_family_profile_exact
#print axioms P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit.family_pair_count
#print axioms P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit.family_carry_zero
#print axioms P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit.full_raw_family_profile

end P196.OriginalCountObserver.QuietGapCompleteRawProfileAudit
