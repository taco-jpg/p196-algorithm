import MixedPalRankFourFlat
import RunCoverCertificate

namespace Fusion196.MixedPalRankFourFlat
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actual_all (a b L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hq : foldPrefix L q = v a b) :
    foldPrefix (nextWidth q L) (nextColumns q L) = y a b ∧
    foldPrefix (nextWidth (nextColumns q L) (nextWidth q L))
       (nextColumns (nextColumns q L) (nextWidth q L)) = m a b ∧
    foldPrefix (nextWidth (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth (nextColumns q L) (nextWidth q L)))
       (nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
          (nextWidth (nextColumns q L) (nextWidth q L))) = z a b := by
  have hy := complete_physical (stepV a b) L q ha hq
  have ay := NormalizationBridge.admissible_next q L ha
  have hm := complete_physical (stepY a b) _ _ ay hy
  have am := NormalizationBridge.admissible_next (nextColumns q L) (nextWidth q L) ay
  exact ⟨hy,hm,complete_physical (stepM a b) _ _ am hm⟩

theorem actual_realized (a b : Nat) :
    ∃ L q, Admissible L q ∧ foldPrefix L q = v a b ∧
      foldPrefix (nextWidth q L) (nextColumns q L) = y a b ∧
      foldPrefix (nextWidth (nextColumns q L) (nextWidth q L))
        (nextColumns (nextColumns q L) (nextWidth q L)) = m a b ∧
      foldPrefix (nextWidth (nextColumns (nextColumns q L) (nextWidth q L))
          (nextWidth (nextColumns q L) (nextWidth q L)))
        (nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
          (nextWidth (nextColumns q L) (nextWidth q L))) = z a b := by
  obtain ⟨L,q,ha,hq⟩ := complete_realization (stepV a b)
  exact ⟨L,q,ha,hq,actual_all a b L q ha hq⟩

#print axioms actual_all
#print axioms actual_realized
end Fusion196.MixedPalRankFourFlat
