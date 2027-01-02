import P196.OriginalCountObserver.QuietGapNineParentObstruction

namespace P196.OriginalCountObserver.QuietGapNineParentObstructionAudit

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.QuietGapInverseStock

set_option autoImplicit false
set_option Elab.async false

theorem nine_parent_predecessor_prefix (k : Nat) (p : Word)
    (hp : Ready p) (he : stepWord p = nineParent k) :
    ∃ tail : List Nat,
      p.pairs = [8,10,0,1,0,0,0,0,1,0,10,8] ++ tail :=
  QuietGapNineParentObstruction.nine_parent_predecessor_prefix k p hp he

theorem nine_parent_no_two_original_steps
    (k : Nat) (q p : Word) (hq : Ready q) (hp : Ready p)
    (hqp : stepWord q = p) (hpn : stepWord p = nineParent k) : False :=
  QuietGapNineParentObstruction.nine_parent_no_two_original_steps k q p hq hp hqp hpn

theorem nine_parent_not_history_two (k : Nat) :
    ¬ ModElevenHistory 2 (nineParent k) :=
  QuietGapNineParentObstruction.nine_parent_not_history_two k

#print axioms nine_parent_predecessor_prefix
#print axioms nine_parent_no_two_original_steps
#print axioms nine_parent_not_history_two

end P196.OriginalCountObserver.QuietGapNineParentObstructionAudit
