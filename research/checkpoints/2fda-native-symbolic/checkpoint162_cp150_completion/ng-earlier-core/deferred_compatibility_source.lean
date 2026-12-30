import P196.Actual196C2BOneNongrowingEarlierCore
import P196.Actual196C2BOneNongrowingEarlier

/-!
Literal definitional compatibility only, with zero new mathematical credit.
The original module is unchanged. Its pending growing-context custody still
gates this compatibility file; it does not gate the independent core.
All three propositions keep exactly the original parameters and witnesses.
No original FirstHitSegment consumer is replaced.
-/
namespace Actual196C2BOneNongrowingEarlierCoreCompatibility

set_option autoImplicit false
set_option Elab.async false

theorem fifth_frame_iff
    (j c n K : Nat) (q : Nat → Nat) :
    Actual196C2BOneNongrowingEarlierCore.BOneNongrowingFifthFrame j c n K q ↔
      Actual196C2BOneFifthCoupling.BOneNongrowingFifthFrame j c n K q :=
  Iff.rfl

theorem upper_source_iff
    (t L j c n : Nat) (d : Nat → Nat) :
    Actual196C2BOneNongrowingEarlierCore.BOneNongrowingUpperSource t L j c n d ↔
      Actual196C2BOneNongrowingEarlier.BOneNongrowingUpperSource t L j c n d :=
  Iff.rfl

theorem earlier_history_iff
    (t L j c n : Nat) (d : Nat → Nat) :
    Actual196C2BOneNongrowingEarlierCore.BOneNongrowingEarlierHistory t L j c n d ↔
      Actual196C2BOneNongrowingEarlier.BOneNongrowingEarlierHistory t L j c n d :=
  Iff.rfl

#print axioms fifth_frame_iff
#print axioms upper_source_iff
#print axioms earlier_history_iff

end Actual196C2BOneNongrowingEarlierCoreCompatibility
