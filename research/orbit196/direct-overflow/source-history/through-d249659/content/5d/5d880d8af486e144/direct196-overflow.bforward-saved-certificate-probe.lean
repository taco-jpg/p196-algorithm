import Lean
import P196.Direct196Overflow.BNeutralSevenRangeBackwardCertificate

/-! SOURCE_ONLY_UNCOMPILED.
Bounded reuse diagnostic for the three conditional second forward images.
This reduces only the saved RankTree lookup functions. It does not evaluate
any inverse row, construct a graph, or assert actual-orbit impossibility.
The original31 and extended123 certificates remain unchanged.
-/
namespace Direct196Overflow.BForwardSavedCertificateProbe
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

macro "savedForwardRange[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BNeutralSevenRangeBackwardCertificate
  let space := `Direct196Overflow.BNeutralSevenRangeBackwardCertificate
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def SecondForwardImages : List (List Nat) :=
  [[2,1,11,3,1,9,9], [2,1,11,3,2,0,0], [2,1,11,4,3,0,0]]

def SavedRanks (w : List Nat) : Option Nat × Option Nat :=
  (lookup reuseNeutral31[certificate] w,
   lookup savedForwardRange[certificate] w)

theorem second_forward_images_unranked (w : List Nat)
    (member : w ∈ SecondForwardImages) :
    SavedRanks w = (none, none) := by
  simp only [SecondForwardImages, List.mem_cons, List.mem_singleton] at member
  rcases member with firstImage | secondImage | thirdImage
  all_goals subst w; decide

end Direct196Overflow.BForwardSavedCertificateProbe
#print axioms Direct196Overflow.BForwardSavedCertificateProbe.SecondForwardImages
#print axioms Direct196Overflow.BForwardSavedCertificateProbe.SavedRanks
#print axioms Direct196Overflow.BForwardSavedCertificateProbe.second_forward_images_unranked
