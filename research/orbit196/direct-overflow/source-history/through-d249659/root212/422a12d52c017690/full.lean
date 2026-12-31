import P196.Direct196Overflow.BForwardSavedCertificateProbe
set_option autoImplicit false
open Direct196Overflow.BForwardSavedCertificateProbe SevenColumn.Certificate
example : SecondForwardImages = [[2,1,11,3,1,9,9], [2,1,11,3,2,0,0], [2,1,11,4,3,0,0]] := rfl
example (w : List Nat) : SavedRanks w = (lookup reuseNeutral31[certificate] w, lookup savedForwardRange[certificate] w) := rfl
example (w : List Nat) (member : w ∈ SecondForwardImages) : SavedRanks w = (none, none) := second_forward_images_unranked w member
#print axioms Direct196Overflow.BForwardSavedCertificateProbe.SecondForwardImages
#print axioms Direct196Overflow.BForwardSavedCertificateProbe.SavedRanks
#print axioms Direct196Overflow.BForwardSavedCertificateProbe.second_forward_images_unranked
