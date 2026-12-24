import P196.NeutralNineForwardSearch.BoxPartition
import P196.NeutralNineForwardSearch.WordV11Box0Part00
import P196.NeutralNineForwardSearch.WordV11Box0Part01
import P196.NeutralNineForwardSearch.WordV11Box0Part02
import P196.NeutralNineForwardSearch.WordV11Box0Part03
import P196.NeutralNineForwardSearch.WordV11Box0Part04
import P196.NeutralNineForwardSearch.WordV11Box0Part05

namespace NeutralNineForwardSearch.WordV11Box0
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def box0 : List (List Nat) :=
  [[8],[17],[10],[6,7,8,9,10,11,12,13,14,15,16,17],[12],[7,8,9,10,11,12,13,14,15,16,17,18],[12],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

theorem box0_rejected : boxRejected box0=true := by
  exact (BoxPartition.rejected_split pre [6,7] [8,9,10,11,12,13,14,15,16,17] post checked_part00 (BoxPartition.rejected_split pre [8,9] [10,11,12,13,14,15,16,17] post checked_part01 (BoxPartition.rejected_split pre [10,11] [12,13,14,15,16,17] post checked_part02 (BoxPartition.rejected_split pre [12,13] [14,15,16,17] post checked_part03 (BoxPartition.rejected_split pre [14,15] [16,17] post checked_part04 checked_part05)))))

theorem no_cap_in_box0 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) box0) : False :=
  no_cap_of_boxRejected box0 box0_rejected P hw hL hbox

#print axioms box0_rejected
#print axioms no_cap_in_box0
end NeutralNineForwardSearch.WordV11Box0
