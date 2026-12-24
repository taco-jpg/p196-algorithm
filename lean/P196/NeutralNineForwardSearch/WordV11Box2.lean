import P196.NeutralNineForwardSearch.BoxPartition
import P196.NeutralNineForwardSearch.WordV11Box2Part00
import P196.NeutralNineForwardSearch.WordV11Box2Part01
import P196.NeutralNineForwardSearch.WordV11Box2Part02
import P196.NeutralNineForwardSearch.WordV11Box2Part03
import P196.NeutralNineForwardSearch.WordV11Box2Part04
import P196.NeutralNineForwardSearch.WordV11Box2Part05

namespace NeutralNineForwardSearch.WordV11Box2
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def box2 : List (List Nat) :=
  [[17],[13],[7],[7,8,9,10,11,12,13,14,15,16,17,18],[13],[0,1,2,3,4,5,6,7,8,9,10,11],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

theorem box2_rejected : boxRejected box2=true := by
  exact (BoxPartition.rejected_split pre [7,8] [9,10,11,12,13,14,15,16,17,18] post checked_part00 (BoxPartition.rejected_split pre [9,10] [11,12,13,14,15,16,17,18] post checked_part01 (BoxPartition.rejected_split pre [11,12] [13,14,15,16,17,18] post checked_part02 (BoxPartition.rejected_split pre [13,14] [15,16,17,18] post checked_part03 (BoxPartition.rejected_split pre [15,16] [17,18] post checked_part04 checked_part05)))))

theorem no_cap_in_box2 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) box2) : False :=
  no_cap_of_boxRejected box2 box2_rejected P hw hL hbox

#print axioms box2_rejected
#print axioms no_cap_in_box2
end NeutralNineForwardSearch.WordV11Box2
