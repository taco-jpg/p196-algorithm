import P196.NeutralNineForwardSearch.FirstBoxes

/-! The next disjoint starting-word boxes reached in the saved shadow
continuation. No shadow cursor is promoted before these exact checks pass. -/
namespace NeutralNineForwardSearch.Shadow01
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def boxes : List (List (List Nat)) :=
  [[[8],[4,5,12,13,14,16],[5,6,7,15,16,17],[7,8,9,16,17,18],[4],[9],[14],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[8],[4,5,7,8,9,12],[8],[0,3,4,5,7,8],[3],[9],[14],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[8],[4,5,7,8,9,12,13,14,16,17,18],[7],[4,5,6,8,9,10,13,14,15,17,18],[3],[9],[14],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[8],[14,16,18],[16],[13,15,17],[3],[9],[14],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[17],[14],[16],[8,9,10,11,12,13,14,15],[12],[10,11,12,13,14,15,16,17],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[17],[14],[16],[2,4,6,8],[13],[7,9,11,13],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[17],[14],[17],[16,17,18],[0,1,2,10,11],[0,7,8,9,10,17,18],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]],[[17],[14],[18],[7,8,9,10,11,12,13,14,15],[10],[10,11,12,13,14,15,16,17,18],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]]

theorem all_rejected : boxes.all boxRejected=true := by
  decide +kernel

theorem no_cap_for_member (Ds : List (List Nat)) (hm : Ds∈boxes)
    (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) Ds) : False := by
  have h : boxRejected Ds=true := (List.all_eq_true.mp all_rejected) Ds hm
  exact no_cap_of_boxRejected Ds h P hw hL hbox

#print axioms all_rejected
#print axioms no_cap_for_member
end NeutralNineForwardSearch.Shadow01
