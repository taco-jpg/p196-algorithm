import P196.NeutralNineForwardSearch.Box

namespace NeutralNineForwardSearch.WordV10Box0
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def box0 : List (List Nat) :=
  [[8],[5],[13],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[1],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[12],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

theorem box0_rejected : boxRejected box0=true := by
  decide +kernel

theorem no_cap_in_box0 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) box0) : False :=
  no_cap_of_boxRejected box0 box0_rejected P hw hL hbox

#print axioms box0_rejected
#print axioms no_cap_in_box0
end NeutralNineForwardSearch.WordV10Box0
