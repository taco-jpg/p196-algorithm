import P196.NeutralNineForwardSearch.Box

namespace NeutralNineForwardSearch.WordV10Box2
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def box2 : List (List Nat) :=
  [[8],[7,8,12,13,17],[1,10,11],[3,8],[9],[17],[5],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

theorem box2_rejected : boxRejected box2=true := by
  decide +kernel

theorem no_cap_in_box2 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) box2) : False :=
  no_cap_of_boxRejected box2 box2_rejected P hw hL hbox

#print axioms box2_rejected
#print axioms no_cap_in_box2
end NeutralNineForwardSearch.WordV10Box2
