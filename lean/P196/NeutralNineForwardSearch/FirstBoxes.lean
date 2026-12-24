import P196.NeutralNineForwardSearch.Box

/-! Literal finite boxes from the two saved, previously unfinished descend states.
The assertions below exclude only these exact starting-word boxes. -/
namespace NeutralNineForwardSearch.FirstBoxes
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def box0 : List (List Nat) :=
  [[8],[7,8,9,12,13,17,18],[1,2,11,12],[2,3,4,9],[9],[9],[14],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

theorem box0_rejected : boxRejected box0=true := by
  decide +kernel

theorem no_cap_in_box0 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) box0) : False :=
  no_cap_of_boxRejected box0 box0_rejected P hw hL hbox

#print axioms box0_rejected
#print axioms no_cap_in_box0

def box2 : List (List Nat) :=
  [[17],[14],[14],[0,2,4],[16],[1,3,5],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

theorem box2_rejected : boxRejected box2=true := by
  decide +kernel

theorem no_cap_in_box2 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) box2) : False :=
  no_cap_of_boxRejected box2 box2_rejected P hw hL hbox

#print axioms box2_rejected
#print axioms no_cap_in_box2

end NeutralNineForwardSearch.FirstBoxes
