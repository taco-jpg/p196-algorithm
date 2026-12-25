import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part3
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part4
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part5
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part6
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part7
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part8
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part12
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part13
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part14
import P196.NeutralNineForwardSearch.HeldQ0.Offset0Part15
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part3
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part4
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part5
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part6
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part7
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part8
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part12
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part13
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part14
import P196.NeutralNineForwardSearch.HeldQ0.Offset2Part15

namespace NeutralNineForwardSearch.HeldQ0
open NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem offset0_rejected : residueBoxRejected Offset0.box=true := by
  exact (rejected_split Offset0.pre [3] [4,5,6,7,8,12,13,14,15] Offset0.post Offset0.checked_part3 (rejected_split Offset0.pre [4] [5,6,7,8,12,13,14,15] Offset0.post Offset0.checked_part4 (rejected_split Offset0.pre [5] [6,7,8,12,13,14,15] Offset0.post Offset0.checked_part5 (rejected_split Offset0.pre [6] [7,8,12,13,14,15] Offset0.post Offset0.checked_part6 (rejected_split Offset0.pre [7] [8,12,13,14,15] Offset0.post Offset0.checked_part7 (rejected_split Offset0.pre [8] [12,13,14,15] Offset0.post Offset0.checked_part8 (rejected_split Offset0.pre [12] [13,14,15] Offset0.post Offset0.checked_part12 (rejected_split Offset0.pre [13] [14,15] Offset0.post Offset0.checked_part13 (rejected_split Offset0.pre [14] [15] Offset0.post Offset0.checked_part14 Offset0.checked_part15)))))))))

theorem no_cap_offset0 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hmass : (P 0).sum % 9 = 3) (hbox : FitsBox (P 0) Offset0.box) : False :=
  no_cap_of_residueBoxRejected Offset0.box offset0_rejected P hw hL hmass hbox

theorem offset2_rejected : residueBoxRejected Offset2.box=true := by
  exact (rejected_split Offset2.pre [3] [4,5,6,7,8,12,13,14,15] Offset2.post Offset2.checked_part3 (rejected_split Offset2.pre [4] [5,6,7,8,12,13,14,15] Offset2.post Offset2.checked_part4 (rejected_split Offset2.pre [5] [6,7,8,12,13,14,15] Offset2.post Offset2.checked_part5 (rejected_split Offset2.pre [6] [7,8,12,13,14,15] Offset2.post Offset2.checked_part6 (rejected_split Offset2.pre [7] [8,12,13,14,15] Offset2.post Offset2.checked_part7 (rejected_split Offset2.pre [8] [12,13,14,15] Offset2.post Offset2.checked_part8 (rejected_split Offset2.pre [12] [13,14,15] Offset2.post Offset2.checked_part12 (rejected_split Offset2.pre [13] [14,15] Offset2.post Offset2.checked_part13 (rejected_split Offset2.pre [14] [15] Offset2.post Offset2.checked_part14 Offset2.checked_part15)))))))))

theorem no_cap_offset2 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hmass : (P 0).sum % 9 = 3) (hbox : FitsBox (P 0) Offset2.box) : False :=
  no_cap_of_residueBoxRejected Offset2.box offset2_rejected P hw hL hmass hbox

#print axioms offset0_rejected
#print axioms no_cap_offset0
#print axioms offset2_rejected
#print axioms no_cap_offset2
end NeutralNineForwardSearch.HeldQ0
