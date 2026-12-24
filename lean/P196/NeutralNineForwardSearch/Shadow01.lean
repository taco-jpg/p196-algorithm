import P196.NeutralNineForwardSearch.BoxPartition
import P196.NeutralNineForwardSearch.Shadow01Part00
import P196.NeutralNineForwardSearch.Shadow01Part01
import P196.NeutralNineForwardSearch.Shadow01Part02
import P196.NeutralNineForwardSearch.Shadow01Part03
import P196.NeutralNineForwardSearch.Shadow01Part04
import P196.NeutralNineForwardSearch.Shadow01Part05
import P196.NeutralNineForwardSearch.Shadow01Part06
import P196.NeutralNineForwardSearch.Shadow01Part07
import P196.NeutralNineForwardSearch.Shadow01Part08
import P196.NeutralNineForwardSearch.Shadow01Part09
import P196.NeutralNineForwardSearch.Shadow01Part10
import P196.NeutralNineForwardSearch.Shadow01Part11
import P196.NeutralNineForwardSearch.Shadow01Part12
import P196.NeutralNineForwardSearch.Shadow01Part13
import P196.NeutralNineForwardSearch.Shadow01Part14
import P196.NeutralNineForwardSearch.Shadow01Part15
import P196.NeutralNineForwardSearch.Shadow01Part16
import P196.NeutralNineForwardSearch.Shadow01Part17

/-! The original eight boxes, proved by bounded kernel checks and exact
Cartesian partition transport. No shadow cursor is promoted here. -/
namespace NeutralNineForwardSearch.Shadow01
open NeutralNineForwardSearch NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem rejected_box0 : boxRejected box0=true := by
  exact (BoxPartition.rejected_split pre0 [4] [5,12,13,14,16] post0 checked_part00 (BoxPartition.rejected_split pre0 [5] [12,13,14,16] post0 checked_part01 (BoxPartition.rejected_split pre0 [12] [13,14,16] post0 checked_part02 (BoxPartition.rejected_split pre0 [13] [14,16] post0 checked_part03 (BoxPartition.rejected_split pre0 [14] [16] post0 checked_part04 checked_part05)))))

private theorem rejected_box1 : boxRejected box1=true := by
  exact checked_part06

private theorem rejected_box2 : boxRejected box2=true := by
  exact (BoxPartition.rejected_split pre2 [4,5,7,8,9] [12,13,14,16,17,18] post2 checked_part07 (BoxPartition.rejected_split pre2 [12,13,14,16,17] [18] post2 checked_part08 checked_part09))

private theorem rejected_box3 : boxRejected box3=true := by
  exact checked_part10

private theorem rejected_box4 : boxRejected box4=true := by
  exact checked_part11

private theorem rejected_box5 : boxRejected box5=true := by
  exact checked_part12

private theorem rejected_box6 : boxRejected box6=true := by
  exact (BoxPartition.rejected_split pre6 [16] [17,18] post6 checked_part13 (BoxPartition.rejected_split pre6 [17] [18] post6 checked_part14 checked_part15))

private theorem rejected_box7 : boxRejected box7=true := by
  exact (BoxPartition.rejected_split pre7 [7,8,9,10,11,12,13] [14,15] post7 checked_part16 checked_part17)

theorem all_rejected : boxes.all boxRejected=true := by
  apply List.all_eq_true.mpr
  intro Ds hm
  change Ds ∈ [box0,box1,box2,box3,box4,box5,box6,box7] at hm
  simp only [List.mem_cons, List.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil
  · exact rejected_box0
  · exact rejected_box1
  · exact rejected_box2
  · exact rejected_box3
  · exact rejected_box4
  · exact rejected_box5
  · exact rejected_box6
  · exact rejected_box7
  · cases hnil

theorem no_cap_for_member (Ds : List (List Nat)) (hm : Ds∈boxes)
    (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hbox : FitsBox (P 0) Ds) : False := by
  have h : boxRejected Ds=true := (List.all_eq_true.mp all_rejected) Ds hm
  exact no_cap_of_boxRejected Ds h P hw hL hbox

#print axioms all_rejected
#print axioms no_cap_for_member
end NeutralNineForwardSearch.Shadow01
