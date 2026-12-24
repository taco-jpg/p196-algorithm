import P196.PeriodicCapReturn.RightBulkWordPeel

/-! Exact spatial transport of the original684 right-cap predicate.
Padding and peeling use actual physical edges and actual reset carries.
Time76 is not a spatial rotation of the prescribed three-cell bulk. -/
namespace PeriodicCapReturn.RightSpatialCutTransport
open N228SpatialThreeBulk RightBulkWordPeel
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem cell_mod684 (t s : Nat) : cell (t%684) s=cell t s := by
  have hm : (t%684)%114=t%114 := by omega
  simp only [cell,hm]

theorem right_caps_cut_congr684 (R : Nat → List Nat) (s r : Nat)
    (hc : s%3=r%3) :
    RightCaps 684 (fun t=>tile t s) R ↔
      RightCaps 684 (fun t=>tile t r) R := by
  simp only [RightCaps,PeriodicCapGluing.ResetTiles.rightFrameAt,
    tile,PeriodicCapGluing.ResetTile.lowPort,
    PeriodicCapGluing.ResetTile.lastDigit,PeriodicCapGluing.ResetTile.highPort,
    word,cell,Nat.add_mod,Nat.mod_mod,hc]

/-- One actual bulk coefficient is added at every row, including the
successor at the genuine closing edge683-to0. -/
theorem right_caps_shift684 (R : Nat → List Nat) (s : Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) :
    RightCaps 684 (fun t=>tile t (s+2)) (shiftRight R s) := by
  intro t ht
  have he := right_cap_shift t s (R t) (R ((t+1)%684)) (h t ht)
  simpa only [shiftRight,cell_mod684] using he

def padOne (R : Nat → List Nat) (t : Nat) : List Nat :=
  cell t 2::R t

def padTwo (R : Nat → List Nat) (t : Nat) : List Nat :=
  cell t 2::cell t 0::R t

theorem cut_zero_to_two684 (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 0) R) :
    RightCaps 684 (fun t=>tile t 2) (padOne R) := by
  simpa only [padOne,shiftRight] using right_caps_shift684 R 0 h

theorem cut_one_to_two684 (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 1) R) :
    RightCaps 684 (fun t=>tile t 2) (padTwo R) := by
  have h0 := right_caps_shift684 R 1 h
  have h2 := right_caps_shift684 (shiftRight R 1) 3 h0
  have hc := (right_caps_cut_congr684 (shiftRight (shiftRight R 1) 3) 5 2 rfl).mp h2
  have h5 : ∀ t, cell t (3+2)=cell t 2 := fun t=>cell_three t 2
  have h3 : ∀ t, cell t (1+2)=cell t 0 := fun t=>cell_three t 0
  simpa only [padTwo,shiftRight,h5,h3] using hc

def BulkHead684 (s : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t<684 → R t=cell t s::(R t).tail

def peelCell (R : Nat → List Nat) (t : Nat) : List Nat :=
  (R t).tail

/-- A bulk head at every actual row can be removed. This changes the cut
from s to s+1; it does not assert a same-cut return or a shorter row period. -/
theorem right_caps_peel_cell684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R)
    (hhead : BulkHead684 s R) :
    RightCaps 684 (fun t=>tile t (s+1)) (peelCell R) := by
  intro t ht
  have hcur := hhead t ht
  have hn := hhead ((t+1)%684) (Nat.mod_lt _ (by decide))
  rw [cell_mod684] at hn
  have he := h t ht
  change Accept (rightFrameAt t s) (word t s++R t)
    (word (t+1) s++R ((t+1)%684)) at he
  rw [hcur,hn] at he
  exact right_cell_peel t s (peelCell R t) (peelCell R ((t+1)%684)) he

theorem peel_cell_length684 (s : Nat) (R : Nat → List Nat)
    (hhead : BulkHead684 s R) (t : Nat) (ht : t<684) :
    (peelCell R t).length+1=(R t).length := by
  have he := congrArg List.length (hhead t ht)
  simp only [List.length_cons] at he
  exact he.symm

/-- Literal existing bulk data already refute the proposed time76/cut+1
identity. No temporal cap-row identity may be inferred from it. -/
theorem no_time76_shift_one :
    ¬ (∀ t s : Nat, cell (t+76) s=cell t (s+1)) := by
  intro h
  have he := h 0 0
  change (6:Nat)=8 at he
  omega

theorem no_time76_shift_two :
    ¬ (∀ t s : Nat, cell (t+76) s=cell t (s+2)) := by
  intro h
  have he := h 0 0
  change (6:Nat)=4 at he
  omega

#print axioms right_caps_cut_congr684
#print axioms right_caps_shift684
#print axioms cut_zero_to_two684
#print axioms cut_one_to_two684
#print axioms right_caps_peel_cell684
#print axioms peel_cell_length684
#print axioms no_time76_shift_one
#print axioms no_time76_shift_two
end PeriodicCapReturn.RightSpatialCutTransport
