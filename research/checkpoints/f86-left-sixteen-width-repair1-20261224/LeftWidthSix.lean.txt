import P196.PeriodicCapReturn.LeftFive
import P196.N228SpatialThreeBulk.Rotation

/-! The accepted width-five exclusion propagates to every shorter cap.
The already proved physical spatial-cut extension appends prescribed bulk
coefficients. Only its684 closing-index adapter is new; no roots are
enumerated again. The full684 return premise, including683-to0, is kept. -/
namespace PeriodicCapReturn.LeftWidthSix
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing N228SpatialThreeBulk

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem cell_mod684 (t s : Nat) : cell (t%684) s=cell t s := by
  have h : (t%684)%114=t%114 := by omega
  simp only [cell,h]

/-- Reuse the exact one-cell physical extension at the true684 closure. -/
private theorem left_caps_shift684 (P : Nat → List Nat) (s : Nat)
    (h : LeftCaps 684 (fun t=>tile t s) P) :
    LeftCaps 684 (fun t=>tile t (s+1)) (shiftLeft P s) := by
  intro t ht
  have he := left_cap_shift t s (P t) (P ((t+1)%684)) (h t ht)
  simpa only [shiftLeft,cell_mod684] using he

/-- A complete684 cap can be extended by any prescribed number of bulk
coefficients while moving its spatial cut. All rows remain independent. -/
theorem left_caps_extend684 (P : Nat → List Nat) (s n : Nat)
    (h : LeftCaps 684 (fun t=>tile t s) P) :
    LeftCaps 684 (fun t=>tile t (s+n)) (extendLeft P s n) := by
  induction n with
  | zero => simpa only [extendLeft,Nat.add_zero] using h
  | succ n ih =>
    simpa only [extendLeft,Nat.add_assoc] using
      left_caps_shift684 (extendLeft P s n) (s+n) ih

private theorem left_caps_cut_congr684 (P : Nat → List Nat) (s r : Nat)
    (hc : s%3=r%3) :
    LeftCaps 684 (fun t=>tile t s) P ↔ LeftCaps 684 (fun t=>tile t r) P := by
  simp only [LeftCaps,ResetTiles.leftFrameAt,
    tile,ResetTile.highPort,ResetTile.lowDigit,ResetTile.lowPort,
    ResetTile.highDigit,word,cell,Nat.add_mod,Nat.mod_mod,hc]

/-- Any hypothetical cap of root width at most five would extend to an
already excluded physical width-five cap, at one of the three spatial cuts. -/
theorem no_left_caps684_width_le_five (s : Nat) (P : Nat → List Nat)
    (hwidth : (P 0).length≤5) :
    ¬ LeftCaps 684 (fun t=>tile t s) P := by
  intro h
  let n := 5-(P 0).length
  let Q := extendLeft P s n
  have hQ : LeftCaps 684 (fun t=>tile t (s+n)) Q :=
    left_caps_extend684 P s n h
  have hcut : LeftCaps 684 (fun t=>tile t ((s+n)%3)) Q :=
    (left_caps_cut_congr684 Q (s+n) ((s+n)%3) (by omega)).mp hQ
  have hlen : (Q 0).length=5 := by
    dsimp only [Q]
    rw [extendLeft_length]
    dsimp only [n]
    omega
  exact LeftFive.no_left_caps684_width5 ((s+n)%3) (Nat.mod_lt _ (by decide))
    Q hlen hcut

/-- The lower bound applies at every actual row; width equality is derived
from the original physical acceptances, not imposed as a separate premise. -/
theorem returning_left_width_ge_six684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>tile t s) P) (t : Nat) (ht : t<684) :
    6≤(P t).length := by
  have hroot : 6≤(P 0).length := by
    have hn : ¬ (P 0).length≤5 := by
      intro hs
      exact no_left_caps684_width_le_five s P hs h
    omega
  have hw := Dynamics.left_caps_constant_width 684 (fun u=>tile u s)
    (fun _=>rfl) P h t ht
  rw [hw]
  exact hroot

#print axioms left_caps_extend684
#print axioms no_left_caps684_width_le_five
#print axioms returning_left_width_ge_six684
end PeriodicCapReturn.LeftWidthSix
