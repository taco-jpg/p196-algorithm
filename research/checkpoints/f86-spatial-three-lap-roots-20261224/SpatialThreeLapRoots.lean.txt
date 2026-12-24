import P196.PeriodicCapReturn.RightRootSixteen.Core

/-! The same original 684-row right cap can be viewed from any 228-step lap.
This reindexes its actual rows; it does not equate different lap roots.
The accepted sixteen-edge root domain then applies at every lap root.
No finite certificate or graph computation is repeated. -/
namespace PeriodicCapReturn.SpatialThreeLapRoots
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rotateLaps (R : Nat → List Nat) (j t : Nat) : List Nat :=
  R ((t+228*j)%684)

private theorem cell_lap (j t s : Nat) :
    cell ((t+228*j)%684) s=cell t s := by
  have hm : ((t+228*j)%684)%114=t%114 := by omega
  simp only [cell,hm]

private theorem cell_lap_next (j t s : Nat) :
    cell (((t+228*j)%684)+1) s=cell (t+1) s := by
  have hm : (((t+228*j)%684)+1)%114=(t+1)%114 := by omega
  simp only [cell,hm]

private theorem word_lap (j t s : Nat) :
    word ((t+228*j)%684) s=word t s := by
  simp only [word,cell_lap]

private theorem word_lap_next (j t s : Nat) :
    word (((t+228*j)%684)+1) s=word (t+1) s := by
  simp only [word,cell_lap_next]

private theorem frame_lap (j t s : Nat) :
    rightFrameAt ((t+228*j)%684) s=rightFrameAt t s := by
  have hm : ((t+228*j)%684)%76=t%76 := by omega
  simp only [right_frame_formula,hm,N228SpatialThreeBulk.lowIn,
    N228SpatialThreeBulk.highDigit,N228SpatialThreeBulk.highIn,
    cell_lap,cell_lap_next]

/-- This uses the actual final edge of the original cap when the reindexed
successor wraps. It never identifies R t with R (t+228). -/
theorem right_caps_rotate_laps (s j : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R) :
    RightCaps 684 (fun t=>tile t s) (rotateLaps R j) := by
  intro t ht
  have hm : (t+228*j)%684<684 := Nat.mod_lt _ (by decide)
  have he := h ((t+228*j)%684) hm
  have hnext :
      (((t+228*j)%684)+1)%684=(((t+1)%684)+228*j)%684 := by omega
  change Accept (rightFrameAt ((t+228*j)%684) s)
    (word ((t+228*j)%684) s++R ((t+228*j)%684))
    (word (((t+228*j)%684)+1) s++R ((((t+228*j)%684)+1)%684)) at he
  change Accept (rightFrameAt t s)
    (word t s++R ((t+228*j)%684))
    (word (t+1) s++R ((((t+1)%684)+228*j)%684))
  simpa only [frame_lap,word_lap,word_lap_next,hnext] using he

/-- The existing root domain holds simultaneously at all three lap roots.
A displayed two-cell decomposition is required only at the selected actual row. -/
theorem returning_lap_root_pair684 (s : Fin 3) (j : Nat)
    (R : Nat → List Nat) (x y : Nat) (T : List Nat)
    (hz : R ((228*j)%684)=x::y::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    [x,y]∈RightRootSixteen.rootPairs s.val := by
  have he := right_caps_rotate_laps s.val j R h
  have hroot : rotateLaps R j 0=x::y::T := by
    simpa only [rotateLaps,Nat.zero_add] using hz
  exact RightRootSixteen.returning_right_root_pair684 s
    (rotateLaps R j) x y T hroot he

theorem returning_cut2_lap_root_pair684 (j : Nat)
    (R : Nat → List Nat) (x y : Nat) (T : List Nat)
    (hz : R ((228*j)%684)=x::y::T)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    (x=4 ∨ x=13) ∧ (y=6 ∨ y=15) := by
  have he := right_caps_rotate_laps 2 j R h
  have hroot : rotateLaps R j 0=x::y::T := by
    simpa only [rotateLaps,Nat.zero_add] using hz
  exact RightRootSixteen.returning_cut2_root_pair684
    (rotateLaps R j) x y T hroot he

theorem checked_lap_root_pair684 (s : Fin 3) (j : Nat)
    (left right : List (List Nat))
    (h : capsB 684 (fun t=>tile t s.val) left right=true)
    (x y : Nat) (T : List Nat)
    (hz : right.getD ((228*j)%684) []=x::y::T) :
    [x,y]∈RightRootSixteen.rootPairs s.val :=
  returning_lap_root_pair684 s j (fun t=>right.getD t []) x y T hz
    (capsB_sound 684 (fun t=>tile t s.val) left right h).2

#print axioms right_caps_rotate_laps
#print axioms returning_lap_root_pair684
#print axioms returning_cut2_lap_root_pair684
#print axioms checked_lap_root_pair684
end PeriodicCapReturn.SpatialThreeLapRoots
