import P196.Boundaries.Seam228.SpatialThreeBulk.Core
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.ResetTiles

/-! The generic resetting-tile interface instantiated for the historical
clock-10 spatial-three band. Complete physical cap data remain required. -/
namespace N228SpatialThreeBulk
open N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tile (t s : Nat) : ResetTile where
  word := word t s
  first := cell t s
  second := cell t (s+1)
  last := cell t (s+2)
  rest := [cell t (s+2)]
  init := [cell t s,cell t (s+1)]
  head_form := rfl
  last_form := rfl
  bound := (actual_bulk_facts t s).1
  first_reset := (actual_bulk_facts t s).2.1
  second_reset := (actual_bulk_facts t (s+1)).2.1
  last_reset := (actual_bulk_facts t (s+2)).2.1

theorem cell_three (t s : Nat) : cell t (s+3)=cell t s := by
  simp [cell,Nat.add_mod]

theorem word_mod228 (t s : Nat) : word (t%228) s=word t s := by
  have h : (t%228)%114=t%114 := by omega
  simp only [word,cell,h]

def leftFrameAt (t s : Nat) :=
  ResetTiles.leftFrameAt (fun u=>tile u s) t

def rightFrameAt (t s : Nat) :=
  ResetTiles.rightFrameAt (fun u=>tile u s) t

theorem left_frame_formula (t s : Nat) :
    leftFrameAt t s=PeriodicCapGluing.leftFrame (tableFrame (t%76))
      (highIn t s) (lowDigit t s) (highDigit t s) (cell (t+1) s) := by
  rfl

theorem right_frame_formula (t s : Nat) :
    rightFrameAt t s=PeriodicCapGluing.rightFrame (tableFrame (t%76))
      (lowIn t s) (highDigit t (s+2)) (cell (t+1) (s+2)) := by
  have he : highDigit t (s+2)=(tile t s).lastDigit := by
    simp only [highDigit,highIn,ResetTile.lastDigit,ResetTile.highPort,tile]
    rw [show s+2+1=s+3 by omega,cell_three]
  rw [he]
  rfl

def seam (P R : Nat → List Nat) (s : Nat) : Nat → List Nat :=
  ResetTiles.seam (fun t=>tile t s) P R

def LeftCaps228 (P : Nat → List Nat) (s : Nat) : Prop :=
  ResetTiles.LeftCaps228 (fun t=>tile t s) P

def RightCaps228 (R : Nat → List Nat) (s : Nat) : Prop :=
  ResetTiles.RightCaps228 (fun t=>tile t s) R

def capsB (s : Nat) (left right : List (List Nat)) : Bool :=
  ResetTiles.capsB (fun t=>tile t s) left right

theorem first228_of_caps (P R : Nat → List Nat) (s : Nat)
    (hL : LeftCaps228 P s) (hR : RightCaps228 R s) :
    N228Construction.First228 (seam P R s) :=
  ResetTiles.first228_of_caps (fun t=>tile t s) (fun t=>word_mod228 t s) P R hL hR

theorem first228_of_checked (s : Nat) (left right : List (List Nat))
    (h : capsB s left right=true) :
    N228Construction.First228
      (seam (fun t=>left.getD t []) (fun t=>right.getD t []) s) :=
  ResetTiles.first228_of_checked (fun t=>tile t s) (fun t=>word_mod228 t s)
    left right h

theorem lychrel_of_caps (P R : Nat → List Nat) (s : Nat)
    (hL : LeftCaps228 P s) (hR : RightCaps228 R s)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < N76CycleLift.seed (seam P R s) a k ∧
      Agent120.Neutral.Lychrel 10 (N76CycleLift.seed (seam P R s) a k) :=
  ResetTiles.lychrel_of_caps (fun t=>tile t s) (fun t=>word_mod228 t s)
    P R hL hR a k ha hk

#print axioms left_frame_formula
#print axioms right_frame_formula
#print axioms first228_of_caps
#print axioms first228_of_checked
#print axioms lychrel_of_caps
end N228SpatialThreeBulk
