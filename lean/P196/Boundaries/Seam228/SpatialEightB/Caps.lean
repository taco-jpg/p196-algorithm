import P196.Boundaries.Seam228.SpatialEightB.Core
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.ResetTiles

/-! Exact original-clock cap interfaces for the selected spatial-eight
literal collars. All acceptance hypotheses concern complete physical
windows, including the 227-to-0 return. No cap existence is asserted. -/
namespace N228SpatialEightB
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
  last := cell t (s+7)
  rest := [cell t (s+2),cell t (s+3),cell t (s+4),
    cell t (s+5),cell t (s+6),cell t (s+7)]
  init := [cell t s,cell t (s+1),cell t (s+2),cell t (s+3),
    cell t (s+4),cell t (s+5),cell t (s+6)]
  head_form := rfl
  last_form := rfl
  bound := word_bound t s
  first_reset := (cell_facts t s).2
  second_reset := (cell_facts t (s+1)).2
  last_reset := (cell_facts t (s+7)).2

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
      (lowIn t s) (lastDigit t s) (cell (t+1) (s+7)) := by
  rfl

def seam (P R : Nat → List Nat) (s : Nat) : Nat → List Nat :=
  ResetTiles.seam (fun t=>tile t s) P R

def LeftCaps228 (P : Nat → List Nat) (s : Nat) : Prop :=
  ResetTiles.LeftCaps228 (fun t=>tile t s) P

def RightCaps228 (R : Nat → List Nat) (s : Nat) : Prop :=
  ResetTiles.RightCaps228 (fun t=>tile t s) R

def leftRowsB (s : Nat) (rows : List (List Nat)) : Bool :=
  ResetTiles.leftRowsB (fun t=>tile t s) rows

def rightRowsB (s : Nat) (rows : List (List Nat)) : Bool :=
  ResetTiles.rightRowsB (fun t=>tile t s) rows

def capsB (s : Nat) (left right : List (List Nat)) : Bool :=
  ResetTiles.capsB (fun t=>tile t s) left right

theorem capsB_sound (s : Nat) (left right : List (List Nat))
    (h : capsB s left right=true) :
    LeftCaps228 (fun t=>left.getD t []) s ∧
      RightCaps228 (fun t=>right.getD t []) s :=
  ResetTiles.capsB_sound (fun t=>tile t s) left right h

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

theorem lychrel_of_checked (s : Nat) (left right : List (List Nat))
    (h : capsB s left right=true)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < N76CycleLift.seed
      (seam (fun t=>left.getD t []) (fun t=>right.getD t []) s) a k ∧
      Agent120.Neutral.Lychrel 10 (N76CycleLift.seed
        (seam (fun t=>left.getD t []) (fun t=>right.getD t []) s) a k) :=
  lychrel_of_caps _ _ s (capsB_sound s left right h).1
    (capsB_sound s left right h).2 a k ha hk

#print axioms left_frame_formula
#print axioms right_frame_formula
#print axioms capsB_sound
#print axioms first228_of_checked
#print axioms lychrel_of_checked
end N228SpatialEightB
