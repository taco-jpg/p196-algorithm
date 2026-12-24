import P196.N152CarrySeparation.CarrySeparation
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

/-! Literal four-coefficient prefix windows. The arbitrary-tail soundness
theorem remains the existing `RenewalPrefixBarrier.take_window_prefix`.
This module makes no physical-cap or existence assertion. -/
namespace N76FixedTraceK4Cut
open N152CarrySeparation

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Params where
  high : Bool
  moving : Bool
  value : Nat
  a : Nat
  b : Nat
  y : Nat
  z : Nat

def Params.shift (p : Params) : Nat := if p.moving then 1 else 0
def Params.portCount (p : Params) : Nat := if p.moving then 19 else 1
def Params.nextValue (p : Params) : Nat := 2*((p.value+p.value/10)%10)

def rawWindow (p : Params) (c d e beta : Nat) : List Nat :=
  let u := p.value
  let X := [u,u,p.a,p.b,c,d] ++ (if p.moving then [e] else [])
  List.zipWith (·+·) (digits X (u/10))
    ((if p.high then [(u+u/10)%10] else []) ++
      (digits X.reverse beta).reverse)

def targetWindow (p : Params) (c' d' : Nat) : List Nat :=
  List.replicate p.shift p.nextValue ++
    [p.nextValue,p.nextValue,p.y,p.z,c',d']

def Step (p : Params) (c d e beta c' d' : Nat) : Prop :=
  rawWindow p c d e beta = targetWindow p c' d'

/-- The two hidden coefficients use the radix19 index `c + 19*d`. -/
def domainB (masks : Nat → Nat) (i state : Nat) : Bool :=
  decide (((masks i)/2^state)%2=1)

def pointB (p : Params) (masks : Nat → Nat) (i state e beta : Nat) : Bool :=
  let raw := rawWindow p (state%19) (state/19) e beta
  let n := p.shift+2
  let guard := raw.take (n+2) == (List.replicate n p.nextValue ++ [p.y,p.z])
  (!guard) || domainB masks (i+1)
    ((raw.drop (n+2)).headD 0 + 19*(raw.drop (n+3)).headD 0)

theorem pointB_sound (p : Params) (masks : Nat → Nat)
    (i state e beta target : Nat)
    (h : pointB p masks i state e beta=true)
    (hs : Step p (state%19) (state/19) e beta (target%19) (target/19)) :
    domainB masks (i+1) target=true := by
  dsimp only [pointB] at h
  unfold Step at hs
  rw [hs] at h
  cases hm : p.moving <;>
    simpa [targetWindow,Params.shift,hm,Nat.mod_add_div] using h

def stageB (parameters : Nat → Params) (masks : Nat → Nat) (i : Nat) : Bool :=
  (List.range 361).all fun state =>
    (!domainB masks i state) ||
      (List.range (parameters i).portCount).all fun e =>
        (List.range 2).all fun beta => pointB (parameters i) masks i state e beta

theorem stageB_sound (parameters : Nat → Params) (masks : Nat → Nat)
    (i : Nat) (hc : stageB parameters masks i=true)
    (state target : Fin 361) (e : Fin (parameters i).portCount) (beta : Fin 2)
    (hd : domainB masks i state=true)
    (hs : Step (parameters i) (state.val%19) (state.val/19) e beta
      (target.val%19) (target.val/19)) :
    domainB masks (i+1) target=true := by
  unfold stageB at hc
  have hstate := List.all_eq_true.mp hc state.val (List.mem_range.mpr state.isLt)
  rw [hd] at hstate
  simp only [Bool.not_true,Bool.false_or] at hstate
  have he := List.all_eq_true.mp hstate e.val (List.mem_range.mpr e.isLt)
  have hb := List.all_eq_true.mp he beta.val (List.mem_range.mpr beta.isLt)
  exact pointB_sound (parameters i) masks i state e beta target hb hs

#print axioms pointB_sound
#print axioms stageB_sound
end N76FixedTraceK4Cut
