import P196.FoldedCarryTransducer.Definitions

/-! Uncompiled local certificate draft. Does not assert an orbit or existence theorem. -/
namespace Opp9FlatShell
open Agent107.FoldedTransducer

structure Port where
  h0 : Nat
  l0 : Nat
  lo : Nat
  ho : Nat
  deriving DecidableEq, Repr

def flatEmit (a l h : Nat) : Nat :=
  emit ⟨0, l, 0, -1, true⟩ a h

def layer (s t : Port) (a b l h : Nat) : Prop :=
  (a+l)/10 = s.lo ∧ (b+h)/10 = s.ho ∧
  t = ⟨(a+s.h0)/10, (b+s.l0)/10, l, h⟩ ∧
  flatEmit a l s.h0 = 9 ∧ flatEmit b s.l0 h = 9

instance (s t : Port) (a b l h : Nat) : Decidable (layer s t a b l h) := by
  unfold layer
  infer_instance

def s0 : Port := ⟨0,1,1,0⟩
def s1 : Port := ⟨0,0,1,0⟩
def s2 : Port := ⟨0,0,1,1⟩
def s3 : Port := ⟨0,1,1,1⟩

theorem shell_cycle :
    layer s0 s1 9 4 1 0 ∧
    layer s1 s2 9 4 1 1 ∧
    layer s2 s3 9 14 1 1 ∧
    layer s3 s0 9 14 1 0 := by decide

end Opp9FlatShell
