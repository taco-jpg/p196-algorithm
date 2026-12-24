import P196.Automata.FoldedTransducer.ExactGraph.TransducerTables

/-! Literal native vendor rows, with its45-state INIT convention.
State0 is INIT. Every following11-state block consists of the no-overflow
state followed by ten overflow delays. Blocks follow low carry then high
carry. This is exactly the order in the pinned vendor folded.py, excluding
INVALID. The no-overflow native delay0 maps to the canonical Int sentinel-1.
End slot0 means E; slot(v+1) means C_v and canonical center some(2*v). -/
namespace Agent104.DFASafety.NativeVendor
open Agent107.FoldedTransducer
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def raw (i : Nat) : Nat × Nat × Nat × Nat :=
  let j := i - 1
  let k := j % 11
  (if k = 0 then 0 else 1, j / 22, (j % 22) / 11, if k = 0 then 0 else k - 1)

def regularView (i : Nat) : State :=
  let (g, c, e, p) := raw i
  ⟨g, c, e, if g = 0 then -1 else Int.ofNat p, true⟩

def sourceViews (i : Nat) : List State :=
  if i = 0 then [initial 0, initial 1] else [regularView i]

def slotCenter (z : Nat) : Option Nat :=
  if z = 0 then none else some (2 * (z - 1))

def stepFrom (g c e p a : Nat) : List (Nat × Nat) :=
  [0, 1].filterMap fun h =>
    if (a + h) / 10 = e then
      let c' := (a + c) / 10
      let hi := (a + h) % 10
      let lo := (a + c) % 10
      let target := if g = 0 then 1 + 22 * c' + 11 * h
                    else 2 + 22 * c' + 11 * h + hi
      some (target, if g = 0 then lo + hi else lo + p)
    else none

def stepRows (i a : Nat) : List (Nat × Nat) :=
  if i = 0 then
    if a = 0 then [] else stepFrom 0 0 0 0 a ++ stepFrom 1 0 1 1 a
  else
    let (g, c, e, p) := raw i
    stepFrom g c e p a

structure FinishRow where
  extra : Option Nat
  slot : Nat
  deriving DecidableEq, Repr

def finishFrom (g c e p z : Nat) : List FinishRow :=
  if z = 0 then
    if c = e then [⟨none, if g = 0 then 0 else p + 1⟩] else []
  else
    let sm := 2 * (z - 1) + c
    if sm / 10 = e then
      if g = 0 then [⟨none, sm % 10 + 1⟩] else [⟨some (sm % 10 + p), 0⟩]
    else []

def finishRows (i z : Nat) : List FinishRow :=
  if i = 0 then
    if z = 0 ∨ z = 1 then []
    else finishFrom 0 0 0 0 z ++ finishFrom 1 0 1 1 z
  else
    let (g, c, e, p) := raw i
    finishFrom g c e p z

def StepSound (i a : Nat) (r : Nat × Nat) : Prop :=
  (0 < r.1 ∧ r.1 < 45) ∧
    ∃ s ∈ sourceViews i,
      Transition s a (regularView r.1) ∧
        r.2 = emit s a (regularView r.1).high

def FinishSound (i z : Nat) (r : FinishRow) : Prop :=
  r.slot < 11 ∧ ∃ s ∈ sourceViews i,
    Terminal s (slotCenter z) ∧
      r.extra = terminalExtra s (slotCenter z) ∧
      slotCenter r.slot = terminalCenter s (slotCenter z)

private theorem views_mem_checked :
    ∀ i : Fin 45, ∀ s ∈ sourceViews i.val, s ∈ Table.states := by
  decide +kernel

private theorem step_rows_checked :
    ∀ i : Fin 45, ∀ a : Fin 19, ∀ r ∈ stepRows i.val a.val,
      StepSound i.val a.val r := by
  unfold StepSound
  decide +kernel

private theorem finish_rows_checked :
    ∀ i : Fin 45, ∀ z : Fin 11, ∀ r ∈ finishRows i.val z.val,
      FinishSound i.val z.val r := by
  unfold FinishSound
  decide +kernel

theorem native_views_mem (i : Nat) (hi : i < 45)
    (s : State) (hs : s ∈ sourceViews i) : s ∈ Table.states :=
  views_mem_checked ⟨i, hi⟩ s hs

theorem native_step_rows_sound (i a : Nat) (hi : i < 45) (ha : a < 19)
    (r : Nat × Nat) (hr : r ∈ stepRows i a) : StepSound i a r :=
  step_rows_checked ⟨i, hi⟩ ⟨a, ha⟩ r hr

theorem native_finish_rows_sound (i z : Nat) (hi : i < 45) (hz : z < 11)
    (r : FinishRow) (hr : r ∈ finishRows i z) : FinishSound i z r :=
  finish_rows_checked ⟨i, hi⟩ ⟨z, hz⟩ r hr

def allSteps : List (Nat × Nat) :=
  (List.range 45).flatMap fun i => (List.range 19).flatMap fun a => stepRows i a

def activePairs : List (Nat × Nat) :=
  ((List.range 45).flatMap fun i => (List.range 19).map fun a => (i, a)).filter
    fun p => !(stepRows p.1 p.2).isEmpty

def allFinishes : List FinishRow :=
  (List.range 45).flatMap fun i => (List.range 11).flatMap fun z => finishRows i z

theorem native_table_counts :
    activePairs.length = 458 ∧ allSteps.length = 872 ∧
    (allFinishes.filter fun r => r.extra.isNone).length = 46 ∧
    (allFinishes.filter fun r => r.extra.isSome).length = 205 := by
  decide +kernel

#print axioms native_views_mem
#print axioms native_step_rows_sound
#print axioms native_finish_rows_sound
#print axioms native_table_counts
end Agent104.DFASafety.NativeVendor
