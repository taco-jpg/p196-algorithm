import P196.X07AdaptiveZeros.ThirdPredecessorRouteFinite

/-! Three coherent inverse levels of the established regular Route:
growth, nongrowth, nongrowth. Every state keeps both actual carry ports.
The physical source has even width. Finite closure and centre implications
are kernel checked; the computed graph is not taken as a proof. -/
namespace X07AdaptiveZeros.ExceptionalFifth
open N152CarrySeparation.NeutralRunInverse
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure State where
  phase : Nat
  low3 : Nat
  high3 : Nat
  low4 : Nat
  high4 : Nat
  previous5 : Nat
  low5 : Nat
  high5 : Nat
  deriving DecidableEq, Repr

def states : List State := [
  ⟨1,1,0,0,0,5,0,0⟩,
  ⟨1,1,0,0,0,5,0,1⟩,
  ⟨1,1,0,0,0,14,1,0⟩,
  ⟨1,1,0,0,0,14,1,1⟩,
  ⟨1,1,0,0,1,9,1,0⟩,
  ⟨1,0,0,1,0,2,0,0⟩,
  ⟨1,0,0,1,0,2,0,1⟩,
  ⟨2,0,1,1,0,3,0,0⟩,
  ⟨2,0,1,1,0,3,0,1⟩,
  ⟨1,1,0,1,1,4,0,0⟩,
  ⟨1,1,0,1,1,4,0,1⟩,
  ⟨2,0,0,0,0,1,0,0⟩,
  ⟨2,0,0,0,0,1,0,1⟩,
  ⟨2,0,0,0,0,10,1,0⟩,
  ⟨2,0,0,0,0,10,1,1⟩,
  ⟨3,1,0,0,0,5,0,0⟩,
  ⟨3,1,0,0,0,5,0,1⟩,
  ⟨3,1,0,0,0,14,1,0⟩,
  ⟨3,1,0,0,0,14,1,1⟩,
  ⟨1,0,0,1,1,7,0,0⟩,
  ⟨1,0,0,1,1,7,0,1⟩,
  ⟨2,0,1,1,1,8,0,0⟩,
  ⟨2,0,1,1,1,8,0,1⟩,
  ⟨1,0,0,1,1,16,1,0⟩,
  ⟨1,0,0,1,1,16,1,1⟩,
  ⟨2,0,1,1,1,17,1,0⟩,
  ⟨2,0,1,1,1,17,1,1⟩,
  ⟨1,1,0,1,0,9,0,1⟩,
  ⟨3,0,0,0,1,2,0,0⟩,
  ⟨3,0,0,0,1,2,0,1⟩,
  ⟨3,0,0,0,1,11,1,0⟩,
  ⟨3,0,0,0,1,11,1,1⟩,
  ⟨3,1,0,0,1,9,1,0⟩,
  ⟨1,0,1,1,1,4,0,0⟩,
  ⟨1,0,1,1,1,4,0,1⟩,
  ⟨2,0,0,1,0,6,0,0⟩,
  ⟨2,0,0,1,0,6,0,1⟩,
  ⟨1,0,1,1,1,13,1,0⟩,
  ⟨1,0,1,1,1,13,1,1⟩,
  ⟨2,0,0,1,0,15,1,0⟩,
  ⟨2,0,0,1,0,15,1,1⟩,
  ⟨3,1,0,1,0,9,0,1⟩,
  ⟨1,0,0,0,1,11,1,0⟩,
  ⟨1,0,0,0,1,11,1,1⟩,
  ⟨2,0,1,0,1,12,1,0⟩,
  ⟨2,0,1,0,1,12,1,1⟩,
  ⟨0,0,0,1,0,9,0,0⟩,
  ⟨0,0,0,1,0,18,1,0⟩,
  ⟨0,0,0,1,0,18,1,1⟩,
  ⟨3,0,1,1,0,9,0,1⟩,
  ⟨0,0,1,1,1,0,0,0⟩,
  ⟨0,0,1,1,1,0,0,1⟩,
  ⟨3,0,0,1,0,2,0,0⟩,
  ⟨3,0,0,1,0,2,0,1⟩,
  ⟨3,1,0,1,1,4,0,0⟩,
  ⟨3,1,0,1,1,4,0,1⟩,
  ⟨1,0,1,1,0,9,0,1⟩,
  ⟨0,0,1,0,0,10,1,0⟩,
  ⟨0,0,1,0,0,10,1,1⟩,
  ⟨3,0,1,0,0,14,1,0⟩,
  ⟨3,0,1,0,0,14,1,1⟩,
  ⟨0,1,0,0,1,15,1,0⟩,
  ⟨0,1,0,0,1,15,1,1⟩,
  ⟨3,1,1,0,1,16,1,0⟩,
  ⟨3,1,1,0,1,16,1,1⟩,
  ⟨0,0,1,1,0,6,0,0⟩,
  ⟨0,0,1,1,0,6,0,1⟩,
  ⟨3,0,0,1,1,7,0,0⟩,
  ⟨3,0,0,1,1,7,0,1⟩,
  ⟨0,0,1,1,0,15,1,0⟩,
  ⟨0,0,1,1,0,15,1,1⟩,
  ⟨3,0,0,1,1,16,1,0⟩,
  ⟨3,0,0,1,1,16,1,1⟩,
  ⟨1,0,1,0,0,14,1,0⟩,
  ⟨1,0,1,0,0,14,1,1⟩,
  ⟨1,1,1,0,1,16,1,0⟩,
  ⟨1,1,1,0,1,16,1,1⟩,
  ⟨2,1,0,0,0,18,1,0⟩,
  ⟨2,1,0,0,0,18,1,1⟩,
  ⟨3,0,1,0,1,9,1,0⟩,
  ⟨0,1,0,0,0,1,0,0⟩,
  ⟨0,1,0,0,0,1,0,1⟩,
  ⟨3,1,1,0,0,2,0,0⟩,
  ⟨3,1,1,0,0,2,0,1⟩,
  ⟨0,1,0,0,0,10,1,0⟩,
  ⟨0,1,0,0,0,10,1,1⟩,
  ⟨3,1,1,0,0,11,1,0⟩,
  ⟨3,1,1,0,0,11,1,1⟩,
  ⟨0,1,1,1,1,8,0,0⟩,
  ⟨0,1,1,1,1,8,0,1⟩,
  ⟨0,1,1,1,1,17,1,0⟩,
  ⟨0,1,1,1,1,17,1,1⟩,
  ⟨0,0,0,1,1,3,0,0⟩,
  ⟨0,0,0,1,1,3,0,1⟩,
  ⟨3,0,1,1,1,4,0,0⟩,
  ⟨3,0,1,1,1,4,0,1⟩,
  ⟨0,0,0,1,1,12,1,0⟩,
  ⟨0,0,0,1,1,12,1,1⟩,
  ⟨3,0,1,1,1,13,1,0⟩,
  ⟨3,0,1,1,1,13,1,1⟩,
  ⟨1,0,1,0,1,9,1,0⟩,
  ⟨1,1,1,0,0,2,0,0⟩,
  ⟨1,1,1,0,0,2,0,1⟩,
  ⟨2,1,0,0,1,3,0,0⟩,
  ⟨2,1,0,0,1,3,0,1⟩,
  ⟨1,1,1,0,0,11,1,0⟩,
  ⟨1,1,1,0,0,11,1,1⟩,
  ⟨2,1,0,0,1,12,1,0⟩,
  ⟨2,1,0,0,1,12,1,1⟩,
  ⟨0,1,0,1,0,6,0,0⟩,
  ⟨0,1,0,1,0,6,0,1⟩,
  ⟨3,1,1,1,0,7,0,0⟩,
  ⟨3,1,1,1,0,7,0,1⟩,
  ⟨0,1,1,0,1,3,0,0⟩,
  ⟨0,1,1,0,1,3,0,1⟩,
  ⟨0,1,1,0,1,12,1,0⟩,
  ⟨0,1,1,0,1,12,1,1⟩,
  ⟨1,1,1,1,0,7,0,0⟩,
  ⟨1,1,1,1,0,7,0,1⟩,
  ⟨1,1,1,1,0,16,1,0⟩,
  ⟨1,1,1,1,0,16,1,1⟩,
  ⟨2,1,0,1,1,8,0,0⟩,
  ⟨2,1,0,1,1,8,0,1⟩,
  ⟨2,1,1,0,0,6,0,0⟩,
  ⟨2,1,1,0,0,6,0,1⟩,
  ⟨2,1,1,0,0,15,1,0⟩,
  ⟨2,1,1,0,0,15,1,1⟩,
  ⟨2,1,1,0,1,0,0,0⟩,
  ⟨2,1,1,0,1,0,0,1⟩,
  ⟨2,1,1,0,1,9,1,1⟩]

def goodStates : List State := [
  ⟨1,1,0,0,0,14,1,0⟩,
  ⟨1,1,0,0,1,9,1,0⟩,
  ⟨1,0,0,1,0,2,0,0⟩,
  ⟨1,0,0,1,0,2,0,1⟩,
  ⟨2,0,1,1,0,3,0,1⟩,
  ⟨1,1,0,1,1,4,0,0⟩,
  ⟨1,1,0,1,1,4,0,1⟩,
  ⟨2,0,0,0,0,1,0,0⟩,
  ⟨2,0,0,0,0,10,1,0⟩,
  ⟨3,1,0,0,0,14,1,0⟩,
  ⟨1,0,0,1,1,7,0,0⟩,
  ⟨2,0,1,1,1,8,0,0⟩,
  ⟨2,0,1,1,1,8,0,1⟩,
  ⟨1,0,0,1,1,16,1,0⟩,
  ⟨2,0,1,1,1,17,1,1⟩,
  ⟨1,1,0,1,0,9,0,1⟩,
  ⟨3,0,0,0,1,2,0,1⟩,
  ⟨3,1,0,0,1,9,1,0⟩,
  ⟨1,0,1,1,1,4,0,1⟩,
  ⟨3,1,0,1,0,9,0,1⟩,
  ⟨3,0,1,1,0,9,0,1⟩,
  ⟨3,1,0,1,1,4,0,0⟩,
  ⟨3,1,0,1,1,4,0,1⟩,
  ⟨1,0,1,1,0,9,0,1⟩,
  ⟨0,0,1,0,0,10,1,1⟩,
  ⟨3,0,1,0,0,14,1,0⟩,
  ⟨3,0,1,0,0,14,1,1⟩,
  ⟨0,1,0,0,1,15,1,0⟩,
  ⟨3,1,1,0,1,16,1,0⟩,
  ⟨3,1,1,0,1,16,1,1⟩,
  ⟨3,0,0,1,1,7,0,0⟩,
  ⟨3,0,0,1,1,7,0,1⟩,
  ⟨0,0,1,1,0,15,1,0⟩,
  ⟨3,0,0,1,1,16,1,0⟩,
  ⟨3,0,0,1,1,16,1,1⟩,
  ⟨1,0,1,0,0,14,1,0⟩,
  ⟨1,0,1,0,0,14,1,1⟩,
  ⟨3,0,1,0,1,9,1,0⟩,
  ⟨3,1,1,0,0,2,0,1⟩,
  ⟨0,1,0,0,0,10,1,0⟩,
  ⟨3,1,1,0,0,11,1,1⟩,
  ⟨0,1,1,1,1,8,0,1⟩,
  ⟨0,1,1,1,1,17,1,1⟩,
  ⟨0,0,0,1,1,3,0,0⟩,
  ⟨0,0,0,1,1,3,0,1⟩,
  ⟨3,0,1,1,1,4,0,1⟩,
  ⟨0,0,0,1,1,12,1,0⟩,
  ⟨0,0,0,1,1,12,1,1⟩,
  ⟨1,0,1,0,1,9,1,0⟩,
  ⟨1,1,1,0,0,2,0,0⟩,
  ⟨1,1,1,0,0,2,0,1⟩,
  ⟨2,1,0,0,1,3,0,1⟩,
  ⟨1,1,1,0,0,11,1,0⟩,
  ⟨1,1,1,0,0,11,1,1⟩,
  ⟨1,1,1,1,0,16,1,0⟩,
  ⟨2,1,0,1,1,8,0,0⟩,
  ⟨2,1,1,0,0,6,0,0⟩,
  ⟨2,1,1,0,0,6,0,1⟩,
  ⟨2,1,1,0,0,15,1,0⟩,
  ⟨2,1,1,0,0,15,1,1⟩]

abbrev Reach (z : State) : Prop := z∈states
abbrev Good (z : State) : Prop := z∈goodStates

def fourth (z : State) (a : Nat) : Nat :=
  (a+z.low5)%10+(z.previous5+z.high5)%10
def third (z : State) (a j4 : Nat) : Nat :=
  (fourth z a+z.low4)%10+(fourth z a+j4)%10
def routeOutput (z : State) (a j3 j4 : Nat) : Nat :=
  (third z a j4+z.low3)%10+(third z a j4+j3)%10
def next (z : State) (a j3 j4 j5 phase : Nat) : State :=
  ⟨phase,(third z a j4+z.low3)/10,j3,
    (fourth z a+z.low4)/10,j4,a,(a+z.low5)/10,j5⟩

def Cell (z : State) (a j3 j4 j5 out : Nat) : Prop :=
  z.high5=(a+j5)/10 ∧
  z.high4=(fourth z a+j4)/10 ∧
  z.high3=(third z a j4+j3)/10 ∧ routeOutput z a j3 j4=out
instance (z : State) (a j3 j4 j5 out : Nat) :
    Decidable (Cell z a j3 j4 j5 out) :=
  inferInstanceAs (Decidable
    (z.high5=(a+j5)/10 ∧ z.high4=(fourth z a+j4)/10 ∧
      z.high3=(third z a j4+j3)/10 ∧ routeOutput z a j3 j4=out))

private theorem hold_finite : ∀ z∈states, ∀ a : Fin 19,
    ∀ j3 j4 j5 : Fin 2, canHold z.phase →
    Cell z a.val j3.val j4.val j5.val 9 →
    Reach (next z a.val j3.val j4.val j5.val z.phase) ∧
      (Good (next z a.val j3.val j4.val j5.val z.phase) →
        Good z ∧ 0<a.val) := by
  unfold canHold
  decide +kernel

private theorem move_finite : ∀ z∈states, ∀ a : Fin 19,
    ∀ j3 j4 j5 : Fin 2,
    Cell z a.val j3.val j4.val j5.val (tile z.phase) →
    Reach (next z a.val j3.val j4.val j5.val (tick z.phase)) ∧
      (Good (next z a.val j3.val j4.val j5.val (tick z.phase)) →
        Good z ∧ 0<a.val) := by
  decide +kernel

theorem start_reach (b h : Nat) (hb : b=5 ∨ b=14) (hh : h≤1) :
    Reach ⟨1,1,0,0,0,b,(b+1)/10,h⟩ := by
  have hc : h=0 ∨ h=1 := by omega
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide +kernel

theorem start_good (b h : Nat) (hb : b=5 ∨ b=14) (hh : h≤1)
    (hg : Good ⟨1,1,0,0,0,b,(b+1)/10,h⟩) : b=14 ∧ h=0 := by
  have hf : ∀ b∈[5,14], ∀ h∈[0,1],
      Good ⟨1,1,0,0,0,b,(b+1)/10,h⟩ → b=14 ∧ h=0 := by
    decide +kernel
  exact hf b (by simpa using hb) h (by simp; omega) hg

theorem hold (z : State) (a j3 j4 j5 : Nat)
    (hz : Reach z) (ha : a≤18) (h3 : j3≤1) (h4 : j4≤1) (h5 : j5≤1)
    (hs : canHold z.phase) (hc : Cell z a j3 j4 j5 9) :
    Reach (next z a j3 j4 j5 z.phase) ∧
      (Good (next z a j3 j4 j5 z.phase) → Good z ∧ 0<a) :=
  hold_finite z hz ⟨a,by omega⟩ ⟨j3,by omega⟩
    ⟨j4,by omega⟩ ⟨j5,by omega⟩ hs hc

theorem move (z : State) (a j3 j4 j5 : Nat)
    (hz : Reach z) (ha : a≤18) (h3 : j3≤1) (h4 : j4≤1) (h5 : j5≤1)
    (hc : Cell z a j3 j4 j5 (tile z.phase)) :
    Reach (next z a j3 j4 j5 (tick z.phase)) ∧
      (Good (next z a j3 j4 j5 (tick z.phase)) → Good z ∧ 0<a) :=
  move_finite z hz ⟨a,by omega⟩ ⟨j3,by omega⟩
    ⟨j4,by omega⟩ ⟨j5,by omega⟩ hc

def middle4 (z : State) (a : Nat) : Nat :=
  2*((a+(a+z.low5)/10)%10)
def inner4 (z : State) (a : Nat) : Nat :=
  (middle4 z a+(fourth z a+z.low4)/10)/10
def near3 (z : State) (a : Nat) : Nat :=
  third z a (inner4 z a)
def middle3 (z : State) (a : Nat) : Nat :=
  2*((middle4 z a+(fourth z a+z.low4)/10)%10)
def inner3 (z : State) (a : Nat) : Nat :=
  (middle3 z a+(near3 z a+z.low3)/10)/10
def near2 (z : State) (a : Nat) : Nat :=
  (near3 z a+z.low3)%10+(near3 z a+inner3 z a)%10
def middle2 (z : State) (a : Nat) : Nat :=
  2*((middle3 z a+(near3 z a+z.low3)/10)%10)

def Centre (z : State) (a : Nat) : Prop :=
  z.high5=(a+(a+z.low5)/10)/10 ∧
  z.high4=(fourth z a+inner4 z a)/10 ∧
  z.high3=(near3 z a+inner3 z a)/10 ∧
    ((z.phase=1 ∧ near2 z a=14 ∧ middle2 z a=8) ∨
     (z.phase=2 ∧ near2 z a=13 ∧ middle2 z a=18))
instance (z : State) (a : Nat) : Decidable (Centre z a) :=
  inferInstanceAs (Decidable
    (z.high5=(a+(a+z.low5)/10)/10 ∧
      z.high4=(fourth z a+inner4 z a)/10 ∧
      z.high3=(near3 z a+inner3 z a)/10 ∧
      ((z.phase=1 ∧ near2 z a=14 ∧ middle2 z a=8) ∨
       (z.phase=2 ∧ near2 z a=13 ∧ middle2 z a=18))))

private theorem centre_finite : ∀ z∈states, ∀ a : Fin 19,
    Centre z a.val → Good z ∧ 0<a.val := by
  decide +kernel

theorem centre (z : State) (a : Nat) (hz : Reach z) (ha : a≤18)
    (hc : Centre z a) : Good z ∧ 0<a :=
  centre_finite z hz ⟨a,by omega⟩ hc

#print axioms start_reach
#print axioms start_good
#print axioms hold
#print axioms move
#print axioms centre
end X07AdaptiveZeros.ExceptionalFifth

