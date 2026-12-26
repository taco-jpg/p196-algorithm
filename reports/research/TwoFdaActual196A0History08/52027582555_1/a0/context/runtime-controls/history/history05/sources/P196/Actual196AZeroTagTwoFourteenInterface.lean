import Std

/-!
Finite coupled-row certificates for the remaining tag-two gap four.
Every row retains both carry directions and the preceding coefficient
on a growing row. The physical actual-orbit lift is separate.
Pending strict Lean compilation and axiom verification.
-/

namespace Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Cell where
  prev : Nat
  low : Nat
  high : Nat
  deriving DecidableEq

structure Spec where
  grow : Nat
  «prefix» : List Nat
  deriving DecidableEq

def PrefixOK (r : Spec) (i a : Nat) : Prop :=
  match r.prefix[i]? with
  | none => True
  | some b => a = b

instance (r : Spec) (i a : Nat) : Decidable (PrefixOK r i a) := by
  unfold PrefixOK
  split <;> infer_instance

def Guard (r : Spec) (i : Nat) (s : Cell) (a b : Nat) : Prop :=
  PrefixOK r i a ∧
    s.high = ((if r.grow = 1 then s.prev else a) + b) / 10 ∧
    (r.grow = 0 ∨ b = a / 10 ∨ b = (a + 1) / 10) ∧
    (a + s.low) % 10 +
      ((if r.grow = 1 then s.prev else a) + b) % 10 ≤ 18

instance (r : Spec) (i : Nat) (s : Cell) (a b : Nat) :
    Decidable (Guard r i s a b) := by
  unfold Guard
  infer_instance

def stepCell (r : Spec) (i : Nat) (s : Cell) (a b : Nat) :
    Option (Nat × Cell) :=
  if Guard r i s a b then
    some ((a + s.low) % 10 +
      ((if r.grow = 1 then s.prev else a) + b) % 10,
      ⟨if r.grow = 1 then a else 0,(a + s.low) / 10,b⟩)
  else none

def follow : List Spec → List Cell → Nat → Nat → List (Nat × List Cell)
  | [], [], _, a => [(a,[])]
  | r :: rs, s :: ss, i, a =>
      [0,1].flatMap fun b =>
        match stepCell r i s a b with
        | none => []
        | some (y,s') =>
            (follow rs ss i y).map fun z => (z.1,s' :: z.2)
  | _, _, _, _ => []

def Next (rs : List Spec) (i wanted : Nat) (s t : List Cell) : Prop :=
  ∃ a : Fin 19, (wanted,t) ∈ follow rs s i a.val

def Certificate (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) : Prop :=
  ∀ a : Fin 19, ∀ z ∈ follow rs s i a.val,
    z.1 = wanted → z.2 ∈ next

theorem follow_cons (r : Spec) (rs : List Spec) (s : Cell) (ss : List Cell)
    (i a b y wanted : Nat) (s' : Cell) (tail : List Cell)
    (hb : b ∈ [0,1]) (hstep : stepCell r i s a b = some (y,s'))
    (htail : (wanted,tail) ∈ follow rs ss i y) :
    (wanted,s' :: tail) ∈ follow (r :: rs) (s :: ss) i a := by
  rw [follow]
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  rw [hstep]
  exact List.mem_map.mpr ⟨(wanted,tail),htail,rfl⟩

theorem certificate_mem (rs : List Spec) (i wanted : Nat)
    (s t : List Cell) (next : List (List Cell))
    (hc : Certificate rs i wanted s next) (hn : Next rs i wanted s t) :
    t ∈ next := by
  obtain ⟨a,ha⟩ := hn
  exact hc a (wanted,t) ha rfl

#print axioms follow_cons
#print axioms certificate_mem

end Actual196AZeroTagTwoFourteenClock
