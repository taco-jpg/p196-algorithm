import Letter18SchemaObstruction

/-!
Every nonempty closed transducer walk reading only 18 is stationary and
emits only 18, provided its initial low carry is at most one.  In particular,
replacing a single-state pump by an arbitrary finite pump period does not
permit a constant 18 block to change into another repeated output block.
-/
namespace Fusion196.Loops.Letter18Cycles
open Agent107.FoldedTransducer
open Fusion196.Loops.Letter18Obstruction
set_option autoImplicit false
set_option Elab.async false

def Shape (s : State) : Prop :=
  s.low = 1 ∧ s.started = true ∧
  s.delay = if s.overflow = 0 then -1 else Int.ofNat ((18 + s.high) % 10)

def Stable (s : State) : Prop := Shape s ∧ s.high = 1

theorem step_shape (s t : State) (hl : s.low ≤ 1) (h : Transition s 18 t) :
    Shape t := by
  have hlow := congrArg State.low h.2.2.2.2
  have hflag := congrArg State.overflow h.2.2.2.2
  have hdelay := congrArg State.delay h.2.2.2.2
  have hstart := congrArg State.started h.2.2.2.2
  simp only [nextState] at hlow hflag hdelay hstart
  exact ⟨by omega, hstart, by simpa only [hflag] using hdelay⟩

theorem walk_shape (s t : State) (n : Nat) (ys ks : List Nat)
    (hs : Shape s) (hw : walk s t (List.replicate n 18) ys ks = true) : Shape t := by
  induction n generalizing s ys ks with
  | zero =>
    cases ys <;> cases ks <;> simp [walk] at hw
    subst t
    exact hs
  | succ n ih =>
    rw [List.replicate_succ] at hw
    cases ys with
    | nil => cases ks <;> simp [walk] at hw
    | cons y ys =>
      cases ks with
      | nil => simp [walk] at hw
      | cons k ks =>
        simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ih (nextState s 18 k) ys ks
          (step_shape s _ (by have := hs.1; omega) hw.1.1) hw.2

theorem positive_walk_shape (s t : State) (n : Nat) (ys ks : List Nat)
    (hl : s.low ≤ 1) (hw : walk s t (List.replicate (n+1) 18) ys ks = true) :
    Shape t := by
  rw [List.replicate_succ] at hw
  cases ys with
  | nil => cases ks <;> simp [walk] at hw
  | cons y ys =>
    cases ks with
    | nil => simp [walk] at hw
    | cons k ks =>
      simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact walk_shape _ _ n ys ks (step_shape s _ hl hw.1.1) hw.2

theorem first_high (s t : State) (xs ys ks : List Nat)
    (hw : walk s t (18 :: xs) ys ks = true) : s.high = 1 := by
  cases ys with
  | nil => cases ks <;> simp [walk] at hw
  | cons y ys =>
    cases ks with
    | nil => simp [walk] at hw
    | cons k ks =>
      simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hk := hw.1.1.2.2.1
      have hc := hw.1.1.2.2.2.1
      simp only [nextState] at hk hc
      omega

theorem high_backwards (s t : State) (n : Nat) (ys ks : List Nat)
    (ht : t.high = 1) (hw : walk s t (List.replicate n 18) ys ks = true) :
    s.high = 1 := by
  cases n with
  | zero =>
    cases ys <;> cases ks <;> simp [walk] at hw
    subst t
    exact ht
  | succ n => exact first_high s t _ ys ks hw

theorem stable_fixed (s : State) (hs : Stable s) : nextState s 18 1 = s := by
  cases s with
  | mk g l h d b =>
    simp only [Stable, Shape] at hs
    obtain ⟨⟨rfl, rfl, hd⟩, rfl⟩ := hs
    subst d
    simp [nextState]

theorem stable_walk (s t : State) (n : Nat) (ys ks : List Nat)
    (hs : Stable s) (ht : t.high = 1)
    (hw : walk s t (List.replicate n 18) ys ks = true) :
    ys = List.replicate n 18 ∧ ks = List.replicate n 1 ∧ t = s := by
  induction n generalizing ys ks with
  | zero =>
    cases ys <;> cases ks <;> simp [walk] at hw
    exact ⟨rfl, rfl, hw.symm⟩
  | succ n ih =>
    rw [List.replicate_succ] at hw
    cases ys with
    | nil => cases ks <;> simp [walk] at hw
    | cons y ys =>
      cases ks with
      | nil => simp [walk] at hw
      | cons k ks =>
        simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
        have hk := high_backwards (nextState s 18 k) t n ys ks ht hw.2
        change k = 1 at hk
        subst k
        have hn := stable_fixed s hs
        rw [hn] at hw
        have hemit : emit s 18 1 = 18 := by
          simpa only [hs.2] using
            (loop18_emits18 s (by have := hs.1.1; omega) hw.1.1)
        have hy : y = 18 := hw.1.2.symm.trans hemit
        obtain ⟨hy', hk', he⟩ := ih ys ks hw.2
        exact ⟨by rw [hy, hy', List.replicate_succ],
          by rw [hk', List.replicate_succ], he⟩

/-- A nonempty all-18 closed walk has a fixed carry state, all-18 output,
    and every selected inward carry equal to one. -/
theorem closed_walk (s : State) (n : Nat) (ys ks : List Nat)
    (hl : s.low ≤ 1) (hw : walk s s (List.replicate (n+1) 18) ys ks = true) :
    Stable s ∧ ys = List.replicate (n+1) 18 ∧ ks = List.replicate (n+1) 1 := by
  have hs : Stable s :=
    ⟨positive_walk_shape s s n ys ks hl hw, first_high s s _ ys ks hw⟩
  have ho := stable_walk s s (n+1) ys ks hs hs.2 hw
  exact ⟨hs, ho.1, ho.2.1⟩

/-- The initial-prefix walk supplies the physical low-carry bound; no
    separate assumption that arbitrary raw states are reachable is used. -/
theorem reachable_closed_walk (flag : Nat) (s : State)
    (pre out carries : List Nat) (n : Nat) (ys ks : List Nat)
    (hp : walk (initial flag) s pre out carries = true)
    (hw : walk s s (List.replicate (n+1) 18) ys ks = true) :
    Stable s ∧ ys = List.replicate (n+1) 18 ∧ ks = List.replicate (n+1) 1 := by
  exact closed_walk s n ys ks
    (walk_low_le_one (initial flag) s pre out carries (by simp [initial]) hp) hw

#print axioms closed_walk
#print axioms reachable_closed_walk
end Fusion196.Loops.Letter18Cycles
