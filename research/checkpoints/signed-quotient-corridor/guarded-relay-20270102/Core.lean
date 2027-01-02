import Lean

namespace GuardedQuotientRelay

def constantCarryDigits (raw : Int) : Nat → Int → List Int
  | 0, _ => []
  | n+1, c => (raw+c)%10 :: constantCarryDigits raw n ((raw+c)/10)

theorem fixedCarryRun (raw c : Int) (n : Nat)
    (h : (raw+c)/10 = c) :
    constantCarryDigits raw n c = List.replicate n ((raw+c)%10) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constantCarryDigits, h, ih, List.replicate]

theorem affineNonnegative (a b : Int) (R r : Nat)
    (ha : 0 ≤ a) (hb : 0 ≤ a*(R : Int)+b) (hr : R ≤ r) :
    0 ≤ a*(r : Int)+b := by
  have hd : 0 ≤ (r : Int)-(R : Int) := by omega
  have hh := Int.mul_nonneg ha hd
  rw [Int.mul_sub] at hh
  omega

theorem incomingPeelSurvives {V : Type} (edge : V → V → Prop)
    (alive : Nat → V → Prop) (p : Nat → V) (n : Nat)
    (h0 : ∀ t, t ≤ n → alive 0 (p t))
    (hp : ∀ t, t < n → edge (p t) (p (t+1)))
    (hkeep : ∀ j v w, alive j v → alive j w → edge v w → alive (j+1) w) :
    ∀ j t, j ≤ t → t ≤ n → alive j (p t) := by
  intro j
  induction j with
  | zero =>
    intro t _ ht
    exact h0 t ht
  | succ j ih =>
    intro t hj ht
    have he := hp (t-1) (by omega)
    have hidx : t-1+1=t := by omega
    rw [hidx] at he
    exact hkeep j (p (t-1)) (p t)
      (ih (t-1) (by omega) (by omega))
      (ih t (by omega) ht) he

theorem outgoingPeelSurvives {V : Type} (edge : V → V → Prop)
    (alive : Nat → V → Prop) (p : Nat → V) (n : Nat)
    (h0 : ∀ t, t ≤ n → alive 0 (p t))
    (hp : ∀ t, t < n → edge (p t) (p (t+1)))
    (hkeep : ∀ j v w, alive j v → alive j w → edge v w → alive (j+1) v) :
    ∀ j t, t+j ≤ n → alive j (p t) := by
  intro j
  induction j with
  | zero =>
    intro t ht
    exact h0 t (by omega)
  | succ j ih =>
    intro t ht
    exact hkeep j (p t) (p (t+1))
      (ih t (by omega)) (ih (t+1) (by omega)) (hp t (by omega))

theorem windowBudget (n : Nat) (h : 260 ≤ n) :
    36 ≤ n-(1+11+31+47+134) := by omega

end GuardedQuotientRelay
