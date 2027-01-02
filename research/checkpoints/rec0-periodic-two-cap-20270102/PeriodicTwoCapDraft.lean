import Mathlib

namespace Rec0PeriodicTwoCapDraft

-- A monotone map of the two physical carry states stabilizes in one application.
theorem carry_fixed (f : Nat → Nat)
    (hb : ∀ x : Nat, x ≤ 1 → f x ≤ 1)
    (hm : Monotone f) (x : Nat) (hx : x ≤ 1) :
    f (f x) = f x := by
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h01 := hm (show (0 : Nat) ≤ 1 by omega)
  have hx' : x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl
  · by_cases h : f 0 = 0
    · rw [h]
    · have h' : f 0 = 1 := by omega
      have h'' : f 1 = 1 := by omega
      simp only [h', h'']
  · by_cases h : f 1 = 1
    · rw [h]
    · have h' : f 1 = 0 := by omega
      have h'' : f 0 = 0 := by omega
      simp only [h', h'']

-- Repeat a whole tile carry map (not the decimal number).
def carryIter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f (carryIter f n x)

theorem carryIter_stable (f : Nat → Nat)
    (hb : ∀ x : Nat, x ≤ 1 → f x ≤ 1)
    (hm : Monotone f) (x : Nat) (hx : x ≤ 1) (n : Nat) :
    carryIter f (n+1) x = f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (carryIter f (n+1) x) = f x
    rw [ih]
    exact carry_fixed f hb hm x hx

-- Abstract block induction; the original physical step and safety adapters
-- are separate obligations, not proved by this theorem.
theorem affine_block {S : Type} (encode : Nat → Nat → S)
    (safe : S → Prop) (step : S → S)
    (n0 q0 d e : Nat)
    (advance : ∀ n q, n0 ≤ n → q0 ≤ q →
      step (encode n q) = encode (n+d) (q+e))
    (safe0 : ∀ n q, n0 ≤ n → q0 ≤ q → safe (encode n q)) :
    ∀ k : Nat, ∃ n q, n0 ≤ n ∧ q0 ≤ q ∧
      (step^[k]) (encode n0 q0) = encode n q ∧ safe (encode n q) := by
  intro k
  induction k with
  | zero =>
    exact ⟨n0, q0, le_rfl, le_rfl, rfl, safe0 n0 q0 le_rfl le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨n,q,hn,hq,he,hs⟩
    have hn' : n0 ≤ n+d := by omega
    have hq' : q0 ≤ q+e := by omega
    refine ⟨n+d,q+e,hn',hq',?_,safe0 _ _ hn' hq'⟩
    rw [Function.iterate_succ_apply', he, advance n q hn hq]

end Rec0PeriodicTwoCapDraft
