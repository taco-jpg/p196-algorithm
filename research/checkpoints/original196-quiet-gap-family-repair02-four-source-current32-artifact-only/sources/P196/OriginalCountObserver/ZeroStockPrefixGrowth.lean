import P196.OriginalForwardImage.TransducerLists

/-!
A strict scalar measure for unchanged original prefix paths whose final low
carry is zero. This rules out a repeatable fixed-cap zero-stock construction.
It does not classify nine-stock ancestors or prove literal196 safety.
-/
namespace P196.OriginalCountObserver.ZeroStockPrefixGrowth

open Agent107.FoldedTransducer
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def capValue : List Nat → Nat
  | [] => 0
  | q :: xs => q + 10 * capValue xs

private theorem emit_lower (s : State) (q b : Nat) :
    (q + s.low) % 10 ≤ emit s q b := by
  unfold emit
  split <;> omega

private theorem path_value_le {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    capValue xs + s.low ≤ capValue ys + 10 ^ xs.length * t.low := by
  induction hp with
  | nil s => simp [capValue]
  | @cons s t u q xs ys he _ht ih =>
    have hlo := congrArg State.low he.2.2.2.2
    change t.low = (q + s.low) / 10 at hlo
    have hd := Nat.mod_add_div (q + s.low) 10
    calc
      capValue (q :: xs) + s.low =
          (q + s.low) % 10 + 10 * (capValue xs + t.low) := by
        simp only [capValue]
        omega
      _ ≤ emit s q t.high +
          10 * (capValue ys + 10 ^ xs.length * u.low) :=
        Nat.add_le_add (emit_lower s q t.high) (Nat.mul_le_mul_left 10 ih)
      _ = capValue (emit s q t.high :: ys) +
          10 ^ (q :: xs).length * u.low := by
        simp [capValue, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
          Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc]

private theorem initial_emit_positive (b q : Nat) (t : State)
    (he : Transition (initial b) q t) :
    q % 10 + 1 ≤ emit (initial b) q t.high := by
  have hq : 0 < q := he.2.1 rfl
  by_cases hb : b = 0
  · have hh : (q + t.high) / 10 = 0 := by
      simpa only [initial, hb] using he.2.2.2.1
    have hd := Nat.mod_add_div (q + t.high) 10
    simp only [emit, initial, hb, if_pos, Nat.add_zero]
    omega
  · simp [emit, initial, hb]

private theorem path_value_strict_from_initial
    {s t : State} {xs ys : List Nat} (hp : PairPath s xs ys t) :
    ∀ b, s = initial b → xs ≠ [] →
      capValue xs + 1 ≤ capValue ys + 10 ^ xs.length * t.low := by
  induction hp with
  | nil s =>
    intro _b _hs hn
    exact False.elim (hn rfl)
  | @cons s t u q xs ys he ht _ih =>
    intro b hs _hn
    subst s
    have hlo := congrArg State.low he.2.2.2.2
    change t.low = (q + 0) / 10 at hlo
    simp only [Nat.add_zero] at hlo
    have hd := Nat.mod_add_div q 10
    have htval := path_value_le ht
    calc
      capValue (q :: xs) + 1 =
          q % 10 + 1 + 10 * (capValue xs + t.low) := by
        simp only [capValue]
        omega
      _ ≤ emit (initial b) q t.high +
          10 * (capValue ys + 10 ^ xs.length * u.low) :=
        Nat.add_le_add (initial_emit_positive b q t he)
          (Nat.mul_le_mul_left 10 htval)
      _ = capValue (emit (initial b) q t.high :: ys) +
          10 ^ (q :: xs).length * u.low := by
        simp [capValue, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
          Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc]

theorem zero_ended_original_prefix_strict (b : Nat)
    (xs ys : List Nat) (t : State)
    (hp : PairPath (initial b) xs ys t) (hne : xs ≠ []) (hz : t.low = 0) :
    capValue xs < capValue ys := by
  have h := path_value_strict_from_initial hp b rfl hne
  rw [hz, Nat.mul_zero, Nat.add_zero] at h
  omega

theorem zero_ended_original_chain_growth
    (N : Nat) (caps : Nat → List Nat)
    (hpaths : ∀ i, i < N →
      ∃ b t, PairPath (initial b) (caps i) (caps (i+1)) t ∧
        caps i ≠ [] ∧ t.low = 0) :
    capValue (caps 0) + N ≤ capValue (caps N) := by
  have h : ∀ i, i ≤ N →
      capValue (caps 0) + i ≤ capValue (caps i) := by
    intro i
    induction i with
    | zero => intro _hi; omega
    | succ i ih =>
      intro hi
      have hiN : i < N := by omega
      obtain ⟨b,t,hp,hne,hz⟩ := hpaths i hiN
      have hs := zero_ended_original_prefix_strict b (caps i) (caps (i+1))
        t hp hne hz
      have hpast := ih (by omega)
      omega
  exact h N (Nat.le_refl N)

theorem no_zero_ended_original_cap_cycle
    (N : Nat) (caps : Nat → List Nat) (hN : 0 < N)
    (hpaths : ∀ i, i < N →
      ∃ b t, PairPath (initial b) (caps i) (caps (i+1)) t ∧
        caps i ≠ [] ∧ t.low = 0)
    (hreturn : caps N = caps 0) : False := by
  have h := zero_ended_original_chain_growth N caps hpaths
  rw [hreturn] at h
  omega

#print axioms zero_ended_original_prefix_strict
#print axioms zero_ended_original_chain_growth
#print axioms no_zero_ended_original_cap_cycle

end P196.OriginalCountObserver.ZeroStockPrefixGrowth
