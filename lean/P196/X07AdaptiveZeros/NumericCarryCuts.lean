import P196.Agent101DigitSplit.Agent101NumericFibers

/-!
Exact numeric cuts of the existing decimal carry recurrence. These lemmas
transport actual canonical integer data to the same physical carries; no
carry input is chosen independently. They support finite ordinary-orbit
certificates and assert no P196 conclusion.
-/
namespace X07AdaptiveZeros.NumericCarryCuts
open DecimalDigits

set_option autoImplicit false
set_option Elab.async false

theorem value_split (d : Nat → Nat) (k j : Nat) :
    value d (k+j)=value d k+10^k*value (fun i => d (k+i)) j := by
  induction j with
  | zero => simp only [Nat.add_zero,value,Nat.mul_zero,Nat.add_zero]
  | succ j ih =>
      change value d (k+j)+d (k+j)*10^(k+j)=
        value d k+10^k*(value (fun i => d (k+i)) j+d (k+j)*10^j)
      rw [ih,Nat.pow_add,Nat.mul_add]
      ac_rfl

theorem prefix_value_mod (d : Nat → Nat) (L k : Nat)
    (hd : ∀ i, i<L → d i≤9) (hk : k≤L) :
    value d k=value d L % 10^k := by
  have hs := value_split d k (L-k)
  rw [Nat.add_sub_of_le hk] at hs
  rw [hs,Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt
    (Agent101.bounded_value_lt_pow d k (fun i hi => hd i (by omega)))).symm

theorem carry_value_div (q : Nat → Nat) (k : Nat) :
    carry q k=value q k / 10^k := by
  have hp : 0<10^k := Nat.pow_pos (by decide)
  have hb := Agent101.bounded_value_lt_pow (output q) k
    (fun i _ => output_bounded q i)
  have he := congrArg (fun x : Nat => x / 10^k) (value_output q k)
  dsimp only at he
  rw [Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hb,Nat.zero_add] at he
  exact he

theorem canonical_carry_cut (n : Nat) (d : Nat → Nat) (L k : Nat)
    (hc : Canonical n d L) (hk : k≤L) :
    carry (columnSum d L) k=
      (n % 10^k+Lychrel196.reverse10 n % 10^k) / 10^k := by
  rw [carry_value_div]
  change value (fun i => d i+reflected d L i) k / 10^k=_
  rw [value_add,prefix_value_mod d L k hc.2.1 hk]
  have hrbound : ∀ i, i<L → reflected d L i≤9 := by
    intro i hi
    exact hc.2.1 (L-1-i) (by omega)
  rw [prefix_value_mod (reflected d L) L k hrbound hk,hc.2.2.2]
  have hr := reverse10_value d L hc.2.1 (Or.inr hc.2.2.1)
  rw [hc.2.2.2] at hr
  rw [←hr]

theorem canonical_carry_cut_of_step (n n' : Nat) (d : Nat → Nat)
    (L k : Nat) (hc : Canonical n d L) (hk : k≤L)
    (hstep : Lychrel196.step n=n') :
    carry (columnSum d L) k=
      (n % 10^k+(n'-n) % 10^k) / 10^k := by
  have hr : Lychrel196.reverse10 n=n'-n := by
    unfold Lychrel196.step at hstep
    omega
  rw [canonical_carry_cut n d L k hc hk,hr]

#print axioms value_split
#print axioms prefix_value_mod
#print axioms carry_value_div
#print axioms canonical_carry_cut
#print axioms canonical_carry_cut_of_step
end X07AdaptiveZeros.NumericCarryCuts
