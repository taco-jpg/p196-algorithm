import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenOneU26OneQ28TwoScalar30
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

def nextP29 (x y a : Nat) : Nat :=
  (x + 1) % 10 + (10 + (x + (y + a) / 10) / 10) % 10

def nextP30 (x y a : Nat) : Nat :=
  (y + (x + 1) / 10) % 10 + (x + (y + a) / 10) % 10

def nextU29 (x y a b : Nat) : Nat :=
  nextP29 x y a % 10 + ((nextP29 x y a + b) / 10) % 10

def nextU30 (x y a b : Nat) : Nat :=
  (nextP30 x y a + nextP29 x y a / 10) % 10 + (nextP29 x y a + b) % 10

theorem finite_AP30_port : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (nextP30 x.val y.val a.val + c.val) / 10 →
    ((nextU29 x.val y.val a.val b.val = 1 ∨ nextU29 x.val y.val a.val b.val = 2) →
      nextU30 x.val y.val a.val b.val ≤ 12) ∧
    ((nextU29 x.val y.val a.val b.val = 3 ∨ nextU29 x.val y.val a.val b.val = 4) →
      3 ≤ nextU30 x.val y.val a.val b.val) := by
  decide

theorem same_ancestor_ten_next_port (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (nextP30 x y a + c) / 10)
    (hu : u = nextU29 x y a b) (hv : v = nextU30 x y a b) :
    ((u = 1 ∨ u = 2) → v ≤ 12) ∧ ((u = 3 ∨ u = 4) → 3 ≤ v) := by
  have h := finite_AP30_port ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ he
  simpa only [← hu,← hv] using h

theorem three_zero_back_small (u t r a b c : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 0) (hr : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10) : u ≤ 2 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  have h2 : t < 10 := by omega
  have h3 : t + b < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  rw [Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3] at er
  omega

theorem three_one_back_nines (u t r a b c : Nat)
    (hu12 : u ≤ 12) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 1) (hr : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
  have huCases : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases huCases with h | h | h | h <;> rcases haCases with hA | hA <;>
    subst u a <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;> omega

#print axioms finite_AP30_port
#print axioms same_ancestor_ten_next_port
#print axioms three_zero_back_small
#print axioms three_one_back_nines
end P196.Research.SeventeenOneU26OneQ28TwoScalar30
