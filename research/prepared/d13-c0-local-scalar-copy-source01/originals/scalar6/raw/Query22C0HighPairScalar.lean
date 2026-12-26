import Lean

/-! Necessary scalar continuation for four high C0 pairs. -/
namespace UniformSixRelaxationProbe.Query22C0HighPairScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem second_remainder (n : Nat) (lo : 10≤n) (hi : n≤19) :
    n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  simpa only [Nat.mul_one] using split

/-- The zero high carry at row13 leaves two necessary successor cases. -/
theorem post_zero (p b q k t : Nat) (hb : b≤1) (hk : k≤1)
    (small : p+b≤9) (hq : q≤18) (lower : 10≤q+k)
    (step : q=(p+b)%10+p%10) (last : t=q%10)
    (later : t=4 ∨ t=9) :
    (p=4 ∧ b=1 ∧ q=9 ∧ k=1 ∧ t=9) ∨
    (p=7 ∧ b=0 ∧ q=14 ∧ t=4) := by
  have qr : q=9 ∨ q=14 := by
    rcases later with ht | ht <;> omega
  have rem_sum : (p+b)%10=p+b := Nat.mod_eq_of_lt (by omega)
  have rem_p : p%10=p := Nat.mod_eq_of_lt (by omega)
  rw [rem_sum,rem_p] at step
  rcases qr with h | h <;> omega

/-- The one high carry at row13 retains its exceptional p=9 case. -/
theorem post_one (p b q k t : Nat) (hb : b≤1) (hk : k≤1)
    (small : p+b≤9) (hq : q≤18) (lower : 10≤q+k)
    (step : q=(p+b)%10+(p+1)%10) (last : t=q%10)
    (later : t=4 ∨ t=9) :
    (p=4 ∧ b=0 ∧ q=9 ∧ k=1 ∧ t=9) ∨
    (p=6 ∧ b=1 ∧ q=14 ∧ t=4) ∨
    (p=9 ∧ b=0 ∧ q=9 ∧ k=1 ∧ t=9) := by
  have qr : q=9 ∨ q=14 := by
    rcases later with ht | ht <;> omega
  have rem_sum : (p+b)%10=p+b := Nat.mod_eq_of_lt (by omega)
  by_cases edge : p=9
  · have bzero : b=0 := by omega
    have qnine : q=9 := by
      rw [edge,bzero] at step
      omega
    exact Or.inr (Or.inr ⟨edge,bzero,qnine,by omega,by omega⟩)
  · have rem_next : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
    rw [rem_sum,rem_next] at step
    rcases qr with h | h <;> omega

/-- High pair (5,0) has a unique row11--13 boundary. -/
theorem high_five (x l n s k p : Nat)
    (hx : x≤10) (hl : l≤1) (hs : s≤1) (hk : k≤1)
    (lo : 10≤x+l) (hi : x+l≤19)
    (odd : n=(x+l)%10+x%10) (low : k=(n+s)/10)
    (step : p=(3+k)%10+n%10) (later : p=4 ∨ p=7) :
    x=10 ∧ l=1 ∧ n=1 ∧ k=0 ∧ p=4 := by
  obtain ⟨klo,khi⟩ := decimal_band (n+s) k low
  have rem_k : (3+k)%10=3+k := Nat.mod_eq_of_lt (by omega)
  rw [rem_k] at step
  have cases : (x=9 ∧ l=1) ∨ (x=10 ∧ l=0) ∨ (x=10 ∧ l=1) := by omega
  rcases cases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have hn : n=9 := by rw [h1,h2] at odd; omega
    rcases later with h | h <;> omega
  · have hn : n=0 := by rw [h1,h2] at odd; omega
    rcases later with h | h <;> omega
  · have hn : n=1 := by rw [h1,h2] at odd; omega
    exact ⟨h1,h2,hn,by omega,by omega⟩

/-- High pair (6,1) has a unique row11--13 boundary. -/
theorem high_six (x l n s k p : Nat)
    (hx : 3≤x) (hl : l≤1) (hs : s≤1) (hk : k≤1)
    (hn : n≤18) (small : x+l≤9)
    (odd : n=(x+l)%10+x%10) (low : k=(n+s)/10)
    (step : p=(8+k)%10+n%10) (later : p≤9) :
    x=5 ∧ l=0 ∧ n=10 ∧ k=1 ∧ p=9 := by
  have rem_sum : (x+l)%10=x+l := Nat.mod_eq_of_lt (by omega)
  have rem_x : x%10=x := Nat.mod_eq_of_lt (by omega)
  rw [rem_sum,rem_x] at odd
  obtain ⟨klo,khi⟩ := decimal_band (n+s) k low
  have rem_k : (8+k)%10=8+k := Nat.mod_eq_of_lt (by omega)
  rw [rem_k] at step
  have nlarge : 10≤n := by
    by_cases nsmall : n<10
    · have rem_n : n%10=n := Nat.mod_eq_of_lt nsmall
      rw [rem_n] at step
      omega
    · omega
  have kone : k=1 := by omega
  have rem_n : n%10+10=n := second_remainder n nlarge (by omega)
  exact ⟨by omega,by omega,by omega,kone,by omega⟩

/-- High pair (7,1) retains two correlated successor cases. -/
theorem high_seven (x l n s k p : Nat)
    (hx : 5≤x) (hl : l≤1) (hs : s≤1) (hk : k≤1)
    (hn : n≤18) (small : x+l≤9)
    (odd : n=(x+l)%10+x%10) (low : k=(n+s)/10)
    (step : p=(12+k)%10+(n+1)%10) (later : p=4 ∨ p=7) :
    (x=5 ∧ l=0 ∧ n=10 ∧ k=1 ∧ p=4) ∨
    (x=6 ∧ l=1 ∧ n=13 ∧ k=1 ∧ p=7) := by
  have rem_sum : (x+l)%10=x+l := Nat.mod_eq_of_lt (by omega)
  have rem_x : x%10=x := Nat.mod_eq_of_lt (by omega)
  rw [rem_sum,rem_x] at odd
  obtain ⟨klo,khi⟩ := decimal_band (n+s) k low
  have nlarge : 10≤n := by omega
  have kone : k=1 := by omega
  have rem_k : (12+k)%10=3 := by omega
  have rem_n : (n+1)%10+10=n+1 := second_remainder (n+1) (by omega) (by omega)
  rw [rem_k] at step
  rcases later with h | h <;> omega

/-- High pair (8,1) retains two correlated successor cases. -/
theorem high_eight (x l n s k p : Nat)
    (hx : x≤18) (hl : l≤1) (hs : s≤1) (hk : k≤1)
    (hn : n≤18) (lo : 10≤x+l) (hi : x+l≤19)
    (odd : n=(x+l)%10+x%10) (low : k=(n+s)/10)
    (step : p=(17+k)%10+(n+1)%10) (later : p=4 ∨ p=6 ∨ p=9) :
    (x=10 ∧ l=1 ∧ n=1 ∧ k=0 ∧ p=9) ∨
    (x=15 ∧ l=0 ∧ n=10 ∧ k=1 ∧ p=9) := by
  obtain ⟨klo,khi⟩ := decimal_band (n+s) k low
  have rem_k : (17+k)%10=7+k := by omega
  rw [rem_k] at step
  have nc : (n=1 ∧ k=0 ∧ p=9) ∨ (n=10 ∧ k=1 ∧ p=9) := by
    by_cases nsmall : n≤8
    · have kzero : k=0 := by omega
      have rem_n : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
      rw [rem_n] at step
      rcases later with h | h | h <;> omega
    · by_cases edge : n=9
      · have rem_n : (n+1)%10=0 := by omega
        rw [rem_n] at step
        rcases later with h | h | h <;> omega
      · have nlarge : 10≤n := by omega
        have kone : k=1 := by omega
        have rem_n : (n+1)%10+10=n+1 :=
          second_remainder (n+1) (by omega) (by omega)
        rcases later with h | h | h <;> omega
  have xlarge : 10≤x := by
    by_cases edge : x=9
    · have lone : l=1 := by omega
      have nnine : n=9 := by rw [edge,lone] at odd; omega
      rcases nc with h | h <;> omega
    · omega
  have rem_sum : (x+l)%10+10=x+l := second_remainder (x+l) lo hi
  have rem_x : x%10+10=x := second_remainder x xlarge (by omega)
  rcases nc with h | h <;> omega

#print axioms UniformSixRelaxationProbe.Query22C0HighPairScalar.post_zero
#print axioms UniformSixRelaxationProbe.Query22C0HighPairScalar.post_one
#print axioms UniformSixRelaxationProbe.Query22C0HighPairScalar.high_five
#print axioms UniformSixRelaxationProbe.Query22C0HighPairScalar.high_six
#print axioms UniformSixRelaxationProbe.Query22C0HighPairScalar.high_seven
#print axioms UniformSixRelaxationProbe.Query22C0HighPairScalar.high_eight
end UniformSixRelaxationProbe.Query22C0HighPairScalar
