import P196.Foundations.LychrelDigitSums
namespace Fusion196.ScalarRayDigits
open DecimalDigits

def glue (a b : Nat → Nat) (p m r i : Nat) : Nat :=
  if i < p then b i else if i < p+m then r else a (i-(p+m))

theorem value_split (d : Nat → Nat) (m n : Nat) :
    value d (m+n) = value d m + 10^m * value (fun i => d (m+i)) n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have e : m + (n+1) = m+n+1 := by omega
    rw [e]
    change value d (m+n) + d (m+n) * 10^(m+n) =
      value d m + 10^m * (value (fun i => d (m+i)) n + d (m+n)*10^n)
    rw [ih, Nat.pow_add]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]

theorem geom (r m : Nat) : 9 * value (fun _ => r) m + r = r * 10^m := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    change 9*(value (fun _ => r) m + r*10^m)+r = r*10^(m+1)
    rw [Nat.pow_succ, ← Nat.mul_assoc r (10^m) 10]
    omega

theorem glue_value (a b : Nat → Nat) (k p m r : Nat) :
    value (glue a b p m r) (p+m+k) =
      value b p + 10^p * (value (fun _ => r) m + 10^m * value a k) := by
  rw [value_split _ (p+m) k, value_split _ p m]
  have hB : value (glue a b p m r) p = value b p := by
    apply value_congr
    intro i hi
    simp [glue,hi]
  have hM : value (fun i => glue a b p m r (p+i)) m = value (fun _ => r) m := by
    apply value_congr
    intro i hi
    have e0 : ¬ p+i < p := by omega
    have e1 : p+i < p+m := by omega
    simp [glue,e0,e1]
  have hA : value (fun i => glue a b p m r (p+m+i)) k = value a k := by
    apply value_congr
    intro i hi
    have e0 : ¬ p+m+i < p := by omega
    have e1 : ¬ p+m+i < p+m := by omega
    have e2 : p+m+i-(p+m)=i := by omega
    simp [glue,e0,e1,e2]
  rw [hB,hM,hA,Nat.pow_add]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]

theorem glue_reflected (a b : Nat → Nat) (k p m r i : Nat) (hi:i<p+m+k) :
    reflected (glue a b p m r) (p+m+k) i =
      glue (reflected b p) (reflected a k) k m r i := by
  unfold reflected glue
  by_cases h0:i<k
  · have e0:¬ p+m+k-1-i<p:=by omega
    have e1:¬ p+m+k-1-i<p+m:=by omega
    have e2:p+m+k-1-i-(p+m)=k-1-i:=by omega
    simp [h0,e0,e1,e2]
  · by_cases h1:i<k+m
    · have e0:¬ p+m+k-1-i<p:=by omega
      have e1:p+m+k-1-i<p+m:=by omega
      simp [h0,h1,e0,e1]
    · have e0:p+m+k-1-i<p:=by omega
      have e1:p+m+k-1-i=p-1-(i-(k+m)):=by omega
      simp only [if_neg h0, if_neg h1, if_pos e0]
      rw [e1]

theorem affine_value (a b : Nat → Nat) (k p m r : Nat) :
    9 * value (glue a b p m r) (p+m+k) + r*10^p =
      (9*value a k+r)*10^(p+m)+9*value b p := by
  rw [glue_value,Nat.pow_add]
  have h:=geom r m
  calc
    _ = (9*value a k)*10^p*10^m + (9*value (fun _=>r) m+r)*10^p +9*value b p := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]
    _ = _ := by rw[h]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]

theorem glue_reverse (a b : Nat → Nat) (k p m r : Nat)
    (hk:0<k) (ha:∀i,i<k→a i≤9) (hb:∀i,i<p→b i≤9) (hr:r≤9)
    (hlead:0<a (k-1)) :
    Lychrel196.reverse10 (value (glue a b p m r) (p+m+k)) =
      value (glue (reflected b p) (reflected a k) k m r) (k+m+p) := by
  have hd : ∀i,i<p+m+k→glue a b p m r i≤9 := by
    intro i hi
    unfold glue
    split
    · exact hb i (by assumption)
    split
    · exact hr
    · apply ha
      omega
  have hl : 0 < glue a b p m r (p+m+k-1) := by
    have e0:¬ p+m+k-1<p:=by omega
    have e1:¬ p+m+k-1<p+m:=by omega
    have e2:p+m+k-1-(p+m)=k-1:=by omega
    simpa [glue,e0,e1,e2] using hlead
  rw [reverse10_value _ _ hd (Or.inr hl)]
  have he:p+m+k=k+m+p:=by omega
  calc
    _ = value (glue (reflected b p) (reflected a k) k m r) (p+m+k) := by
      apply value_congr
      intro i hi
      exact glue_reflected a b k p m r i hi
    _ = _ := by rw [he]

end Fusion196.ScalarRayDigits
