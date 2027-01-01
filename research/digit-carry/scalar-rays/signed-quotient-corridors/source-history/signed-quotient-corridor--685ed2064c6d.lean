import Std.Tactic

namespace P196.SignedQuotientCorridor

def T (b : Nat → Int) (m i : Nat) : Int := b i + b (m - i)

def Z (k b : Nat → Int) (m i : Nat) : Int :=
  k (m - 1 - i) - k i - (b (i+1) - b (m-i))

def Skew (d : Nat → Int) (m i : Nat) : Int := d i - d (m - 1 - i)

def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => isum f n + f n

/-- The signed normalization of a reciprocal raw coefficient polynomial,
with a reversed binary multiplication carry correction. -/
def Normalize (q k b d : Nat → Int) (m : Nat) : Prop :=
  ∀ i, i < m → d i = q i - 9 * k i + b i - 10 * b (i+1)

def Reciprocal (q : Nat → Int) (m : Nat) : Prop :=
  ∀ i, i < m → q i = q (m - 1 - i)

theorem skew_local (q k b d : Nat → Int) (m i : Nat)
    (hQ : Reciprocal q m) (hD : Normalize q k b d m) (hi : i < m) :
    Skew d m i = 9 * Z k b m i + T b m i - T b m (i+1) := by
  have hA : m - 1 - i + 1 = m-i := by omega
  have hB : m - (i+1) = m - 1 - i := by omega
  have hd := hD i hi
  have hr := hD (m-1-i) (by omega)
  have hq := hQ i hi
  rw [hA] at hr
  unfold Skew Z T
  rw [hB]
  omega

theorem skew_prefix (q k b d : Nat → Int) (m : Nat)
    (hQ : Reciprocal q m) (hD : Normalize q k b d m) :
    ∀ i, i ≤ m →
    isum (Skew d m) i + T b m i = T b m 0 + 9 * isum (Z k b m) i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [isum]
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have h1 := skew_local q k b d m i hQ hD (by omega)
    simp only [isum]
    omega

theorem T_range (b : Nat → Int) (m i : Nat)
    (hB : ∀ j, j ≤ m → -1 ≤ b j ∧ b j ≤ 1) (hi : i ≤ m) :
    -2 ≤ T b m i ∧ T b m i ≤ 2 := by
  have h0 := hB i hi
  have h1 := hB (m-i) (by omega)
  unfold T
  omega

/-- Exact integer form of the modulo-nine prefix corridor. -/
theorem skew_corridor (q k b d : Nat → Int) (m i : Nat)
    (hQ : Reciprocal q m) (hD : Normalize q k b d m)
    (hB : ∀ j, j ≤ m → -1 ≤ b j ∧ b j ≤ 1)
    (h0 : b 0 = 0) (hi : i ≤ m) :
    ∃ t z : Int, -2 ≤ t ∧ t ≤ 2 ∧
      isum (Skew d m) i = b m - t + 9*z := by
  have hE := skew_prefix q k b d m hQ hD i hi
  refine ⟨T b m i, isum (Z k b m) i,
    (T_range b m i hB hi).1, (T_range b m i hB hi).2, ?_⟩
  have hT : T b m 0 = b m := by simp [T, h0]
  omega

theorem unique_corridor (x y u v : Int)
    (hx : -2 ≤ x ∧ x ≤ 2) (hy : -2 ≤ y ∧ y ≤ 2)
    (h : x + 9*u = y + 9*v) : x = y := by omega

/-- In unchanged virtual width, near-palindromicity is equivalent to
antisymmetry of the signed normalization carries. The digit range makes
a reflected difference divisible by 9 equivalent to equality or 0/9. -/
theorem near_pal_iff (q k b d : Nat → Int) (m : Nat)
    (hQ : Reciprocal q m) (hD : Normalize q k b d m)
    (hB : ∀ j, j ≤ m → -1 ≤ b j ∧ b j ≤ 1)
    (h0 : b 0 = 0) (hm : b m = 0) :
    (∀ i, i < m → ∃ z : Int, Skew d m i = 9*z) ↔
    (∀ i, i ≤ m → T b m i = 0) := by
  constructor
  · intro hN i
    induction i with
    | zero =>
      intro _
      simp [T, h0, hm]
    | succ i ih =>
      intro hi
      have ht := ih (by omega)
      obtain ⟨z, hz⟩ := hN i (by omega)
      have he := skew_local q k b d m i hQ hD (by omega)
      have hb := T_range b m (i+1) hB hi
      omega
  · intro hT i hi
    have hE := skew_local q k b d m i hQ hD hi
    have h0 := hT i (by omega)
    have h1 := hT (i+1) (by omega)
    exact ⟨Z k b m i, by omega⟩

theorem palindrome_iff (q k b d : Nat → Int) (m : Nat)
    (hQ : Reciprocal q m) (hD : Normalize q k b d m)
    (hB : ∀ j, j ≤ m → -1 ≤ b j ∧ b j ≤ 1)
    (h0 : b 0 = 0) (hm : b m = 0) :
    (∀ i, i < m → Skew d m i = 0) ↔
    ((∀ i, i ≤ m → T b m i = 0) ∧
      (∀ i, i < m → b i + b (i+1) = k (m-1-i) - k i)) := by
  constructor
  · intro hP
    have hN : ∀ i, i < m → ∃ z : Int, Skew d m i = 9*z := by
      intro i hi
      exact ⟨0, by simp [hP i hi]⟩
    have hT := (near_pal_iff q k b d m hQ hD hB h0 hm).mp hN
    refine ⟨hT, ?_⟩
    intro i hi
    have he := skew_local q k b d m i hQ hD hi
    have ht := hT i (by omega)
    have ht1 := hT (i+1) (by omega)
    have hp := hP i hi
    rw [hp, ht, ht1] at he
    unfold T at ht
    unfold Z at he
    omega
  · rintro ⟨hT, hB'⟩ i hi
    have he := skew_local q k b d m i hQ hD hi
    have ht := hT i (by omega)
    have ht1 := hT (i+1) (by omega)
    have hb := hB' i hi
    rw [ht, ht1] at he
    unfold T at ht
    unfold Z at he
    omega

/-- Once the two independent decimal carry sums give a congruence mod 9,
the short signed corridor makes it an exact equality. -/
theorem adjacent_exact (x y E C z : Int)
    (hx : -2 ≤ x ∧ x ≤ 2) (hy : -2 ≤ y ∧ y ≤ 2)
    (hE : 0 ≤ E ∧ E ≤ 2) (hC : 0 ≤ C ∧ C ≤ 2)
    (h : x+y = E-C+9*z) : x+y = E-C := by omega

#print axioms skew_local
#print axioms skew_prefix
#print axioms skew_corridor
#print axioms near_pal_iff
#print axioms palindrome_iff
#print axioms adjacent_exact

end P196.SignedQuotientCorridor
