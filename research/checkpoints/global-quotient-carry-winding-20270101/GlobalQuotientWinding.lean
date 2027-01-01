import Std.Tactic

/-!
Standalone algebraic endpoints for the true-width quotient winding checkpoint.
UNCOMPILED DRAFT: no Lean 4.19 kernel receipt is claimed.
The original-integer digit adapter and arbitrary-block example are proved
mathematically in README.md; these lemmas formalize the carry equations
used by that adapter.
-/

namespace P196.GlobalQuotientWinding

def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => isum f n + f n

def T (b : Nat → Int) (m i : Nat) : Int := b i + b (m-i)
def Skew (d : Nat → Int) (m i : Nat) : Int := d i - d (m-1-i)
def S (d : Nat → Int) (m i : Nat) : Int := isum (Skew d m) i
def W (u : Nat → Int) (m i : Nat) : Int :=
  isum (fun r => u (m-r) - u (r+1)) i

def Reciprocal (q : Nat → Int) (m : Nat) : Prop :=
  ∀ i, i < m → q i = q (m-1-i)

def SignedNormalize (q k b d : Nat → Int) (m : Nat) : Prop :=
  ∀ i, i < m → d i = q i - 9*k i + b i - 10*b (i+1)

def CarryAdapter (k b u : Nat → Int) (m : Nat) : Prop :=
  ∀ i, i < m → b (i+1) = u (i+1) - k i

/-- Signed mirror charge plus nine times the ordinary carry displacement. -/
theorem skew_winding_local (q k b d u : Nat → Int) (m i : Nat)
    (hQ : Reciprocal q m) (hD : SignedNormalize q k b d m)
    (hU : CarryAdapter k b u m) (hi : i < m) :
    Skew d m i = 9*(u (m-i) - u (i+1)) + T b m i - T b m (i+1) := by
  have hA : m - 1 - i + 1 = m-i := by omega
  have hB : m - (i+1) = m-1-i := by omega
  have hd := hD i hi
  have hr := hD (m-1-i) (by omega)
  have hq := hQ i hi
  have hu := hU i hi
  have hv := hU (m-1-i) (by omega)
  rw [hA] at hr hv
  unfold Skew T
  rw [hB]
  omega

theorem skew_winding_prefix (q k b d u : Nat → Int) (m : Nat)
    (hQ : Reciprocal q m) (hD : SignedNormalize q k b d m)
    (hU : CarryAdapter k b u m) (h0 : b 0 = 0) :
    ∀ i, i ≤ m → S d m i + T b m i = b m + 9*W u m i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [S, W, T, isum, h0]
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    have hl := skew_winding_local q k b d u m i hQ hD hU (by omega)
    simp only [S, W, isum] at hp ⊢
    omega

/-- Adding one actual high quotient digit shifts the reflected prefix.
This is an exact identity, not a finite-window approximation. -/
theorem growth_prefix_shift (d : Nat → Int) (m : Nat) :
    ∀ i, i ≤ m → S d (m+1) i = S d m i + d (m-i) - d m := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [S, isum]
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    have hA : m+1-1-i = m-i := by omega
    have hB : m-(i+1) = m-1-i := by omega
    simp only [S, isum, Skew] at hp ⊢
    rw [hA, hB]
    omega

theorem true_width_prefix (q k b d u : Nat → Int) (m g i : Nat)
    (hg : g ≤ 1) (hi : i ≤ m)
    (hQ : Reciprocal q m) (hD : SignedNormalize q k b d m)
    (hU : CarryAdapter k b u m) (h0 : b 0 = 0)
    (hFlat : g = 0 → b m = 0) (hTop : d m = b m) :
    S d (m+g) i = 9*W u m i - T b m i +
      (if g = 1 then d (m-i) else 0) := by
  have hp := skew_winding_prefix q k b d u m hQ hD hU h0 i hi
  have cases : g = 0 ∨ g = 1 := by omega
  rcases cases with h | h
  · have hb := hFlat h
    subst g
    simp at hp ⊢
    omega
  · subst g
    have hs := growth_prefix_shift d m i hi
    simp only [if_true]
    omega

/-- A growing palindromic output forces every raw mirrored column
to be 0 or 11. The entire physical row, including its center, is used. -/
theorem growth_pal_raw (A e p : Nat → Int) (L : Nat)
    (hL : 0 < L)
    (hA : Reciprocal A L)
    (hE : ∀ i, i ≤ L → 0 ≤ e i ∧ e i ≤ 1)
    (hD : ∀ i, i < L → 0 ≤ p i ∧ p i ≤ 9)
    (hN : ∀ i, i < L → p i = A i + e i - 10*e (i+1))
    (h0 : e 0 = 0) (hLast : e L = 1) (hTop : p L = 1)
    (hP : ∀ i, i ≤ L → p i = p (L-i)) :
    ∀ i, i < L → A i = 11*e (i+1) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hn := hN 0 hL
    have hp := hP 0 (by omega)
    have hr := hA 0 hL
    have hl := hN (L-1) (by omega)
    have hd := hD (L-1) (by omega)
    have he := hE (L-1) (by omega)
    have he1 := hE 1 (by omega)
    have hidx : L-1+1 = L := by omega
    rw [hidx] at hl
    simp only [Nat.sub_zero, Nat.zero_add] at hn hp hr ⊢
    omega
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hidx : L-1-i = L-(i+1) := by omega
    have hr := hA i (by omega)
    rw [hidx] at hr
    have hnR := hN (L-(i+1)) (by omega)
    have hdR := hD (L-(i+1)) (by omega)
    have heR := hE (L-(i+1)) (by omega)
    have heR1 := hE (L-(i+1)+1) (by omega)
    have heI := hE (i+1) (by omega)
    have hforce : e (L-(i+1)+1) = e (i+1) := by omega
    have hp := hP (i+1) (by omega)
    have hnI := hN (i+1) hi
    have hr2 := hA (i+1) hi
    have hnR2 := hN (L-1-(i+1)) (by omega)
    have hdR2 := hD (L-1-(i+1)) (by omega)
    have heR2 := hE (L-1-(i+1)) (by omega)
    have heI2 := hE (i+1+1) (by omega)
    have hidx2 : L-1-(i+1)+1 = L-(i+1) := by omega
    rw [hidx2] at hnR2
    omega

/-- The exact scalar corridor at a flat palindromic hit. -/
theorem flat_pal_winding_zero (w t c : Int)
    (ht : -2 ≤ t ∧ t ≤ 2) (hc : 0 ≤ c ∧ c ≤ 1)
    (h : 9*w = t+c) : w = 0 ∧ t = -c := by omega

/-- The growth case uses the binary quotient of a growing palindrome. -/
theorem growth_pal_winding_zero (w t d : Int)
    (ht : -2 ≤ t ∧ t ≤ 2) (hd : 0 ≤ d ∧ d ≤ 1)
    (h : 9*w = t-d) : w = 0 ∧ t = d := by omega

theorem winding_zero_implies_carry_symmetry (u : Nat → Int) (m : Nat)
    (h : ∀ i, i ≤ m → W u m i = 0) :
    ∀ i, i < m → u (i+1) = u (m-i) := by
  intro i hi
  have h0 := h i (by omega)
  have h1 := h (i+1) (by omega)
  simp only [W, isum] at h0 h1
  omega

/-- Cancellation of the reflected old multiplication carries in the
signed transport equation gives full-cut ordinary carry conservation. -/
theorem ordinary_carry_conservation (c e cp b u : Nat → Int) (L i : Nat)
    (hi0 : 1 ≤ i) (hi : i ≤ L)
    (h : cp i = c i - c (L-i) + e i - b i - b (i-1))
    (hB : b i = u i - c (L-i))
    (hBprev : b (i-1) = u (i-1) - c (L-(i-1))) :
    cp i + u i + u (i-1) = e i + c i + c (L+1-i) := by
  have hx : L-(i-1) = L+1-i := by omega
  rw [hx] at hBprev
  omega

/-- Repeat-block arithmetic: carry-free additions are componentwise at
every number of blocks. Original decimal reversal requires the block
reversal and leading-width adapter in the mathematical checkpoint. -/
def repeatValue (a : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => a + 10000*repeatValue a r

theorem repeat_add (a b : Nat) (r : Nat) :
    repeatValue a r + repeatValue b r = repeatValue (a+b) r := by
  induction r with
  | zero => simp [repeatValue]
  | succ r ih =>
    simp only [repeatValue]
    omega

theorem block_pair_arithmetic :
    1210+902 = 2112 ∧ 2090+121 = 2211 ∧
    2112+1122 = 3234 ∧ 2211+2112 = 4323 := by decide

#print axioms skew_winding_local
#print axioms skew_winding_prefix
#print axioms growth_prefix_shift
#print axioms true_width_prefix
#print axioms growth_pal_raw
#print axioms flat_pal_winding_zero
#print axioms growth_pal_winding_zero
#print axioms winding_zero_implies_carry_symmetry
#print axioms ordinary_carry_conservation
#print axioms repeat_add
#print axioms block_pair_arithmetic

end P196.GlobalQuotientWinding
