import P196.Foundations.LychrelDigitSums

/-!
Candidate source for Lean 4.19.0, Std only through the original foundations.
Local compiler unavailable: this file is not a kernel verification receipt.
Theorems use the repository's original numeric step, not a virtual orbit.
This covers the all-width digit transfer and all-nine birth identities,
the cap reblocking condition, and the arithmetic safety residue.
It does not assert the physical 12-clock macro or infinite avoidance.
-/

namespace ReciprocalCyclotomicDebt
open DecimalDigits

theorem sameStepOfColumnSums (d e : Nat → Nat) (L : Nat)
    (hd : ∀ i, i < L → d i ≤ 9)
    (he : ∀ i, i < L → e i ≤ 9)
    (hld : L = 0 ∨ 0 < d (L-1))
    (hle : L = 0 ∨ 0 < e (L-1))
    (h : ∀ i, i < L → columnSum d L i = columnSum e L i) :
    Lychrel196.step (value d L) = Lychrel196.step (value e L) := by
  simp only [Lychrel196.step]
  rw [reverse10_value d L hd hld, reverse10_value e L he hle]
  rw [← value_add d (reflected d L) L, ← value_add e (reflected e L) L]
  exact value_congr _ _ L h

theorem complementTransfer (base d e : Nat → Nat) (L : Nat)
    (hb : ∀ i, i < L → base i ≤ 9)
    (hd : ∀ i, i < L → d i ≤ base i)
    (he : ∀ i, i < L → e i ≤ base i)
    (hld : L = 0 ∨ d (L-1) < base (L-1))
    (hle : L = 0 ∨ e (L-1) < base (L-1))
    (hp : ∀ i, i < L → d i + d (L-1-i) = e i + e (L-1-i)) :
    Lychrel196.step (value (fun i => base i - d i) L) =
    Lychrel196.step (value (fun i => base i - e i) L) := by
  apply sameStepOfColumnSums
  · intro i hi
    have h := hb i hi
    omega
  · intro i hi
    have h := hb i hi
    omega
  · rcases hld with h | h
    · exact Or.inl h
    · right
      omega
  · rcases hle with h | h
    · exact Or.inl h
    · right
      omega
  · intro i hi
    have hj : L-1-i < L := by omega
    have hdi := hd i hi
    have hdj := hd (L-1-i) hj
    have hei := he i hi
    have hej := he (L-1-i) hj
    have hh := hp i hi
    simp only [columnSum, reflected]
    omega

def spike (a i : Nat) : Nat := if i = a then 1 else 0

theorem spikeBound (a i : Nat) : spike a i ≤ 1 := by
  unfold spike
  split <;> omega

theorem spikeReflect (L i a : Nat) (hi : i < L) (ha : a < L) :
    spike a (L-1-i) = spike (L-1-a) i := by
  by_cases h : L-1-i = a
  · have h' : i = L-1-a := by omega
    simp [spike,h,h']
  · have h' : i ≠ L-1-a := by omega
    simp [spike,h,h']

def twoSpikes (a b i : Nat) : Nat := spike a i + spike b i

theorem twoSpikesBound (a b i : Nat) : twoSpikes a b i ≤ 2 := by
  unfold twoSpikes
  have ha := spikeBound a i
  have hb := spikeBound b i
  omega

def nineWord (a b i : Nat) : Nat := 9 - twoSpikes a b i

theorem nineWordBound (a b i : Nat) : nineWord a b i ≤ 9 := by
  unfold nineWord
  omega

theorem nineWordPositive (a b i : Nat) : 0 < nineWord a b i := by
  have h := twoSpikesBound a b i
  unfold nineWord
  omega

/-- Moving one spike to its true reflected position gives an actual same-next
    representative for every width, independent of the other spike. -/
theorem nineWordAlias (L a b : Nat) (hb : b < L) :
    Lychrel196.step (value (nineWord a b) L) =
    Lychrel196.step (value (nineWord a (L-1-b)) L) := by
  unfold nineWord
  apply complementTransfer (fun _ => 9) (twoSpikes a b) (twoSpikes a (L-1-b)) L
  · intro i hi
    omega
  · intro i hi
    have h := twoSpikesBound a b i
    omega
  · intro i hi
    have h := twoSpikesBound a (L-1-b) i
    omega
  · right
    have h := twoSpikesBound a b (L-1)
    omega
  · right
    have h := twoSpikesBound a (L-1-b) (L-1)
    omega
  · intro i hi
    have hc : L-1-b < L := by omega
    have h1 := spikeReflect L i b hi hb
    have h2 := spikeReflect L i (L-1-b) hi hc
    have hbb : L-1-(L-1-b) = b := by omega
    rw [hbb] at h2
    unfold twoSpikes
    omega

theorem valueSpike (a L : Nat) :
    value (spike a) L = if a < L then 10^a else 0 := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    rw [value, ih]
    by_cases h : a = L
    · subst a
      simp [spike]
    · by_cases hlt : a < L
      · have hn : a < L+1 := by omega
        simp [spike, hlt, hn, Ne.symm h]
      · have hn : ¬ a < L+1 := by omega
        simp [spike, hlt, hn, Ne.symm h]

theorem valueNines (L : Nat) :
    value (fun _ => 9) L + 1 = 10^L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    simp only [value, Nat.pow_succ]
    omega

theorem valueComplement (base d : Nat → Nat) (L : Nat)
    (hd : ∀ i, i < L → d i ≤ base i) :
    value (fun i => base i-d i) L + value d L = value base L := by
  rw [← value_add]
  apply value_congr
  intro i hi
  have h := hd i hi
  omega

theorem nineWordValue (L a b : Nat) (ha : a < L) (hb : b < L) :
    value (nineWord a b) L + 10^a + 10^b + 1 = 10^L := by
  have h := valueComplement (fun _ => 9) (twoSpikes a b) L
    (fun i _ => by
      have h' := twoSpikesBound a b i
      omega)
  change value (nineWord a b) L + value (twoSpikes a b) L =
      value (fun _ => 9) L at h
  unfold twoSpikes at h
  rw [value_add, valueSpike, valueSpike, if_pos ha, if_pos hb] at h
  have hn := valueNines L
  omega

theorem nineWordReverse (L a b : Nat) (ha : a < L) (hb : b < L) :
    Lychrel196.reverse10 (value (nineWord a b) L) =
    value (nineWord (L-1-a) (L-1-b)) L := by
  rw [reverse10_value (nineWord a b) L
    (fun i _ => nineWordBound a b i)
    (Or.inr (nineWordPositive a b (L-1)))]
  apply value_congr
  intro i hi
  simp only [reflected, nineWord, twoSpikes, spikeReflect L i a hi ha,
    spikeReflect L i b hi hb]

/-- Exact original one-clock birth, with all four true reflected powers. -/
theorem nineWordStepExact (L a b : Nat) (ha : a < L) (hb : b < L) :
    Lychrel196.step (value (nineWord a b) L) +
      10^a + 10^b + 10^(L-1-a) + 10^(L-1-b) + 2 = 2 * 10^L := by
  have h1 := nineWordValue L a b ha hb
  have h2 := nineWordValue L (L-1-a) (L-1-b) (by omega) (by omega)
  rw [Lychrel196.step, nineWordReverse L a b ha hb]
  omega

/-- Exact necessary-and-sufficient compatibility of the outer pair
    differences for a shorter complementary cap. -/
theorem capPeriodIff (Delta : Nat → Int) (k d : Nat) (hd : d < k)
    (hanti : ∀ i, i < k → Delta i + Delta (k-1-i) = 0) :
    (∀ i, i < k-d → Delta i + Delta (k-d-1-i) = 0) ↔
    (∀ i, i < k-d → Delta i = Delta (i+d)) := by
  constructor
  · intro h i hi
    have ha := hanti (i+d) (by omega)
    have hs := h i hi
    have he : k-1-(i+d) = k-d-1-i := by omega
    rw [he] at ha
    omega
  · intro h i hi
    have ha := hanti (i+d) (by omega)
    have hs := h i hi
    have he : k-1-(i+d) = k-d-1-i := by omega
    rw [he] at ha
    omega

theorem powTenModNine (k : Nat) : 10^k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    decide

theorem capNotComplement (b k : Nat) (hb : b % 9 = 1) :
    b + Lychrel196.reverse10 b ≠ 10^k - 1 := by
  have hr := Lychrel196.reverse10_mod9 b
  have hp := powTenModNine k
  have hpos : 0 < (10 : Nat)^k := Nat.pow_pos (by decide)
  intro h
  omega

theorem nextCapResidue (b k : Nat)
    (hbound : Lychrel196.reverse10 b ≤ b + 10^k) :
    (b + 10^k - Lychrel196.reverse10 b) % 9 = 1 := by
  have hr := Lychrel196.reverse10_mod9 b
  have hp := powTenModNine k
  omega

#print axioms complementTransfer
#print axioms nineWordAlias
#print axioms nineWordStepExact
#print axioms capPeriodIff
#print axioms capNotComplement
#print axioms nextCapResidue

end ReciprocalCyclotomicDebt
