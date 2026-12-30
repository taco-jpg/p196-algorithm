import P196.Foundations.LychrelDigitSums

/-!
Quantitative digit skewness for ordinary carry normalization.
This module supplies exact finite-width arithmetic identities, not a
proof of an invariant along the entire orbit of 196.
-/
namespace P196.CarrySkewness

/-- Absolute difference on natural numbers. -/
def gap (a b : Nat) : Nat := a - b + (b - a)

/-- Left-to-right nearest-nonneutral type, with initial type zero. -/
def typeTrace (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if q i = 9 then typeTrace q i else if q i < 9 then 0 else 1

/-- The three-valued class of a source column; neutral 9 contributes a
factor of 9 to a mirrored output discrepancy, strict columns a factor of 1. -/
def weight (v : Nat) : Nat := if v = 9 then 9 else 1

def mirror (L i : Nat) : Nat := L - 1 - i

/-- Full L1 distance from reversal, counting each distinct mirrored
pair at both positions. -/
def skewPrefix (s : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => skewPrefix s L i + gap (s i) (s (mirror L i))

/-- Predicted normalized-word skewness using source types alone. -/
def traceSkewPrefix (q : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => traceSkewPrefix q L i +
      weight (q i) * gap (typeTrace q i) (typeTrace q (mirror L i))

/-- Carry through a neutral column is incoming carry; a strict column
resets its carry according to its type. The ordinary local normalization
equation with valid digit and carry bounds suffices. -/
theorem carry_local_type (q c s : Nat → Nat) (i : Nat)
    (hc0 : c i ≤ 1) (hc1 : c (i+1) ≤ 1) (hs : s i ≤ 9)
    (he : s i + 10 * c (i+1) = q i + c i) :
    c (i+1) = (if q i = 9 then c i else if q i < 9 then 0 else 1) := by
  by_cases h9 : q i = 9
  · simp only [h9, if_true]
    omega
  · simp only [h9, if_false]
    by_cases hlt : q i < 9
    · simp [hlt]
      omega
    · simp [hlt]
      omega

/-- Thus the trace really is the unique carry stream of the normalized word. -/
theorem carry_eq_trace (q c s : Nat → Nat) (L : Nat)
    (h0 : c 0 = 0) (hb : ∀ i, i ≤ L → c i ≤ 1)
    (hd : ∀ i, i < L → s i ≤ 9)
    (he : ∀ i, i < L → s i + 10*c (i+1) = q i + c i) :
    ∀ i, i ≤ L → c i = typeTrace q i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have hlocal := carry_local_type q c s i
      (hb i (by omega)) (hb (i+1) hi) (hd i (by omega)) (he i (by omega))
    rw [hlocal, ih (by omega)]
    rfl

/-- Exact local magnitude, no matter which carry orientation occurs.
At a neutral column an incoming mismatch changes 9 to 0; at any strict
column it changes two adjacent output digits. -/
theorem local_skew (q c s : Nat → Nat) (L i : Nat) (hi : i < L)
    (hq : ∀ j, j < L → q j = q (mirror L j))
    (hb : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    gap (s i) (s (mirror L i)) = weight (q i) * gap (c i) (c (mirror L i)) := by
  let j := mirror L i
  have hj : j < L := by dsimp [j, mirror]; omega
  have hqij : q i = q j := hq i hi
  have hci := hb i (by omega)
  have hci1 := hb (i+1) (by omega)
  have hcj := hb j (by omega)
  have hcj1 := hb (j+1) (by omega)
  have hdi := hd i hi
  have hdj := hd j hj
  have hei := he i hi
  have hej := he j hj
  have hti := carry_local_type q c s i hci hci1 hdi hei
  have htj := carry_local_type q c s j hcj hcj1 hdj hej
  rw [← hqij] at htj hej
  change gap (s i) (s j) = weight (q i) * gap (c i) (c j)
  by_cases h9 : q i = 9
  · simp only [h9, if_true] at hti htj
    simp only [weight, h9, if_true, gap]
    omega
  · simp only [h9, if_false] at hti htj
    simp only [weight, h9, if_false, Nat.one_mul, gap]
    omega

/-- Full skewness is exactly the weighted mismatch count of the two
reflected type traces. The formula applies at the original width; when
the last carry is zero, this is the actual successor width. -/
theorem skew_eq_trace (q c s : Nat → Nat) (L : Nat)
    (h0 : c 0 = 0)
    (hq : ∀ j, j < L → q j = q (mirror L j))
    (hb : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    ∀ k, k ≤ L → skewPrefix s L k = traceSkewPrefix q L k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkm : mirror L k < L := by unfold mirror; omega
    simp only [skewPrefix, traceSkewPrefix]
    rw [ih (by omega), local_skew q c s L k (by omega) hq hb hd he]
    rw [carry_eq_trace q c s L h0 hb hd he k (by omega),
      carry_eq_trace q c s L h0 hb hd he (mirror L k) (by omega)]

/-- The trace is always a binary bit. -/
theorem typeTrace_binary (q : Nat → Nat) (i : Nat) : typeTrace q i ≤ 1 := by
  induction i with
  | zero => simp [typeTrace]
  | succ i ih =>
    simp only [typeTrace]
    split
    · exact ih
    · split <;> decide

/-- A maximal (or nonmaximal) run of neutral columns passes the same
trace bit through every position in the run. -/
theorem trace_neutral_run (q : Nat → Nat) (a n : Nat)
    (h : ∀ i, a ≤ i → i < a+n → q i = 9) :
    typeTrace q (a+n) = typeTrace q a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq := h (a+n) (by omega) (by omega)
    have hprev := ih (fun i hai hin => h i hai (by omega))
    change typeTrace q (a+n+1) = typeTrace q a
    simp [typeTrace, hq, hprev]

/-- Nearest preceding strict column determines the trace, even when the
intervening neutral run is arbitrarily long. -/
theorem trace_nearest_strict (q : Nat → Nat) (a i : Nat)
    (hai : a < i) (ha : q a ≠ 9)
    (h : ∀ j, a < j → j < i → q j = 9) :
    typeTrace q i = (if q a < 9 then 0 else 1) := by
  have hrun := trace_neutral_run q (a+1) (i-(a+1)) (by
    intro j hj hj'
    apply h j (by omega) (by omega))
  have hidx : a+1+(i-(a+1)) = i := by omega
  rw [hidx] at hrun
  rw [hrun]
  simp [typeTrace, ha]

/-- The nearest strict column to the right determines the reflected
trace of the same symmetric source. -/
theorem trace_nearest_reflected_strict (q : Nat → Nat) (L b i : Nat)
    (hib : i < b) (hb : b < L) (hs : ∀ j, j < L → q j = q (mirror L j))
    (hq : q b ≠ 9) (h : ∀ j, i < j → j < b → q j = 9) :
    typeTrace q (mirror L i) = (if q b < 9 then 0 else 1) := by
  have hmb : mirror L b < mirror L i := by unfold mirror; omega
  have hqb : q (mirror L b) = q b := (hs b hb).symm
  have hstrict : q (mirror L b) ≠ 9 := by rw [hqb]; exact hq
  have hneutral : ∀ j, mirror L b < j → j < mirror L i → q j = 9 := by
    intro j hbj hij
    have hj : j < L := by unfold mirror at hij; omega
    have hi' : i < mirror L j := by unfold mirror at *; omega
    have hb' : mirror L j < b := by unfold mirror at *; omega
    rw [hs j hj]
    exact h (mirror L j) hi' hb'
  rw [trace_nearest_strict q (mirror L b) (mirror L i) hmb hstrict hneutral, hqb]

/-- Inside a neutral corridor bracketed by strict types, the mirrored
output skew is exactly 9 if and only if those bracket types differ.
No bound on the length of the corridor is required. -/
theorem neutral_corridor_skew (q : Nat → Nat) (L a b i : Nat)
    (hai : a < i) (hib : i < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9) :
    weight (q i) * gap (typeTrace q i) (typeTrace q (mirror L i)) =
      (if (q a < 9) ↔ (q b < 9) then 0 else 9) := by
  rw [trace_nearest_strict q a i hai ha (fun j hj hk => h j hj (by omega)),
      trace_nearest_reflected_strict q L b i hib hb hs hstrict
        (fun j hj hk => h j (by omega) hk), h i hai hib]
  simp only [weight, if_true]
  by_cases h₁ : q a < 9 <;> by_cases h₂ : q b < 9 <;> simp [h₁, h₂, gap]

/-- The same nearest-neighbor formula holds at a strict centre flanked
by two strict columns, with only unit skew even when the corridor types
differ. -/
theorem strict_centre_skew (q : Nat → Nat) (L a b i : Nat)
    (hai : a < i) (hib : i < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9) (hi : q i ≠ 9)
    (hl : ∀ j, a < j → j < i → q j = 9)
    (hr : ∀ j, i < j → j < b → q j = 9) :
    weight (q i) * gap (typeTrace q i) (typeTrace q (mirror L i)) =
      (if (q a < 9) ↔ (q b < 9) then 0 else 1) := by
  rw [trace_nearest_strict q a i hai ha hl,
      trace_nearest_reflected_strict q L b i hib hb hs hstrict hr]
  simp only [weight, hi, if_false, Nat.one_mul]
  by_cases h₁ : q a < 9 <;> by_cases h₂ : q b < 9 <;> simp [h₁, h₂, gap]


/-- A zero natural skew gap is exactly equality. -/
theorem gap_zero_iff (a b : Nat) : gap a b = 0 ↔ a = b := by
  unfold gap
  omega

/-- The full skew sum vanishes exactly on mirrored equality. -/
theorem skewPrefix_zero_iff (s : Nat → Nat) (L k : Nat) :
    skewPrefix s L k = 0 ↔ ∀ i, i < k → s i = s (mirror L i) := by
  induction k with
  | zero => simp [skewPrefix]
  | succ k ih =>
    simp only [skewPrefix, Nat.add_eq_zero_iff, gap_zero_iff, ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      by_cases h' : i < k
      · exact h i h'
      · have heq : i = k := by omega
        rw [heq]
        exact hk
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Integrate an exactly constant weighted trace disagreement over an
arbitrarily long interval; no enumeration of possible widths is used. -/
theorem traceSkew_constant_interval
    (q : Nat → Nat) (L a n v : Nat)
    (h : ∀ j, a ≤ j → j < a+n →
      weight (q j) * gap (typeTrace q j) (typeTrace q (mirror L j)) = v) :
    traceSkewPrefix q L (a+n) = traceSkewPrefix q L a + n*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun j hj hj' => h j hj (by omega))
    have hlast := h (a+n) (by omega) (by omega)
    change traceSkewPrefix q L (a+n) +
      weight (q (a+n)) *
        gap (typeTrace q (a+n)) (typeTrace q (mirror L (a+n))) =
      traceSkewPrefix q L a + (n+1)*v
    rw [hprev, hlast, Nat.add_mul, Nat.one_mul]
    omega

/-- An entire strict-bracketed neutral corridor contributes exactly
0 or nine times its length according to whether its boundary types agree.
This gives an unbounded quantitative witness for a nonzero skew metric
at the next no-overflow step, rather than just the binary palindrome test. -/
theorem neutral_corridor_delta
    (q : Nat → Nat) (L a b : Nat) (hab : a < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9) :
    traceSkewPrefix q L b =
      traceSkewPrefix q L (a+1) +
      (b-(a+1)) * (if (q a < 9) ↔ (q b < 9) then 0 else 9) := by
  have hc := traceSkew_constant_interval q L (a+1) (b-(a+1))
      (if (q a < 9) ↔ (q b < 9) then 0 else 9) (by
    intro j hj hj'
    exact neutral_corridor_skew q L a b j (by omega) (by omega) hb hs ha hstrict h)
  have heq : a+1+(b-(a+1)) = b := by omega
  rwa [heq] at hc

/-- Prefix skew counts cannot decrease when more columns are included. -/
theorem traceSkew_mono (q : Nat → Nat) (L a b : Nat) (hab : a ≤ b) :
    traceSkewPrefix q L a ≤ traceSkewPrefix q L b := by
  induction b with
  | zero =>
    have heq : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have hi := ih h
      simp only [traceSkewPrefix]
      omega
    · have heq : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

/-- A mixed-type corridor forces full L1 distance at least 9 per neutral
column, at arbitrary finite width. -/
theorem neutral_corridor_lower
    (q : Nat → Nat) (L a b : Nat) (hab : a < b) (hb : b < L)
    (hs : ∀ j, j < L → q j = q (mirror L j))
    (ha : q a ≠ 9) (hstrict : q b ≠ 9)
    (h : ∀ j, a < j → j < b → q j = 9)
    (htypes : ¬ ((q a < 9) ↔ (q b < 9))) :
    9*(b-(a+1)) ≤ traceSkewPrefix q L L := by
  have hc := neutral_corridor_delta q L a b hab hb hs ha hstrict h
  simp only [htypes, if_false] at hc
  have hm := traceSkew_mono q L b L (by omega)
  omega


/-- Equality of ternary types suffices for equality of prefix traces. -/
theorem typeTrace_congr (q r : Nat → Nat) (L : Nat)
    (ht : ∀ i, i < L →
      (q i = 9 ↔ r i = 9) ∧ (q i < 9 ↔ r i < 9)) :
    ∀ i, i ≤ L → typeTrace q i = typeTrace r i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨he, hl⟩ := ht i (by omega)
    have hp := ih (by omega)
    simp only [typeTrace]
    by_cases hq : q i = 9
    · have hr := he.mp hq
      simp [hq, hr, hp]
    · have hr : r i ≠ 9 := fun h => hq (he.mpr h)
      simp only [hq, hr, if_false]
      by_cases hlt : q i < 9
      · have hlt' := hl.mp hlt
        simp [hlt, hlt']
      · have hlt' : ¬ r i < 9 := fun h => hlt (hl.mpr h)
        simp [hlt, hlt']

/-- This metric is exactly constant on a same-width ternary-type cell. -/
theorem traceSkew_congr (q r : Nat → Nat) (L : Nat)
    (ht : ∀ i, i < L →
      (q i = 9 ↔ r i = 9) ∧ (q i < 9 ↔ r i < 9)) :
    ∀ k, k ≤ L → traceSkewPrefix q L k = traceSkewPrefix r L k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hm : mirror L k < L := by unfold mirror; omega
    have hweight : weight (q k) = weight (r k) := by
      have he := (ht k (by omega)).1
      unfold weight
      by_cases h : q k = 9
      · simp [h, he.mp h]
      · have hr : r k ≠ 9 := fun hr => h (he.mpr hr)
        simp [h, hr]
    simp only [traceSkewPrefix]
    rw [ih (by omega), hweight,
      typeTrace_congr q r L ht k (by omega),
      typeTrace_congr q r L ht (mirror L k) (by omega)]

open DecimalDigits

/-- Bind the type-trace formula to the repository's actual computed
decimal carry and output, not an independently selected carry stream. -/
theorem actual_columns_skew_eq_trace (d : Nat → Nat) (L : Nat)
    (hd : ∀ i, i < L → d i ≤ 9) :
    skewPrefix (output (columnSum d L)) L L =
      traceSkewPrefix (columnSum d L) L L := by
  exact skew_eq_trace (columnSum d L) (carry (columnSum d L))
    (output (columnSum d L)) L rfl
    (fun i hi => columnSum_symmetric d L i hi)
    (carry_bounded _ L (columnSum_bounded d L hd))
    (fun i _ => output_bounded _ i) (fun i _ => column_equation _ i)
    L (Nat.le_refl _)

/-- When the real carry out is zero this skew is the distance from
reversal of the actual ordinary integer successor: zero exactly when
that successor is a palindrome. -/
theorem actual_step_palindrome_iff_zero_skew
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (hn : carry (columnSum d L) L = 0) :
    Lychrel196.Palindrome (Lychrel196.step n) ↔
      traceSkewPrefix (columnSum d L) L L = 0 := by
  rw [← hc.2.2.2, step_value d L hc.2.1 (Or.inr hc.2.2.1), hn]
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [← actual_columns_skew_eq_trace d L hc.2.1,
      palindrome_value_iff (output (columnSum d L)) L
        (fun i _ => output_bounded _ i)
        (Or.inr (output_leading_positive d L hc.1 hc.2.2.1 hn))]
  simpa only [mirror] using (skewPrefix_zero_iff (output (columnSum d L)) L L).symm

/-- Quantified lower bound and actual nonpalindromicity for one ordinary
non-growing reverse-add step from a mixed strict-bracketed neutral
corridor of positive length. No finite-width search enters the proof. -/
theorem actual_non_growing_corridor_skew
    (n : Nat) (d : Nat → Nat) (L a b : Nat)
    (hc : Canonical n d L) (hn : carry (columnSum d L) L = 0)
    (hab : a+1 < b) (hb : b < L)
    (ha : columnSum d L a ≠ 9) (hstrict : columnSum d L b ≠ 9)
    (h : ∀ j, a < j → j < b → columnSum d L j = 9)
    (htypes : ¬ ((columnSum d L a < 9) ↔ (columnSum d L b < 9))) :
    9*(b-(a+1)) ≤ skewPrefix (output (columnSum d L)) L L ∧
    ¬ Lychrel196.Palindrome (Lychrel196.step n) := by
  have hl := neutral_corridor_lower (columnSum d L) L a b (by omega) hb
    (fun i hi => columnSum_symmetric d L i hi) ha hstrict h htypes
  refine ⟨?_, ?_⟩
  · rwa [actual_columns_skew_eq_trace d L hc.2.1]
  · intro hp
    have hz := (actual_step_palindrome_iff_zero_skew n d L hc hn).mp hp
    omega


/-- The symmetric adjusted residual at a growing source column. -/
def symResidual (q c : Nat → Nat) (L i : Nat) : Int :=
  2 * (q i : Int) - 11 * ((c (i+1) : Int) + (c (L-i) : Int))

/-- Reflected outgoing-carry imbalance of a source column.
It can be nonzero only at neutral columns. -/
def carryImbalance (c : Nat → Nat) (L i : Nat) : Int :=
  (c (i+1) : Int) - (c (L-i) : Int)

/-- A strict column cannot carry a reflected imbalance. -/
theorem strict_imbalance_zero (q c s : Nat → Nat) (L i : Nat) (hi : i < L)
    (hq : ∀ j, j < L → q j = q (mirror L j)) (hn : q i ≠ 9)
    (hb : ∀ j, j ≤ L → c j ≤ 1)
    (hd : ∀ j, j < L → s j ≤ 9)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    carryImbalance c L i = 0 := by
  let j := mirror L i
  have hj : j < L := by dsimp [j, mirror]; omega
  have hj1 : j+1 = L-i := by dsimp [j, mirror]; omega
  have hqij : q i = q j := hq i hi
  have hci := carry_local_type q c s i (hb i (by omega)) (hb (i+1) (by omega))
    (hd i hi) (he i hi)
  have hcj := carry_local_type q c s j (hb j (by omega)) (hb (j+1) (by omega))
    (hd j hj) (he j hj)
  rw [← hqij, hj1] at hcj
  simp only [hn, if_false] at hci hcj
  unfold carryImbalance
  omega

/-- For a width-growing step, a mirrored digit displacement is half the
discrete gradient of the symmetric residual, corrected by the two
adjacent carry imbalances. This identity is exact even across neutral
runs. No symmetry of the output is assumed. -/
theorem growth_signed_skew (q c s : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hq : ∀ j, j < L → q j = q (mirror L j))
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    2*((s i : Int) - (s (L-i) : Int)) =
      symResidual q c L i - symResidual q c L (i-1) -
        9*(carryImbalance c L i + carryImbalance c L (i-1)) := by
  have hm := hq (i-1) (by omega)
  have heq : mirror L (i-1) = L-i := by unfold mirror; omega
  rw [heq] at hm
  have hei := he i hi
  have hej := he (L-i) (by omega)
  have hprev : i-1+1 = i := by omega
  have hmPrev : L-(i-1) = L-i+1 := by omega
  unfold symResidual carryImbalance
  rw [hprev, hmPrev]
  omega

/-- The outer pair of the growing result has the same residual/imbalance
identity with an exterior zero potential. -/
theorem growth_outer_signed_skew (q c s : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc0 : c 0 = 0) (hcL : c L = 1)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    2*((s 0 : Int)-1) = symResidual q c L 0 - 9*carryImbalance c L 0 := by
  have he0 := he 0 hL
  unfold symResidual carryImbalance
  simp only [Nat.zero_add, Nat.sub_zero] at *
  omega

/-- The absolute natural gap agrees with the norm of its signed difference. -/
theorem gap_eq_natAbs (a b : Nat) : gap a b = Int.natAbs ((a : Int)-(b : Int)) := by
  symm
  rw [Int.natAbs_eq_iff]
  unfold gap
  by_cases h : b ≤ a
  · left; omega
  · right; omega

/-- Cost of a growing source column, in units of twice the output
digit skew. Column zero is the boundary residual; every later column
has the residual gradient with an exact charge correction. -/
def growthCost (q c : Nat → Nat) (L i : Nat) : Nat :=
  if i = 0 then Int.natAbs (symResidual q c L 0 - 9*carryImbalance c L 0)
  else Int.natAbs (symResidual q c L i - symResidual q c L (i-1) -
      9*(carryImbalance c L i + carryImbalance c L (i-1)))

def growthCostPrefix (q c : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => growthCostPrefix q c L i + growthCost q c L i

/-- Old digits extended by the unique actual leading carry. -/
def extendedDigit (c s : Nat → Nat) (L i : Nat) : Nat :=
  if i < L then s i else c L

/-- Each old-width column has exactly its computed growing cost. -/
theorem growth_cost_column (q c s : Nat → Nat) (L i : Nat) (hi : i < L)
    (hq : ∀ j, j < L → q j = q (mirror L j))
    (hc0 : c 0 = 0) (hcL : c L = 1)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    2*gap (extendedDigit c s L i) (extendedDigit c s L (mirror (L+1) i)) =
      growthCost q c L i := by
  have hm : mirror (L+1) i = L-i := by unfold mirror; omega
  rw [hm]
  by_cases h0 : i = 0
  · subst i
    simp only [extendedDigit, hi, if_true, Nat.sub_zero,
      Nat.lt_irrefl, if_false, hcL, growthCost, gap_eq_natAbs]
    have h := growth_outer_signed_skew q c s L hi hc0 hcL he
    have ha := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul] using ha
  · have hj : L-i < L := by omega
    simp only [extendedDigit, hi, hj, if_true, growthCost, h0, if_false,
      gap_eq_natAbs]
    have h := growth_signed_skew q c s L i (by omega) hi hq he
    have ha := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul] using ha

/-- Sum the exact costs over all source columns. -/
theorem growth_cost_prefix_eq (q c s : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j = q (mirror L j))
    (hc0 : c 0 = 0) (hcL : c L = 1)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    ∀ k, k ≤ L →
      2*skewPrefix (extendedDigit c s L) (L+1) k = growthCostPrefix q c L k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [skewPrefix, growthCostPrefix, Nat.mul_add]
    rw [ih (by omega), growth_cost_column q c s L k (by omega) hq hc0 hcL he]

/-- The complete normalized growing word's skew equals the cost over
all old columns plus another copy of its outer-pair cost. This gives a
two-branch exact metric (no growth: type gap; growth: charged gradient)
for arbitrary physically valid decimal pairwords. -/
theorem growth_skew_eq_cost (q c s : Nat → Nat) (L : Nat) (hL : 0 < L)
    (hq : ∀ j, j < L → q j = q (mirror L j))
    (hc0 : c 0 = 0) (hcL : c L = 1)
    (he : ∀ j, j < L → s j + 10*c (j+1) = q j + c j) :
    2*skewPrefix (extendedDigit c s L) (L+1) (L+1) =
      growthCostPrefix q c L L + growthCost q c L 0 := by
  have hpre := growth_cost_prefix_eq q c s L hq hc0 hcL he L (Nat.le_refl _)
  have h0 := growth_cost_column q c s L 0 hL hq hc0 hcL he
  have hm : mirror (L+1) L = 0 := by unfold mirror; omega
  have hm0 : mirror (L+1) 0 = L := by unfold mirror; omega
  have hgap : ∀ a b, gap a b = gap b a := by intro a b; unfold gap; omega
  simp only [skewPrefix, Nat.mul_add, hm]
  rw [hm0] at h0
  rw [hpre, hgap (extendedDigit c s L L) _, h0]

/-- On an actual width-growing step, the charged gradient metric applies
to the precise original computed extended word. -/
theorem actual_growth_skew_eq_cost (d : Nat → Nat) (L : Nat) (hL : 0 < L)
    (hg : carry (columnSum d L) L = 1) :
    2*skewPrefix (DecimalDigits.extended (columnSum d L) L) (L+1) (L+1) =
      growthCostPrefix (columnSum d L) (carry (columnSum d L)) L L +
        growthCost (columnSum d L) (carry (columnSum d L)) L 0 := by
  exact growth_skew_eq_cost (columnSum d L) (carry (columnSum d L))
    (output (columnSum d L)) L hL
    (fun i hi => columnSum_symmetric d L i hi) rfl hg
    (fun i _ => column_equation _ i)

/-- The growing charged-gradient metric is zero precisely on a true
palindromic ordinary successor, with original canonical digits. -/
theorem actual_growth_palindrome_iff_zero_cost
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (hg : carry (columnSum d L) L = 1) :
    Lychrel196.Palindrome (Lychrel196.step n) ↔
      growthCostPrefix (columnSum d L) (carry (columnSum d L)) L L +
        growthCost (columnSum d L) (carry (columnSum d L)) L 0 = 0 := by
  rw [← hc.2.2.2, step_value d L hc.2.1 (Or.inr hc.2.2.1), ← value_extended]
  have hd : ∀ i, i < L+1 → extended (columnSum d L) L i ≤ 9 := by
    intro i hi
    unfold extended
    split
    · exact output_bounded _ i
    · rw [hg]; decide
  have hl : 0 < extended (columnSum d L) L (L+1-1) := by
    simp [extended, hg]
  rw [palindrome_value_iff _ _ hd (Or.inr hl), ← actual_growth_skew_eq_cost d L hc.1 hg]
  have hsk := skewPrefix_zero_iff (extended (columnSum d L) L) (L+1) (L+1)
  constructor
  · intro h
    have hz := hsk.mpr (by simpa [mirror] using h)
    omega
  · intro h
    have hz : skewPrefix (extended (columnSum d L) L) (L+1) (L+1) = 0 := by omega
    simpa [mirror] using hsk.mp hz


/-- One computable metric for both width cases, with a factor of two
so that all signed-gradient costs are integral. -/
def successorCost (d : Nat → Nat) (L : Nat) : Nat :=
  let q := columnSum d L
  let c := carry q
  if c L = 0 then 2 * traceSkewPrefix q L L
  else growthCostPrefix q c L L + growthCost q c L 0

/-- The user-proposed skewness metric is now exact for every canonical
positive decimal input: zero is neither a heuristic nor a partial
carry diagnostic, but precisely palindrome occurrence in the next
ordinary reverse-and-add step, including the overflow branch.
This does not establish preservation of positive skew along 196. -/
theorem actual_step_palindrome_iff_successorCost_zero
    (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    Lychrel196.Palindrome (Lychrel196.step n) ↔ successorCost d L = 0 := by
  have hb := carry_bounded (columnSum d L) L
    (columnSum_bounded d L hc.2.1) L (Nat.le_refl _)
  by_cases hn : carry (columnSum d L) L = 0
  · rw [actual_step_palindrome_iff_zero_skew n d L hc hn]
    simp only [successorCost, hn, if_true]
    omega
  · have hg : carry (columnSum d L) L = 1 := by omega
    rw [actual_growth_palindrome_iff_zero_cost n d L hc hg]
    simp only [successorCost, hn, if_false]

/-- Equivalently, positive metric is an exact safety witness, provided
the source is the true canonical numeral. -/
theorem actual_step_nonpalindrome_iff_successorCost_pos
    (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    (¬ Lychrel196.Palindrome (Lychrel196.step n)) ↔ 0 < successorCost d L := by
  rw [actual_step_palindrome_iff_successorCost_zero n d L hc]
  omega

#print axioms actual_step_palindrome_iff_successorCost_zero
#print axioms actual_step_nonpalindrome_iff_successorCost_pos
#print axioms strict_imbalance_zero
#print axioms growth_signed_skew
#print axioms growth_outer_signed_skew
#print axioms growth_skew_eq_cost
#print axioms actual_growth_skew_eq_cost
#print axioms actual_growth_palindrome_iff_zero_cost

#print axioms typeTrace_congr
#print axioms traceSkew_congr
#print axioms actual_columns_skew_eq_trace
#print axioms actual_step_palindrome_iff_zero_skew
#print axioms actual_non_growing_corridor_skew

#print axioms neutral_corridor_lower
#print axioms skewPrefix_zero_iff
#print axioms local_skew
#print axioms skew_eq_trace
#print axioms neutral_corridor_skew
#print axioms strict_centre_skew

end P196.CarrySkewness
