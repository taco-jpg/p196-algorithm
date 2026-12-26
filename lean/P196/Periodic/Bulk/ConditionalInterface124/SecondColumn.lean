import P196.Periodic.Bulk.ConditionalInterface124.RootUnique

/-!
Necessary coefficient domains for the second physical exterior column under the
existing 124-phase U5 clock.  The exact two-column decimal relation is derived
from two `ColumnStep`s and the proved unique first-column stream.  Literal finite
domain certificates are checked in the kernel and then applied by induction.

Only this exact temporal period is considered.  No U5 bulk connection, full
exterior, longer lifted period, or all-time ordinary-integer orbit is asserted.
-/

namespace U5SecondColumn

open DecimalColumnEncoding DecimalColumnReachability

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def first (t : Fin 124) : Nat := U5Interface.firstColumn.getD t.val 0

def highAfter (x : Fin 19) (d : Bool) : Nat := (x.val + carry d) / 10

/-- Both first-column equations remain constraints, including at growth phases. -/
def allowed (t : Fin 124) (x : Fin 19) (d : Bool) : Prop :=
  (first t + highAfter x d) / 10 = carry (U5Cuts.growth t) ∧
  first (nextPhase t) = first t % 10 +
    (if U5Cuts.growth t then 1 else (first t + highAfter x d) % 10)

def nextValue (t : Fin 124) (x : Fin 19) (d : Bool) : Nat :=
  (x.val + first t / 10) % 10 +
    (if U5Cuts.growth t then (first t + highAfter x d) % 10 else (x.val + carry d) % 10)

def nextCoefficient (t : Fin 124) (x : Fin 19) (d : Bool) : Fin 19 :=
  ⟨nextValue t x d, by
    have hl : (x.val + first t / 10) % 10 < 10 := Nat.mod_lt _ (by decide)
    have hh : (if U5Cuts.growth t then (first t + highAfter x d) % 10
        else (x.val + carry d) % 10) < 10 := by
      split <;> exact Nat.mod_lt _ (by decide)
    unfold nextValue
    omega⟩

/-- Projection of two physical columns to the finite second-column transition. -/
theorem two_columns_edge (middle target : Interface 124)
    (column₀ column₁ : Fin 124 → Fin 19)
    (step₀ : ColumnStep U5Cuts.growth (root U5Cuts.growth) middle column₀)
    (step₁ : ColumnStep U5Cuts.growth middle target column₁) (t : Fin 124) :
    allowed t (column₁ t) (target.high t) ∧
      column₁ (nextPhase t) = nextCoefficient t (column₁ t) (target.high t) := by
  have hf : ∀ s, (column₀ s).val = first s :=
    U5RootUnique.root_column_unique middle column₀ step₀
  have h₀ := step₀ t
  have h₁ := step₁ t
  have hlo : first t / 10 = carry (middle.low t) := by
    simpa only [root, carry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hf] using h₀.1
  have hhi : (first t + carry (middle.high t)) / 10 = carry (U5Cuts.growth t) := by
    simpa only [root, hf] using h₀.2.1
  have hlag : U5Cuts.growth t = true →
      (middle.lag t).val = (first t + carry (middle.high t)) % 10 := by
    simpa only [hf] using h₀.2.2.1
  have hfirst : first (nextPhase t) = first t % 10 +
      (if U5Cuts.growth t then 1 else (first t + carry (middle.high t)) % 10) := by
    simpa only [root, carry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hf]
      using h₀.2.2.2
  have hd : highAfter (column₁ t) (target.high t) = carry (middle.high t) := h₁.2.1
  refine ⟨?_, ?_⟩
  · unfold allowed
    rw [hd]
    exact ⟨hhi, hfirst⟩
  · apply Fin.ext
    change (column₁ (nextPhase t)).val = nextValue t (column₁ t) (target.high t)
    have hy := h₁.2.2.2
    rw [← hlo] at hy
    cases hg : U5Cuts.growth t with
    | false =>
      simpa only [nextValue, hg, Bool.false_eq_true, ↓reduceIte] using hy
    | true =>
      rw [hlag hg] at hy
      simpa only [nextValue, hd, hg, Bool.true_eq, ↓reduceIte] using hy

/-- Forward domains, indexed by initial coefficient and elapsed phase.
Trailing zero masks are omitted and are supplied by `getD`. -/
def forwardRows : List (List Nat) := [
  [1, 32, 3072, 12, 240],
  [2, 64, 12288, 48, 3840, 527, 512, 6, 60, 4080, 524032, 131008, 16383, 32736, 523264, 8176, 575, 266239, 32752, 524032, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 767, 511, 262143, 65535, 524287, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 524287, 524032, 1023, 1023, 524287, 524287, 524287, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 16383, 32736, 1023, 8184, 524224, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 520192, 32512, 458752, 1792, 515, 262159, 255, 2040, 515, 262159],
  [4, 128, 49152, 192, 61440, 4080, 527, 62, 4092, 524272, 524032, 131008, 16383, 32736, 523264, 8176, 575, 266239, 32752, 524032, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 767, 511, 262143, 65535, 524287, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 524287, 524032, 1023, 1023, 524287, 524287, 524287, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 16383, 32736, 1023, 8184, 524224, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 520192, 32512, 458752, 1792, 515, 262159, 255, 2040, 515, 262159],
  [8, 256, 196608, 768, 458752, 258048, 65520, 2046, 524284, 524272, 524032, 131008, 16383, 32736, 523264, 8176, 575, 266239, 32752, 524032, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 767, 511, 262143, 65535, 524287, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 524287, 524032, 1023, 1023, 524287, 524287, 524287, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 16383, 32736, 1023, 8184, 524224, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 520192, 32512, 458752, 1792, 515, 262159, 255, 2040, 515, 262159],
  [16, 512, 262144, 1024],
  [32, 1024],
  [64, 2048],
  [128, 4096],
  [256, 8192],
  [512, 48, 3840, 527, 262399, 196608, 61440, 480, 261120],
  [1024, 64, 12288, 48, 3840, 527, 512, 6, 60, 4080, 524032, 131008, 16383, 32736, 523264, 8176, 575, 266239, 32752, 524032, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 767, 511, 262143, 65535, 524287, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 524287, 524032, 1023, 1023, 524287, 524287, 524287, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 16383, 32736, 1023, 8184, 524224, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 520192, 32512, 458752, 1792, 515, 262159, 255, 2040, 515, 262159],
  [2048, 128, 49152, 192, 61440, 4080, 527, 62, 4092, 524272, 524032, 131008, 16383, 32736, 523264, 8176, 575, 266239, 32752, 524032, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 767, 511, 262143, 65535, 524287, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 524287, 524032, 1023, 1023, 524287, 524287, 524287, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 16383, 32736, 1023, 8184, 524224, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 520192, 32512, 458752, 1792, 515, 262159, 255, 2040, 515, 262159],
  [4096, 256, 196608, 768, 458752, 258048, 65520, 2046, 524284, 524272, 524032, 131008, 16383, 32736, 523264, 8176, 575, 266239, 32752, 524032, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 767, 511, 262143, 65535, 524287, 2047, 524287, 262143, 524287, 2047, 524287, 524287, 262143, 524287, 524032, 1023, 1023, 524287, 524287, 524287, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 16383, 32736, 1023, 8184, 524224, 262143, 130944, 16383, 130944, 16383, 130944, 16383, 130944, 507904, 126976, 16368, 32736, 1023, 8184, 575, 512, 3, 15, 255, 65535, 524287, 131008, 520192, 32512, 458752, 1792, 515, 262159, 255, 2040, 515, 262159],
  [8192, 512, 262144, 1024],
  [16384, 1024],
  [32768, 2048],
  [65536, 4096],
  [131072, 8192],
  [262144, 16384]
]

/-- Backward domains for initial coefficients 1, 2, and 3. -/
def backwardRows : List (List Nat) := [
  [7182, 458, 102600, 400, 180736, 17920, 513, 7, 30, 852, 401680, 100352, 6156, 776, 327808, 5120, 35, 3078, 196, 24624, 96, 9216, 66, 4104, 16, 256, 131072, 49152, 24624, 96, 10240, 196, 24624, 96, 5120, 35, 3078, 12, 96, 5120, 51, 3591, 3584, 1539, 6, 28, 992, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 438616, 481280, 422200, 473088, 356536, 440320, 346276, 173056, 33858, 16896, 512, 136, 32832, 139264, 32832, 135168, 16416, 49664, 1536, 513, 3, 7, 26, 652, 311392, 208896, 319600, 236544, 27702, 864, 473088, 356536, 440320, 346276, 173056, 33858, 16896, 512, 136, 32832, 139264, 32832, 135168, 16416, 16896, 512, 512, 1, 2, 4, 16, 512, 68, 8208, 512, 262144, 5120, 18, 264, 65664, 1024, 1, 2],
  [7182, 458, 102600, 400, 180736, 17920, 513, 7, 30, 852, 401680, 100352, 6156, 776, 327808, 5120, 35, 3078, 196, 24624, 96, 9216, 66, 4104, 16, 256, 131072, 49152, 24624, 96, 10240, 196, 24624, 96, 5120, 35, 3078, 12, 96, 5120, 51, 3591, 3584, 1539, 6, 28, 992, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 438616, 481280, 422200, 473088, 356536, 440320, 346276, 173056, 33858, 16896, 512, 136, 32832, 139264, 32832, 135168, 16416, 49664, 1536, 513, 3, 7, 26, 652, 311392, 208896, 319600, 236544, 27702, 864, 473088, 356536, 440320, 346276, 173056, 33858, 16896, 512, 136, 32832, 139264, 32832, 135168, 16416, 16896, 512, 512, 1, 2, 4, 16, 512, 68, 8208, 512, 262144, 5120, 18, 264, 65664, 1024, 2, 4],
  [7182, 458, 102600, 400, 180736, 17920, 513, 7, 30, 852, 401680, 100352, 6156, 776, 327808, 5120, 35, 3078, 196, 24624, 96, 9216, 66, 4104, 16, 256, 131072, 49152, 24624, 96, 10240, 196, 24624, 96, 5120, 35, 3078, 12, 96, 5120, 51, 3591, 3584, 1539, 6, 28, 992, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 455032, 489472, 438616, 481280, 422200, 473088, 356536, 440320, 346276, 173056, 33858, 16896, 512, 136, 32832, 139264, 32832, 135168, 16416, 49664, 1536, 513, 3, 7, 26, 652, 311392, 208896, 319600, 236544, 27702, 864, 473088, 356536, 440320, 346276, 173056, 33858, 16896, 512, 136, 32832, 139264, 32832, 135168, 16416, 16896, 512, 512, 1, 2, 4, 16, 512, 68, 8208, 512, 262144, 5120, 18, 264, 65664, 1024, 2, 8]
]

/-- Necessary second-column domains at all 124 phases, as 19-bit masks. -/
def phaseDomains : List Nat := [14, 448, 102400, 400, 180736, 17920, 513, 6, 28, 848, 401664, 100352, 6156, 768, 327680, 5120, 35, 3078, 192, 24576, 96, 9216, 66, 4104, 16, 256, 131072, 49152, 48, 96, 10240, 196, 24624, 96, 5120, 35, 3078, 12, 96, 5120, 51, 3591, 3584, 515, 6, 28, 992, 489472, 192888, 96256, 12664, 96256, 12664, 96256, 12664, 96256, 12664, 96256, 12664, 96256, 12664, 96256, 12632, 88064, 12600, 79872, 12472, 47104, 2212, 41984, 1090, 16896, 512, 128, 32768, 8192, 64, 4096, 32, 512, 512, 512, 3, 7, 26, 652, 311392, 77824, 8304, 7168, 54, 864, 473088, 94392, 47104, 2212, 41984, 1090, 16896, 512, 128, 32768, 8192, 64, 4096, 32, 512, 512, 512, 1, 2, 4, 16, 512, 64, 8192, 512, 262144, 1024, 2, 8, 128, 1024, 3]

def forwardMask (seed : Fin 19) (n : Nat) : Nat :=
  (forwardRows.getD seed.val []).getD n 0

def seedAt (k : Fin 3) : Fin 19 := ⟨k.val + 1, by have := k.isLt; omega⟩

def backwardMask (k : Fin 3) (n : Nat) : Nat :=
  (backwardRows.getD k.val []).getD n 0

theorem forward_initial : ∀ seed : Fin 19,
    (forwardMask seed 0).testBit seed.val = true := by
  decide +kernel

theorem forward_closed : ∀ (seed : Fin 19) (t : Fin 124) (x : Fin 19) (d : Bool),
    (forwardMask seed t.val).testBit x.val = true → allowed t x d →
    (forwardMask seed (t.val + 1)).testBit (nextCoefficient t x d).val = true := by
  unfold allowed
  decide +kernel

theorem forward_return : ∀ seed : Fin 19,
    (forwardMask seed 124).testBit seed.val = true →
      seed.val = 1 ∨ seed.val = 2 ∨ seed.val = 3 := by
  decide +kernel

theorem backward_final : ∀ k : Fin 3,
    (backwardMask k 124).testBit (seedAt k).val = true := by
  decide +kernel

theorem backward_closed : ∀ (k : Fin 3) (t : Fin 124) (x : Fin 19) (d : Bool),
    (backwardMask k (t.val + 1)).testBit (nextCoefficient t x d).val = true →
    allowed t x d → (backwardMask k t.val).testBit x.val = true := by
  unfold allowed
  decide +kernel

theorem intersection_domains : ∀ (k : Fin 3) (t : Fin 124) (x : Fin 19),
    (forwardMask (seedAt k) t.val).testBit x.val = true →
    (backwardMask k t.val).testBit x.val = true →
    (phaseDomains.getD t.val 0).testBit x.val = true := by
  decide +kernel

open U5RootUnique (phase phase_val)

private theorem phase_next (n : Nat) : nextPhase (phase n) = phase (n + 1) := by
  apply Fin.ext
  simp only [nextPhase, phase]
  omega

theorem forward_path (column : Fin 124 → Fin 19) (incoming : Fin 124 → Bool)
    (steps : ∀ t, allowed t (column t) (incoming t) ∧
      column (nextPhase t) = nextCoefficient t (column t) (incoming t))
    (n : Nat) (hn : n ≤ 124) :
    (forwardMask (column 0) n).testBit (column (phase n)).val = true := by
  induction n with
  | zero => exact forward_initial (column 0)
  | succ n ih =>
    have hprev := ih (by omega)
    have ht : (phase n).val = n := Nat.mod_eq_of_lt (by omega)
    have h := forward_closed (column 0) (phase n) (column (phase n)) (incoming (phase n))
    rw [ht] at h
    have hnxt := h hprev (steps (phase n)).1
    rw [← (steps (phase n)).2, phase_next] at hnxt
    exact hnxt

theorem finite_phase_zero (column : Fin 124 → Fin 19) (incoming : Fin 124 → Bool)
    (steps : ∀ t, allowed t (column t) (incoming t) ∧
      column (nextPhase t) = nextCoefficient t (column t) (incoming t)) :
    (column 0).val = 1 ∨ (column 0).val = 2 ∨ (column 0).val = 3 := by
  apply forward_return (column 0)
  exact forward_path column incoming steps 124 (by decide)

theorem backward_path (k : Fin 3) (column : Fin 124 → Fin 19)
    (incoming : Fin 124 → Bool) (initial : column 0 = seedAt k)
    (steps : ∀ t, allowed t (column t) (incoming t) ∧
      column (nextPhase t) = nextCoefficient t (column t) (incoming t))
    (n : Nat) (hn : n ≤ 124) :
    (backwardMask k (124 - n)).testBit (column (phase (124 - n))).val = true := by
  induction n with
  | zero =>
    change (backwardMask k 124).testBit (column 0).val = true
    rw [initial]
    exact backward_final k
  | succ n ih =>
    have hprev := ih (by omega)
    have hv : (phase (123 - n)).val = 123 - n := Nat.mod_eq_of_lt (by omega)
    have hi : (phase (123 - n)).val + 1 = 124 - n := by omega
    have ht : nextPhase (phase (123 - n)) = phase (124 - n) := by
      rw [phase_next]
      congr 1
      omega
    have hnext : (backwardMask k ((phase (123 - n)).val + 1)).testBit
        (nextCoefficient (phase (123 - n)) (column (phase (123 - n)))
          (incoming (phase (123 - n)))).val = true := by
      rw [← (steps (phase (123 - n))).2, ht, hi]
      exact hprev
    have h := backward_closed k (phase (123 - n)) (column (phase (123 - n)))
      (incoming (phase (123 - n))) hnext (steps (phase (123 - n))).1
    have hj : 124 - (n + 1) = 123 - n := by omega
    simpa only [hv, hj] using h

theorem finite_domains (column : Fin 124 → Fin 19) (incoming : Fin 124 → Bool)
    (steps : ∀ t, allowed t (column t) (incoming t) ∧
      column (nextPhase t) = nextCoefficient t (column t) (incoming t)) (t : Fin 124) :
    (phaseDomains.getD t.val 0).testBit (column t).val = true := by
  have hs := finite_phase_zero column incoming steps
  let k : Fin 3 := ⟨(column 0).val - 1, by omega⟩
  have hk : column 0 = seedAt k := by
    apply Fin.ext
    simp only [seedAt, k]
    omega
  have ht := t.isLt
  have hf := forward_path column incoming steps t.val (by omega)
  rw [phase_val, hk] at hf
  have hb := backward_path k column incoming hk steps (124 - t.val) (by omega)
  have hi : 124 - (124 - t.val) = t.val := by omega
  rw [hi, phase_val] at hb
  exact intersection_domains k t (column t) hf hb

/-- The phase-zero second coefficient is forced into the three stated values. -/
theorem second_column_phase_zero (middle target : Interface 124)
    (column₀ column₁ : Fin 124 → Fin 19)
    (step₀ : ColumnStep U5Cuts.growth (root U5Cuts.growth) middle column₀)
    (step₁ : ColumnStep U5Cuts.growth middle target column₁) :
    (column₁ 0).val = 1 ∨ (column₁ 0).val = 2 ∨ (column₁ 0).val = 3 := by
  exact finite_phase_zero column₁ target.high
    (two_columns_edge middle target column₀ column₁ step₀ step₁)

/-- Every second coefficient of an actual two-column cycle lies in its phase domain. -/
theorem second_column_domains (middle target : Interface 124)
    (column₀ column₁ : Fin 124 → Fin 19)
    (step₀ : ColumnStep U5Cuts.growth (root U5Cuts.growth) middle column₀)
    (step₁ : ColumnStep U5Cuts.growth middle target column₁) :
    ∀ t, (phaseDomains.getD t.val 0).testBit (column₁ t).val = true := by
  exact finite_domains column₁ target.high
    (two_columns_edge middle target column₀ column₁ step₀ step₁)

def domainValues (t : Fin 124) : List Nat :=
  (List.range 19).filter (fun x => (phaseDomains.getD t.val 0).testBit x)

theorem domain_profile :
    (∀ t : Fin 124, 1 ≤ (domainValues t).length ∧ (domainValues t).length ≤ 10) ∧
    ((List.finRange 124).filter (fun t => (domainValues t).length == 1)).length = 37 := by
  decide +kernel

#print axioms two_columns_edge
#print axioms forward_closed
#print axioms second_column_phase_zero
#print axioms second_column_domains
#print axioms domain_profile


/-- Three independently checked two-column cycles, one for each allowed initial value. -/
def witnessRows : List (List Nat) := [
  [1, 6, 12, 4, 9, 9, 9, 1, 2, 4, 8, 15, 11, 8, 16, 10, 0, 1, 6, 13, 5, 10, 1, 3, 4, 8, 17, 14, 4, 5, 11, 2, 4, 5, 10, 0, 1, 2, 5, 10, 0, 0, 9, 9, 1, 2, 5, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 2, 10, 1, 9, 9, 7, 15, 13, 6, 12, 5, 9, 9, 9, 0, 0, 1, 2, 5, 12, 4, 10, 1, 5, 11, 3, 11, 2, 10, 1, 9, 9, 7, 15, 13, 6, 12, 5, 9, 9, 9, 0, 1, 2, 4, 9, 6, 13, 9, 18, 10, 1, 3, 7, 10, 0],
  [2, 7, 15, 7, 14, 9, 9, 1, 2, 4, 8, 15, 11, 8, 16, 10, 0, 1, 6, 13, 5, 10, 1, 3, 4, 8, 17, 14, 4, 5, 11, 2, 4, 5, 10, 0, 1, 2, 5, 10, 0, 0, 9, 9, 1, 2, 5, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 2, 10, 1, 9, 9, 7, 15, 13, 6, 12, 5, 9, 9, 9, 0, 0, 1, 2, 5, 12, 4, 10, 1, 5, 11, 3, 11, 2, 10, 1, 9, 9, 7, 15, 13, 6, 12, 5, 9, 9, 9, 0, 1, 2, 4, 9, 6, 13, 9, 18, 10, 1, 3, 7, 10, 1],
  [3, 8, 16, 8, 17, 14, 9, 1, 2, 4, 8, 15, 11, 8, 16, 10, 0, 1, 6, 13, 5, 10, 1, 3, 4, 8, 17, 14, 4, 5, 11, 2, 4, 5, 10, 0, 1, 2, 5, 10, 0, 0, 9, 9, 1, 2, 5, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 3, 11, 2, 10, 1, 9, 9, 7, 15, 13, 6, 12, 5, 9, 9, 9, 0, 0, 1, 2, 5, 12, 4, 10, 1, 5, 11, 3, 11, 2, 10, 1, 9, 9, 7, 15, 13, 6, 12, 5, 9, 9, 9, 0, 1, 2, 4, 9, 6, 13, 9, 18, 10, 1, 3, 7, 10, 1]
]

def witnessIncomingRows : List (List Nat) := [
  [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1],
  [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1]
]

theorem first_bounds : ∀ t : Fin 124, 0 < first t ∧ first t < 19 := by
  decide +kernel

theorem witness_bounds : ∀ (k : Fin 3) (t : Fin 124),
    ((witnessRows.getD k.val []).getD t.val 0) < 19 := by
  decide +kernel

def witnessFirstColumn (t : Fin 124) : Fin 19 := ⟨first t, (first_bounds t).2⟩

def witnessColumn (k : Fin 3) (t : Fin 124) : Fin 19 :=
  ⟨(witnessRows.getD k.val []).getD t.val 0, witness_bounds k t⟩

def witnessIncoming (k : Fin 3) (t : Fin 124) : Bool :=
  (witnessIncomingRows.getD k.val []).getD t.val 0 == 1

def witnessMiddle (k : Fin 3) : Interface 124 :=
  { low := fun t => first t / 10 == 1
    high := fun t => highAfter (witnessColumn k t) (witnessIncoming k t) == 1
    lag := fun t => ⟨(first t + highAfter (witnessColumn k t) (witnessIncoming k t)) % 10,
      Nat.mod_lt _ (by decide)⟩ }

def witnessTarget (k : Fin 3) : Interface 124 :=
  { low := fun t => ((witnessColumn k t).val + first t / 10) / 10 == 1
    high := witnessIncoming k
    lag := fun t => ⟨((witnessColumn k t).val + carry (witnessIncoming k t)) % 10,
      Nat.mod_lt _ (by decide)⟩ }

/-- Both physical steps are checked in ordinary decimal quotient/remainder semantics. -/
theorem witness_steps : ∀ k : Fin 3,
    ColumnStep U5Cuts.growth (root U5Cuts.growth) (witnessMiddle k) witnessFirstColumn ∧
    ColumnStep U5Cuts.growth (witnessMiddle k) (witnessTarget k) (witnessColumn k) := by
  unfold ColumnStep LocalDecimal
  decide +kernel

theorem witness_initial : ∀ k : Fin 3, witnessColumn k 0 = seedAt k := by
  decide +kernel

/-- Each supplied example is a positive-root path of exactly two columns. -/
theorem witness_reachable (k : Fin 3) :
    Reachable U5Cuts.growth 2 (witnessTarget k) := by
  have hfirst : Reachable U5Cuts.growth 1 (witnessMiddle k) :=
    Reachable.append witnessFirstColumn Reachable.zero (witness_steps k).1
      (by intro _ t; exact (first_bounds t).1)
  exact Reachable.append (witnessColumn k) hfirst (witness_steps k).2 (by intro h; omega)

/-- The initial second-column values 1, 2, and 3 are exactly realizable at width two. -/
theorem phase_zero_iff (s : Fin 19) :
    (∃ middle target : Interface 124, ∃ column₀ column₁ : Fin 124 → Fin 19,
      ColumnStep U5Cuts.growth (root U5Cuts.growth) middle column₀ ∧
      ColumnStep U5Cuts.growth middle target column₁ ∧ column₁ 0 = s) ↔
      s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by
  constructor
  · rintro ⟨middle, target, column₀, column₁, step₀, step₁, hs⟩
    have h := second_column_phase_zero middle target column₀ column₁ step₀ step₁
    simpa only [hs] using h
  · intro hs
    let k : Fin 3 := ⟨s.val - 1, by omega⟩
    have hk : seedAt k = s := by
      apply Fin.ext
      simp only [seedAt, k]
      omega
    exact ⟨witnessMiddle k, witnessTarget k, witnessFirstColumn, witnessColumn k,
      (witness_steps k).1, (witness_steps k).2, (witness_initial k).trans hk⟩

#print axioms witness_steps
#print axioms witness_reachable
#print axioms phase_zero_iff

end U5SecondColumn
