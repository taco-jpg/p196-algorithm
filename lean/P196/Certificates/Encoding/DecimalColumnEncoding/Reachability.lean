import P196.Certificates.Encoding.DecimalColumnEncoding.Basic

/-!
An appended exterior column with cyclic temporal indexing.  The relation uses
ordinary decimal quotients and remainders; its five-bit formulation is equivalent.
No concrete inductive invariant or unreachable target is asserted here.
-/

namespace DecimalColumnReachability

open DecimalColumnEncoding

def coeffBV (x : Fin 19) : BitVec 5 := BitVec.ofNat 5 x.val
def digitBV (x : Fin 10) : BitVec 5 := BitVec.ofNat 5 x.val

@[simp] theorem coeffBV_toNat (x : Fin 19) : (coeffBV x).toNat = x.val := by
  simp [coeffBV, Nat.mod_eq_of_lt (show x.val < 2^5 by have := x.isLt; omega)]

@[simp] theorem digitBV_toNat (x : Fin 10) : (digitBV x).toNat = x.val := by
  simp [digitBV, Nat.mod_eq_of_lt (show x.val < 2^5 by have := x.isLt; omega)]

theorem small_add_exact (x a b : BitVec 5) (ha : a.toNat < 10) (hb : b.toNat < 10) :
    x = a + b ↔ x.toNat = a.toNat + b.toNat := by
  have hsum : a.toNat + b.toNat < 2^5 := by omega
  constructor
  · intro h
    rw [h, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum, h]

def LocalEncoded (x y : Fin 19) (ci co di dn growth : Bool) (rin rout : Fin 10) : Prop :=
  let lo := residue x ci co
  let hi := residue x dn di
  lo.toNat ≤ 9 ∧ hi.toNat ≤ 9 ∧
  (growth = true → digitBV rout = hi) ∧
  coeffBV y = lo + (if growth then digitBV rin else hi)

def LocalDecimal (x y : Fin 19) (ci co di dn growth : Bool) (rin rout : Fin 10) : Prop :=
  (x.val + carry ci) / 10 = carry co ∧
  (x.val + carry dn) / 10 = carry di ∧
  (growth = true → rout.val = (x.val + carry dn) % 10) ∧
  y.val = (x.val + carry ci) % 10 +
    (if growth then rin.val else (x.val + carry dn) % 10)

theorem local_iff (x y : Fin 19) (ci co di dn growth : Bool) (rin rout : Fin 10) :
    LocalEncoded x y ci co di dn growth rin rout ↔
      LocalDecimal x y ci co di dn growth rin rout := by
  constructor
  · rintro ⟨hl, hh, hr, hy⟩
    have hld := residue_is_decimal_digit x ci co hl
    have hhd := residue_is_decimal_digit x dn di hh
    refine ⟨(residue_valid_iff x ci co).mp hl,
      (residue_valid_iff x dn di).mp hh, ?_, ?_⟩
    · intro hg
      have h := congrArg BitVec.toNat (hr hg)
      simpa only [digitBV_toNat, hhd] using h
    · have hb : (if growth then digitBV rin else residue x dn di).toNat < 10 := by
        cases growth <;> simp only [Bool.false_eq_true, ↓reduceIte,
          Bool.true_eq, digitBV_toNat] <;> omega
      have h := (small_add_exact (coeffBV y) (residue x ci co)
        (if growth then digitBV rin else residue x dn di) (by omega) hb).mp hy
      cases growth <;> simpa only [Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, coeffBV_toNat, digitBV_toNat, hld, hhd] using h
  · rintro ⟨hl, hh, hr, hy⟩
    have hlv := (residue_valid_iff x ci co).mpr hl
    have hhv := (residue_valid_iff x dn di).mpr hh
    have hld := residue_is_decimal_digit x ci co hlv
    have hhd := residue_is_decimal_digit x dn di hhv
    refine ⟨hlv, hhv, ?_, ?_⟩
    · intro hg
      apply BitVec.eq_of_toNat_eq
      simpa only [digitBV_toNat, hhd] using hr hg
    · have hb : (if growth then digitBV rin else residue x dn di).toNat < 10 := by
        cases growth <;> simp only [Bool.false_eq_true, ↓reduceIte,
          Bool.true_eq, digitBV_toNat] <;> omega
      apply (small_add_exact (coeffBV y) (residue x ci co)
        (if growth then digitBV rin else residue x dn di) (by omega) hb).mpr
      cases growth <;> simpa only [Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, coeffBV_toNat, digitBV_toNat, hld, hhd] using hy

structure Interface (period : Nat) where
  low : Fin period → Bool
  high : Fin period → Bool
  lag : Fin period → Fin 10

def nextPhase (t : Fin period) : Fin period :=
  ⟨(t.val + 1) % period, Nat.mod_lt _ (by have := t.isLt; omega)⟩

def ColumnStep (growth : Fin period → Bool) (source target : Interface period)
    (column : Fin period → Fin 19) : Prop :=
  ∀ t, LocalDecimal (column t) (column (nextPhase t))
    (source.low t) (target.low t) (source.high t) (target.high t)
    (growth t) (source.lag t) (target.lag t)

def EncodedColumnStep (growth : Fin period → Bool) (source target : Interface period)
    (column : Fin period → Fin 19) : Prop :=
  ∀ t, LocalEncoded (column t) (column (nextPhase t))
    (source.low t) (target.low t) (source.high t) (target.high t)
    (growth t) (source.lag t) (target.lag t)

theorem column_step_iff (growth : Fin period → Bool) (source target : Interface period)
    (column : Fin period → Fin 19) :
    EncodedColumnStep growth source target column ↔ ColumnStep growth source target column := by
  constructor <;> intro h t
  · exact (local_iff _ _ _ _ _ _ _ _ _).mp (h t)
  · exact (local_iff _ _ _ _ _ _ _ _ _).mpr (h t)

def root (growth : Fin period → Bool) : Interface period :=
  ⟨fun _ => false, growth, fun _ => ⟨1, by decide⟩⟩

/-- The width index is the number of appended exterior coefficient columns. -/
inductive Reachable (growth : Fin period → Bool) : Nat → Interface period → Prop
  | zero : Reachable growth 0 (root growth)
  | append {width source target} (column : Fin period → Fin 19)
      (previous : Reachable growth width source)
      (step : ColumnStep growth source target column)
      (positive_first : width = 0 → ∀ t, 0 < (column t).val) :
      Reachable growth (width + 1) target

theorem invariant_of_reachable (growth : Fin period → Bool)
    (invariant : Bool → Interface period → Prop)
    (initial : invariant false (root growth))
    (preserved : ∀ started source target column,
      invariant started source → ColumnStep growth source target column →
      (started = false → ∀ t, 0 < (column t).val) → invariant true target)
    {width state} (h : Reachable growth width state) :
    invariant (decide (0 < width)) state := by
  induction h with
  | zero => exact initial
  | @append width source target column previous step positive_first ih =>
    have hp : decide (0 < width) = false → ∀ t, 0 < (column t).val := by
      intro hz
      have hw : width = 0 := by
        have hn : ¬ 0 < width := of_decide_eq_false hz
        omega
      exact positive_first hw
    simpa only [Nat.zero_lt_succ, decide_true] using preserved _ _ _ _ ih step hp

theorem target_unreachable (growth : Fin period → Bool)
    (invariant : Bool → Interface period → Prop)
    (initial : invariant false (root growth))
    (preserved : ∀ started source target column,
      invariant started source → ColumnStep growth source target column →
      (started = false → ∀ t, 0 < (column t).val) → invariant true target)
    (target : Interface period) (excluded : ¬ invariant true target)
    (width : Nat) (positive_width : 0 < width) :
    ¬ Reachable growth width target := by
  intro h
  have hi := invariant_of_reachable growth invariant initial preserved h
  apply excluded
  simpa only [positive_width, decide_true] using hi

#print axioms local_iff
#print axioms column_step_iff
#print axioms invariant_of_reachable
#print axioms target_unreachable

end DecimalColumnReachability
