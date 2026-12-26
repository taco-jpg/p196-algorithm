import Std
import P196.Obstructions.UniformTargets.ExtremeUniformIsolation10.Main

/-!
# Extreme uniform targets: all radices and all temporal words

The all-base extension of `lean/P196/Obstructions/UniformTargets/ExtremeUniformIsolation10/Main.lean`, formalizing
the unique-predecessor portion of `results/obstructions/absorbing-lattices/all-base-extreme-uniform-isolation.md`.
This uses the exact column equations of that module, with the radix exposed.
The separate physical-root reachability claim is not asserted here.
-/
namespace P196.PaperExtremeIsolation

abbrev Triple := Nat × Nat × Nat

def next (b c : Nat) (g : Bool) (e : Triple) : Nat :=
  (e.1 + e.2.1) % b + (if g then e.2.2 else (e.1 + c) % b)

def Admissible (b L c Y : Nat) (g : Bool) (e : Triple) : Prop :=
  e.1 ≤ 2 * b - 2 ∧ e.2.1 ≤ 1 ∧ (e.1 + e.2.1) / b = L ∧
    (if g then (e.1 + c) % b = Y ∧ e.2.2 < b else e.2.2 = 0)

def Trace (b L c Y : Nat) : List Bool → List Triple → Nat → Nat → Prop
  | [], [], x, z => x = z
  | g :: gs, e :: es, x, z =>
      e.1 = x ∧ Admissible b L c Y g e ∧ Trace b L c Y gs es (next b c g e) z
  | _, _, _, _ => False

def zeroTrace (gs : List Bool) : List Triple := gs.map fun _ => (0, 0, 0)
def topTrace (b : Nat) (gs : List Bool) : List Triple :=
  gs.map fun g => (2 * b - 2, 1, if g then b - 1 else 0)

theorem zero_local (b : Nat) (hb : 2 ≤ b) (g : Bool) (e : Triple)
    (h : Admissible b 0 0 0 g e) :
    e.1 ≤ next b 0 g e ∧
      (next b 0 g e ≤ e.1 → e = (0, 0, 0)) := by
  obtain ⟨x, l, y⟩ := e
  obtain ⟨hx, hl, hd, hg⟩ := h
  dsimp at hx hl hd hg
  have hlt : x + l < b := (Nat.div_eq_zero_iff_lt (by omega)).1 hd
  have hxlt : x < b := by omega
  cases g with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hg
    simp only [next, Nat.add_zero, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hxlt, Bool.false_eq_true, ↓reduceIte]
    constructor
    · omega
    · intro hh; have h0 : x = 0 ∧ l = 0 ∧ y = 0 := by omega
      rcases h0 with ⟨rfl, rfl, rfl⟩; rfl
  | true =>
    simp only [Nat.add_zero, Bool.true_eq, ↓reduceIte,
      Nat.mod_eq_of_lt hxlt] at hg
    obtain ⟨rfl, hy⟩ := hg
    simp only [Nat.zero_add] at hlt
    simp only [next, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hlt,
      Bool.true_eq, ↓reduceIte]
    constructor
    · omega
    · intro hh; have h0 : l = 0 ∧ y = 0 := by omega
      rcases h0 with ⟨rfl, rfl⟩; rfl

theorem top_local (b : Nat) (hb : 2 ≤ b) (g : Bool) (e : Triple)
    (h : Admissible b 1 1 (b - 1) g e) :
    next b 1 g e ≤ e.1 ∧
      (e.1 ≤ next b 1 g e → e = (2 * b - 2, 1, if g then b - 1 else 0)) := by
  obtain ⟨x, l, y⟩ := e
  obtain ⟨hx, hl, hd, hg⟩ := h
  dsimp at hx hl hd hg
  have hge : b ≤ x + l := by
    have hh := ((Nat.div_eq_iff (show 0 < b by omega)).1 hd).1
    simpa using hh
  have hd' : (x + 1) / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm := Nat.mod_add_div (x + l) b
  have hm' := Nat.mod_add_div (x + 1) b
  simp only [hd, Nat.mul_one] at hm
  simp only [hd', Nat.mul_one] at hm'
  cases g with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hg
    simp only [next, Bool.false_eq_true, ↓reduceIte]
    constructor
    · omega
    · intro hh
      have he : x = 2 * b - 2 ∧ l = 1 ∧ y = 0 := by omega
      rcases he with ⟨rfl, rfl, rfl⟩; rfl
  | true =>
    simp only [Bool.true_eq, ↓reduceIte] at hg
    obtain ⟨hycol, hy⟩ := hg
    simp only [next, Bool.true_eq, ↓reduceIte]
    constructor
    · omega
    · intro hh
      have he : x = 2 * b - 2 ∧ l = 1 ∧ y = b - 1 := by omega
      rcases he with ⟨rfl, rfl, rfl⟩; rfl

private theorem zero_mono (b : Nat) (hb : 2 ≤ b) :
    ∀ (gs : List Bool) (tr : List Triple) (x z : Nat),
      Trace b 0 0 0 gs tr x z → x ≤ z ∧ (z ≤ x → tr = zeroTrace gs)
  | [], [], x, z, h => by
      change x = z at h; subst z
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h
  | g :: gs, e :: es, x, z, h => by
      obtain ⟨hx, he, ht⟩ := h
      obtain ⟨hl, hc⟩ := zero_local b hb g e he
      obtain ⟨hi, ht'⟩ := zero_mono b hb gs es _ z ht
      refine ⟨by omega, ?_⟩
      intro hzx
      have hcanon := hc (by omega)
      have hrest := ht' (by omega)
      simp only [zeroTrace, List.map_cons]
      change e :: es = (0, 0, 0) :: zeroTrace gs
      rw [hcanon, hrest]

private theorem top_mono (b : Nat) (hb : 2 ≤ b) :
    ∀ (gs : List Bool) (tr : List Triple) (x z : Nat),
      Trace b 1 1 (b - 1) gs tr x z → z ≤ x ∧ (x ≤ z → tr = topTrace b gs)
  | [], [], x, z, h => by
      change x = z at h; subst z
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h
  | g :: gs, e :: es, x, z, h => by
      obtain ⟨hx, he, ht⟩ := h
      obtain ⟨hl, hc⟩ := top_local b hb g e he
      obtain ⟨hi, ht'⟩ := top_mono b hb gs es _ z ht
      refine ⟨by omega, ?_⟩
      intro hzx
      have hcanon := hc (by omega)
      have hrest := ht' (by omega)
      simp only [topTrace, List.map_cons]
      change e :: es = (2 * b - 2, 1, if g then b - 1 else 0) :: topTrace b gs
      rw [hcanon, hrest]

theorem unique_zero_predecessor (b : Nat) (hb : 2 ≤ b)
    (gs : List Bool) (tr : List Triple) (x : Nat)
    (h : Trace b 0 0 0 gs tr x x) : tr = zeroTrace gs :=
  (zero_mono b hb gs tr x x h).2 (Nat.le_refl _)

theorem unique_top_predecessor (b : Nat) (hb : 2 ≤ b)
    (gs : List Bool) (tr : List Triple) (x : Nat)
    (h : Trace b 1 1 (b - 1) gs tr x x) : tr = topTrace b gs :=
  (top_mono b hb gs tr x x h).2 (Nat.le_refl _)

theorem zero_trace_exists (b : Nat) (hb : 2 ≤ b) (gs : List Bool) :
    Trace b 0 0 0 gs (zeroTrace gs) 0 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simpa [Trace, zeroTrace, Admissible, next, show 0 < b by omega] using ih

theorem top_trace_exists (b : Nat) (hb : 2 ≤ b) (gs : List Bool) :
    Trace b 1 1 (b - 1) gs (topTrace b gs) (2 * b - 2) (2 * b - 2) := by
  have he : 2 * b - 2 + 1 = (b - 1) + b * 1 := by omega
  have hdiv : (2 * b - 2 + 1) / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hmod : (2 * b - 2 + 1) % b = b - 1 := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsum : (b - 1) + (b - 1) = 2 * b - 2 := by omega
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simpa [Trace, topTrace, Admissible, next, hdiv, hmod,
      hsum, show b - 1 < b by omega] using ih

/-- The exposed-radix relation specializes to the pre-existing decimal checker. -/
theorem decimal_admissible_iff (L c Y : Nat) (g : Bool) (e : Triple) :
    Admissible 10 L c Y g e ↔ AuditE.ok L c Y g e = true := by
  obtain ⟨x, l, y⟩ := e
  cases g <;> simp [Admissible, AuditE.ok] <;> omega

theorem decimal_trace_iff (L c Y : Nat) :
    ∀ (gs : List Bool) (tr : List Triple) (x z : Nat),
      Trace 10 L c Y gs tr x z ↔ AuditE.walk L c Y gs tr x = some z
  | [], [], x, z => by simp [Trace, AuditE.walk]
  | [], _ :: _, _, _ => by simp [Trace, AuditE.walk]
  | _ :: _, [], _, _ => by simp [Trace, AuditE.walk]
  | g :: gs, e :: es, x, z => by
      simp only [Trace, AuditE.walk]
      split
      · rename_i h
        have he := (decimal_admissible_iff L c Y g e).2 h.2
        have hn : next 10 c g e = AuditE.nxt c g e := rfl
        rw [← hn, ← decimal_trace_iff L c Y gs es _ z]
        exact ⟨fun hh => hh.2.2, fun ht => ⟨h.1, he, ht⟩⟩
      · rename_i h
        constructor
        · intro hh
          exact False.elim (h ⟨hh.1, (decimal_admissible_iff L c Y g e).1 hh.2.1⟩)
        · intro hh
          cases hh

theorem zero_start_for_nonempty (b : Nat) (hb : 2 ≤ b)
    (g : Bool) (gs : List Bool) (tr : List Triple) (x : Nat)
    (h : Trace b 0 0 0 (g :: gs) tr x x) : x = 0 := by
  have hc := unique_zero_predecessor b hb (g :: gs) tr x h
  rw [hc] at h
  exact h.1.symm

theorem top_start_for_nonempty (b : Nat) (hb : 2 ≤ b)
    (g : Bool) (gs : List Bool) (tr : List Triple) (x : Nat)
    (h : Trace b 1 1 (b - 1) (g :: gs) tr x x) : x = 2 * b - 2 := by
  have hc := unique_top_predecessor b hb (g :: gs) tr x h
  rw [hc] at h
  exact h.1.symm

end P196.PaperExtremeIsolation
