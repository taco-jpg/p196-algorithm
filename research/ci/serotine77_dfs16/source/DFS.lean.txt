import P196.K1WindowRetention.Horizon
import Init.Data.UInt.Lemmas

/-!
SOURCE-ONLY PROOF ATTEMPT. No compiler, replay or imported audit has run.
Literal finite-prefix control model of Search::dfs and main's initial
feasible test in kinkdfs_mask.cpp, blob
e84723cbd3d0d0c4321701227a2d623895af86e6.
Fuel equals freeWidth - assigned at entry. Prefix congruence accounts for
stale mutable suffix values. Last-digit parity and the initial feasible
check remain present, including for a full prefix.
UInt64 addition retains wrap. Zero-based exclusion requires no-wrap.
C++ runtime completion, signed arithmetic, offset coverage, word-mask
equivalence, physical lattice realization and original196 remain separate.
-/

namespace P196.K1WindowRetention.DFS
set_option autoImplicit false
set_option Elab.async false

def PrefixEq (assigned : Nat) (left right : Row) : Prop :=
  ∀ i, i < assigned → left i = right i

def putDigit (digits : Row) (assigned digit : Nat) : Row :=
  fun i => if i = assigned then digit else digits i

def choiceAllowed (E : Program) (assigned digit : Nat) : Prop :=
  if assigned + 1 = E.freeWidth ∧ isOdd E.initialLength = true
  then digit % 2 = 0 else True

instance (E : Program) (assigned digit : Nat) :
    Decidable (choiceAllowed E assigned digit) := by
  unfold choiceAllowed
  infer_instance

def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumBelow n f + f n

theorem sumBelow_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumBelow n f = sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumBelow, sumBelow, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumBelow_term_le {n i : Nat} {f : Nat → Nat} (hi : i < n) :
    f i ≤ sumBelow n f := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases heq : i = n
      · subst i
        simp only [sumBelow]
        omega
      · have hiprev : i < n := by omega
        have hprev := ih hiprev
        simp only [sumBelow]
        omega

theorem sumBelow_le {n bound : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ bound) : sumBelow n f ≤ n * bound := by
  induction n with
  | zero => simp only [sumBelow, Nat.zero_mul, Nat.le_refl]
  | succ n ih =>
      have hprev := ih (fun i hi => h i (by omega))
      have hlast := h n (by omega)
      rw [sumBelow, Nat.succ_mul]
      exact Nat.add_le_add hprev hlast

theorem prefixEq_put {assigned digit : Nat} {left right : Row}
    (h : PrefixEq assigned left right) :
    PrefixEq (assigned + 1) (putDigit left assigned digit)
      (putDigit right assigned digit) := by
  intro i hi
  by_cases heq : i = assigned
  · simp only [putDigit, if_pos heq]
  · simp only [putDigit, if_neg heq]
    exact h i (by omega)

/-- Unassigned suffix restoration is unnecessary for feasible. -/
theorem feasible_eq_of_prefixEq {E : Program} {assigned H : Nat}
    {left right : Row} (h : PrefixEq assigned left right) :
    feasible E assigned H left = feasible E assigned H right := by
  have hraw : initialRaw E assigned left = initialRaw E assigned right := by
    funext j
    by_cases hlow : j < 10
    · simp only [initialRaw, if_pos hlow]
    · by_cases hfixed : j - 10 < assigned
      · simp only [initialRaw, if_neg hlow, if_pos hfixed, h (j - 10) hfixed]
      · simp only [initialRaw, if_neg hlow, if_neg hfixed]
  have hmask : initialMask E assigned left = initialMask E assigned right := by
    funext j
    simp only [initialMask, hraw]
  simp only [feasible, hmask]

theorem prefixFits_put {E : Program} {assigned : Nat} {digits X : Row}
    (hfit : PrefixFits E assigned digits X) (ha : assigned < E.freeWidth) :
    PrefixFits E (assigned + 1) (putDigit digits assigned (X (10 + assigned))) X := by
  refine { assignedBound := by omega
           values := hfit.values
           frozen := hfit.frozen
           centreEven := hfit.centreEven
           fixed := ?_ }
  intro i hi
  by_cases heq : i = assigned
  · subst i
    simp only [putDigit, if_pos rfl, ite_true]
  · have hprev := hfit.fixed i (by omega)
    simpa only [putDigit, if_neg heq] using hprev

theorem fitting_choice_allowed {E : Program} {assigned : Nat} {digits X : Row}
    (hfit : PrefixFits E assigned digits X) (_ha : assigned < E.freeWidth) :
    choiceAllowed E assigned (X (10 + assigned)) := by
  by_cases hlast : assigned + 1 = E.freeWidth ∧ isOdd E.initialLength = true
  · have hi : 10 + assigned = window E - 1 := by
      unfold window
      omega
    simpa only [choiceAllowed, if_pos hlast, hi] using hfit.centreEven hlast.2
  · simp only [choiceAllowed, if_neg hlast]

/-- After entering dfs, its caller has already checked feasible.
remaining = freeWidth - assigned on every actual call. -/
def dfsLeaves (E : Program) (H : Nat) : Nat → Nat → Row → Nat
  | 0, _, _ => 1
  | remaining + 1, assigned, digits =>
      sumBelow (2 * E.base - 1) fun d =>
        if choiceAllowed E assigned d then
          if feasible E (assigned + 1) H (putDigit digits assigned d) = true
          then dfsLeaves E H remaining (assigned + 1) (putDigit digits assigned d)
          else 0
        else 0

/-- main checks feasible even when the provided prefix is already full. -/
def searchLeaves (E : Program) (H assigned : Nat) (digits : Row) : Nat :=
  if feasible E assigned H digits = true
  then dfsLeaves E H (E.freeWidth - assigned) assigned digits
  else 0

theorem dfsLeaves_eq_of_prefixEq {E : Program} {H remaining assigned : Nat}
    {left right : Row} (h : PrefixEq assigned left right) :
    dfsLeaves E H remaining assigned left = dfsLeaves E H remaining assigned right := by
  induction remaining generalizing assigned left right with
  | zero => rfl
  | succ remaining ih =>
      simp only [dfsLeaves]
      apply sumBelow_congr
      intro d _hd
      have hchild := prefixEq_put (digit := d) h
      have hkeep := feasible_eq_of_prefixEq (E := E) (H := H) hchild
      have hrec := ih hchild
      rw [hkeep, hrec]

/-- Retention refers to feasible only; no accepted DFS result is assumed. -/
theorem dfsLeaves_lower_of_retained {E : Program} {H remaining assigned : Nat}
    {digits X : Row} (hb : 2 ≤ E.base)
    (hret : ∀ a ds, PrefixFits E a ds X → feasible E a H ds = true)
    (hfit : PrefixFits E assigned digits X)
    (hend : assigned + remaining = E.freeWidth) :
    1 ≤ dfsLeaves E H remaining assigned digits := by
  induction remaining generalizing assigned digits with
  | zero => exact Nat.le_refl 1
  | succ remaining ih =>
      have ha : assigned < E.freeWidth := by omega
      let d := X (10 + assigned)
      have hd : d < 2 * E.base - 1 := by
        have hvalue := hfit.values (10 + assigned) (by unfold window; omega)
        dsimp only [d]
        omega
      have hfit' : PrefixFits E (assigned + 1) (putDigit digits assigned d) X :=
        prefixFits_put hfit ha
      have hkeep := hret (assigned + 1) (putDigit digits assigned d) hfit'
      have hallowed : choiceAllowed E assigned d := fitting_choice_allowed hfit ha
      have hchild : 1 ≤
          dfsLeaves E H remaining (assigned + 1) (putDigit digits assigned d) :=
        ih hfit' (by omega)
      let f : Nat → Nat := fun v =>
        if choiceAllowed E assigned v then
          if feasible E (assigned + 1) H (putDigit digits assigned v) = true
          then dfsLeaves E H remaining (assigned + 1) (putDigit digits assigned v)
          else 0
        else 0
      change 1 ≤ sumBelow (2 * E.base - 1) f
      calc
        1 ≤ f d := by
          simpa only [f, if_pos hallowed, if_pos hkeep] using hchild
        _ ≤ sumBelow (2 * E.base - 1) f := sumBelow_term_le hd

theorem searchLeaves_lower_of_retained {E : Program} {H assigned : Nat}
    {digits X : Row} (hb : 2 ≤ E.base)
    (hret : ∀ a ds, PrefixFits E a ds X → feasible E a H ds = true)
    (hfit : PrefixFits E assigned digits X) :
    1 ≤ searchLeaves E H assigned digits := by
  rw [searchLeaves, if_pos (hret assigned digits hfit)]
  apply dfsLeaves_lower_of_retained hb hret hfit
  have ha := hfit.assignedBound
  omega

/-- Uses every future lattice/carry/growth premise of Horizon unchanged. -/
theorem searchLeaves_lower_of_concrete
    {E : Program} {assigned H : Nat} {digits : Row} {X : Nat → Row}
    (hH : 1 ≤ H) (hfirst : FrameLegal (frame E 0))
    (hfit : PrefixFits E assigned digits (X 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hstep : ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1))) :
    1 ≤ searchLeaves E H assigned digits := by
  apply searchLeaves_lower_of_retained hfirst.baseLower ?_ hfit
  intro a ds hfit'
  exact (feasible_of_concrete_continuation hH hfirst hfit' hlegal hstep).1

theorem dfsLeaves_le_power (E : Program) (H remaining assigned : Nat) (digits : Row) :
    dfsLeaves E H remaining assigned digits ≤ (2 * E.base - 1) ^ remaining := by
  induction remaining generalizing assigned digits with
  | zero => simp only [dfsLeaves, Nat.pow_zero, Nat.le_refl]
  | succ remaining ih =>
      let f : Nat → Nat := fun d =>
        if choiceAllowed E assigned d then
          if feasible E (assigned + 1) H (putDigit digits assigned d) = true
          then dfsLeaves E H remaining (assigned + 1) (putDigit digits assigned d)
          else 0
        else 0
      have hbranch : ∀ d, d < 2 * E.base - 1 →
          f d ≤ (2 * E.base - 1) ^ remaining := by
        intro d _hd
        by_cases ha : choiceAllowed E assigned d
        · by_cases hf : feasible E (assigned + 1) H (putDigit digits assigned d) = true
          · simpa only [f, if_pos ha, if_pos hf] using
              ih (assigned := assigned + 1) (digits := putDigit digits assigned d)
          · simp only [f, if_pos ha, if_neg hf, Nat.zero_le]
        · simp only [f, if_neg ha, Nat.zero_le]
      change sumBelow (2 * E.base - 1) f ≤ (2 * E.base - 1) ^ (remaining + 1)
      have hsum := sumBelow_le hbranch
      simpa only [Nat.pow_succ, Nat.mul_comm] using hsum

theorem searchLeaves_le_power (E : Program) (H assigned : Nat) (digits : Row) :
    searchLeaves E H assigned digits ≤ (2 * E.base - 1) ^ (E.freeWidth - assigned) := by
  by_cases hf : feasible E assigned H digits = true
  · simpa only [searchLeaves, if_pos hf] using
      dfsLeaves_le_power E H (E.freeWidth - assigned) assigned digits
  · simp only [searchLeaves, if_neg hf, Nat.zero_le]

def sumBelow64 : Nat → (Nat → UInt64) → UInt64
  | 0, _ => 0
  | n + 1, f => sumBelow64 n f + f n

theorem sumBelow64_refines {n : Nat} {f : Nat → UInt64} {g : Nat → Nat}
    (h : ∀ i, i < n → f i = UInt64.ofNat (g i)) :
    sumBelow64 n f = UInt64.ofNat (sumBelow n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumBelow64, sumBelow, ih (fun i hi => h i (by omega)),
        h n (by omega), UInt64.ofNat_add]

/-- Same branch order and choices, with unsigned modular leaf addition. -/
def dfsLeaves64 (E : Program) (H : Nat) : Nat → Nat → Row → UInt64
  | 0, _, _ => 1
  | remaining + 1, assigned, digits =>
      sumBelow64 (2 * E.base - 1) fun d =>
        if choiceAllowed E assigned d then
          if feasible E (assigned + 1) H (putDigit digits assigned d) = true
          then dfsLeaves64 E H remaining (assigned + 1) (putDigit digits assigned d)
          else 0
        else 0

def searchLeaves64 (E : Program) (H assigned : Nat) (digits : Row) : UInt64 :=
  if feasible E assigned H digits = true
  then dfsLeaves64 E H (E.freeWidth - assigned) assigned digits
  else 0

theorem dfsLeaves64_eq (E : Program) (H remaining assigned : Nat) (digits : Row) :
    dfsLeaves64 E H remaining assigned digits =
      UInt64.ofNat (dfsLeaves E H remaining assigned digits) := by
  induction remaining generalizing assigned digits with
  | zero => rfl
  | succ remaining ih =>
      simp only [dfsLeaves64, dfsLeaves]
      apply sumBelow64_refines
      intro d _hd
      by_cases ha : choiceAllowed E assigned d
      · by_cases hf : feasible E (assigned + 1) H (putDigit digits assigned d) = true
        · simp only [if_pos ha, if_pos hf]
          exact ih (assigned + 1) (putDigit digits assigned d)
        · simp only [if_pos ha, if_neg hf]
          rfl
      · simp only [if_neg ha]
        rfl

theorem searchLeaves64_eq (E : Program) (H assigned : Nat) (digits : Row) :
    searchLeaves64 E H assigned digits = UInt64.ofNat (searchLeaves E H assigned digits) := by
  by_cases hf : feasible E assigned H digits = true
  · simp only [searchLeaves64, searchLeaves, if_pos hf]
    exact dfsLeaves64_eq E H (E.freeWidth - assigned) assigned digits
  · simp only [searchLeaves64, searchLeaves, if_neg hf]
    rfl

theorem searchLeaves64_toNat (E : Program) (H assigned : Nat) (digits : Row) :
    (searchLeaves64 E H assigned digits).toNat =
      searchLeaves E H assigned digits % UInt64.size := by
  rw [searchLeaves64_eq]
  exact UInt64.toNat_ofNat'

theorem searchLeaves64_zero_iff_of_bound {E : Program} {H assigned : Nat} {digits : Row}
    (hbound : searchLeaves E H assigned digits < UInt64.size) :
    (searchLeaves64 E H assigned digits).toNat = 0 ↔ searchLeaves E H assigned digits = 0 := by
  rw [searchLeaves64_eq, UInt64.toNat_ofNat_of_lt' hbound]

theorem searchLeaves_no_wrap_of_power_bound {E : Program} {H assigned : Nat} {digits : Row}
    (hpower : (2 * E.base - 1) ^ (E.freeWidth - assigned) < UInt64.size) :
    searchLeaves E H assigned digits < UInt64.size :=
  Nat.lt_of_le_of_lt (searchLeaves_le_power E H assigned digits) hpower

theorem searchLeaves64_ne_zero_of_concrete
    {E : Program} {assigned H : Nat} {digits : Row} {X : Nat → Row}
    (hH : 1 ≤ H) (hfirst : FrameLegal (frame E 0))
    (hfit : PrefixFits E assigned digits (X 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hstep : ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1)))
    (hbound : searchLeaves E H assigned digits < UInt64.size) :
    (searchLeaves64 E H assigned digits).toNat ≠ 0 := by
  have hpos := searchLeaves_lower_of_concrete hH hfirst hfit hlegal hstep
  intro hz
  have hzero := (searchLeaves64_zero_iff_of_bound hbound).1 hz
  omega

/-- Zero excludes only this represented class and only under no-wrap.
No ordinary196 or periodic-lattice realization is inferred. -/
theorem zero_report_excludes_concrete
    {E : Program} {assigned H : Nat} {digits : Row}
    (hH : 1 ≤ H) (hfirst : FrameLegal (frame E 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hbound : searchLeaves E H assigned digits < UInt64.size)
    (hzero : (searchLeaves64 E H assigned digits).toNat = 0) :
    ¬ ∃ X : Nat → Row, PrefixFits E assigned digits (X 0) ∧
      ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1)) := by
  intro hex
  obtain ⟨X, hfit, hstep⟩ := hex
  exact searchLeaves64_ne_zero_of_concrete hH hfirst hfit hlegal hstep hbound hzero

#print axioms feasible_eq_of_prefixEq
#print axioms prefixFits_put
#print axioms fitting_choice_allowed
#print axioms dfsLeaves_eq_of_prefixEq
#print axioms dfsLeaves_lower_of_retained
#print axioms searchLeaves_lower_of_retained
#print axioms searchLeaves_lower_of_concrete
#print axioms dfsLeaves_le_power
#print axioms searchLeaves_le_power
#print axioms dfsLeaves64_eq
#print axioms searchLeaves64_eq
#print axioms searchLeaves64_toNat
#print axioms searchLeaves64_zero_iff_of_bound
#print axioms searchLeaves_no_wrap_of_power_bound
#print axioms searchLeaves64_ne_zero_of_concrete
#print axioms zero_report_excludes_concrete

end P196.K1WindowRetention.DFS
