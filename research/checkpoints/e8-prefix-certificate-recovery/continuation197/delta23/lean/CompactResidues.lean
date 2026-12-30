import CompactCheck
import P196.Core.OuterCharge

/-!
Residue adapters for the original Rec0Rotation compact operators.
Source only: this module has not been compiled or executed.

The original primitive import at the selected historical commit is
P196.Drafts.Agent120NeutralBandCalibration.A120Base. Its exact source
is 5929c7a0510e646b455e9e3f79a6bd64e71c6d32. No module-name or
compiled-object substitution is asserted for its later canonical path.

The only closed trace decisions below concern the original u=0 donor
port data, not any candidate core or solver result.
-/
namespace Rec0Rotation.CompactResidues
open Agent120.Neutral
open P196.Agent3

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def halfMass (C : List Nat) : Nat := C.sum / 2

def removedLag (t : Nat) (p : W20Spatial.Port) : Nat :=
  if t % 4 = 0 then p.delay else 0

def appendedLag (t : Nat) (p : W20Spatial.Port) : Nat :=
  if t % 4 = 2 then p.delay else 0

def portError (t : Nat) (p : W20Spatial.Port) : Int :=
  (p.lo : Int) - (p.hi : Int) -
    (removedLag t p : Int) + (appendedLag t p : Int)

def affineOffset (u : Nat) : Nat → Int
  | 0 => 0
  | t + 1 => 2 * affineOffset u t + portError t (donorPort u t)

private theorem val_one_sum (C : List Nat) : val 1 C = C.sum := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    simp only [val, List.sum_cons, Nat.one_mul, ih]

private theorem val_ten_mod_nine (C : List Nat) :
    val 10 C % 9 = C.sum % 9 := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    simp only [val, List.sum_cons, Nat.add_mod, Nat.mul_mod,
      show 10 % 9 = 1 by decide, Nat.one_mul, ih, Nat.mod_mod]

private theorem pow_ten_mod_nine (n : Nat) : 10 ^ n % 9 = 1 := by
  simpa only [Nat.pow_mod, show 10 % 9 = 1 by decide, Nat.one_pow]
    using (show (1 : Nat) % 9 = 1 by decide)

/-- This is the original seeded norm_val identity reduced modulo9. -/
theorem norm_mass_mod_nine (C : List Nat) (lo : Nat) :
    ((norm 10 C lo).1.sum + (norm 10 C lo).2) % 9 =
      (C.sum + lo) % 9 := by
  have h := congrArg (fun z : Nat => z % 9) (norm_val 10 C lo)
  simpa only [Nat.add_mod, Nat.mul_mod, pow_ten_mod_nine,
    Nat.one_mul, val_ten_mod_nine, Nat.mod_mod] using h

private theorem sum_pairs (D : List Nat) :
    (pairs D).sum = 2 * D.sum := by
  have h := val_pairs 1 D
  rw [val_one_sum, val_one_sum, val_one_sum, List.sum_reverse] at h
  omega

private theorem half_pairs (D : List Nat) :
    halfMass (pairs D) = D.sum := by
  have h := sum_pairs D
  unfold halfMass
  omega

private theorem length_pairs (D : List Nat) :
    (pairs D).length = D.length := by
  simp only [pairs, List.length_zipWith, List.length_reverse, Nat.min_self]

private theorem step_sum_even (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    (compactStep t p C).sum % 2 = 0 := by
  unfold compactStep
  split <;> first
    | (rw [sum_pairs]; omega)
    | (split <;> rw [sum_pairs] <;> omega)

/-- No even-input premise is needed: halfMass is taken after pairs. -/
theorem compact_step_mass_mod_nine
    (t : Nat) (p : W20Spatial.Port) (C : List Nat)
    (hok : compactOK t p C = true) :
    (halfMass (compactStep t p C) + p.hi + removedLag t p) % 9 =
      (C.sum + p.lo + appendedLag t p) % 9 := by
  have hh := hok
  simp only [compactOK, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hm := norm_mass_mod_nine C p.lo
  rw [hh.1] at hm
  by_cases h0 : t % 4 = 0
  · have h2 : t % 4 ≠ 2 := by omega
    have hd : (norm 10 C p.lo).1.head? = some p.delay := by
      simpa only [h0, ite_true, decide_eq_true_eq] using hh.2
    cases hn : (norm 10 C p.lo).1 with
    | nil => simp [hn] at hd
    | cons x xs =>
      have hx : x = p.delay := by
        simpa only [hn, List.head?_cons, Option.some.injEq] using hd
      subst x
      simp only [hn, List.sum_cons] at hm
      simp only [compactStep, if_pos h0, hn, List.tail_cons, half_pairs,
        removedLag, appendedLag, if_pos h0, if_neg h2, Nat.add_zero]
      omega
  · by_cases he : t % 2 = 0
    · have h2 : t % 4 = 2 := by omega
      simp only [compactStep, if_neg h0, if_pos he, half_pairs,
        List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
        removedLag, appendedLag, if_neg h0, if_pos h2]
      omega
    · have h2 : t % 4 ≠ 2 := by omega
      simpa only [compactStep, if_neg h0, if_neg he, half_pairs,
        removedLag, appendedLag, if_neg h0, if_neg h2, Nat.add_zero] using hm

theorem compact_step_half_residue
    (t : Nat) (p : W20Spatial.Port) (C : List Nat)
    (hok : compactOK t p C = true) (heven : C.sum % 2 = 0) :
    ((halfMass (compactStep t p C) : Int) -
      2 * (halfMass C : Int) - portError t p) % 9 = 0 := by
  have h := compact_step_mass_mod_nine t p C hok
  have hm : C.sum = 2 * halfMass C := by
    unfold halfMass
    omega
  unfold portError
  rw [hm] at h
  omega

private theorem run_sum_even (u : Nat) (C : List Nat) (t : Nat)
    (ht : 0 < t) :
    (compactRun u C t).1.sum % 2 = 0 := by
  cases t with
  | zero => omega
  | succ t =>
    change (compactStep t (donorPort u t) (compactRun u C t).1).sum % 2 = 0
    exact step_sum_even _ _ _

/-- The exact time-dependent trace error remains explicit. -/
theorem compact_run_mass_residue (u : Nat) (C : List Nat) (t : Nat)
    (heven : C.sum % 2 = 0) (hok : (compactRun u C t).2 = true) :
    ((halfMass (compactRun u C t).1 : Int) -
      ((2 ^ t : Nat) : Int) * (halfMass C : Int) - affineOffset u t) % 9 = 0 := by
  induction t with
  | zero => simp only [compactRun, affineOffset, Nat.pow_zero, Int.one_mul,
      Int.sub_self, Int.sub_zero, Int.zero_emod]
  | succ t ih =>
    have hh : (compactRun u C t).2 = true ∧
        compactOK t (donorPort u t) (compactRun u C t).1 = true := by
      simpa only [compactRun, Bool.and_eq_true] using hok
    have hp : (compactRun u C t).1.sum % 2 = 0 := by
      by_cases hz : t = 0
      · subst t; exact heven
      · exact run_sum_even u C t (by omega)
    have hstep := compact_step_half_residue t (donorPort u t)
      (compactRun u C t).1 hh.2 hp
    have hprev := ih hh.1
    change ((halfMass
      (compactStep t (donorPort u t) (compactRun u C t).1) : Int) -
      ((2 ^ (t + 1) : Nat) : Int) * (halfMass C : Int) -
      (2 * affineOffset u t + portError t (donorPort u t))) % 9 = 0
    rw [Nat.pow_succ, Int.ofNat_mul]
    have hpw : ((2 ^ t : Nat) : Int) * 2 * (halfMass C : Int) =
        2 * (((2 ^ t : Nat) : Int) * (halfMass C : Int)) := by
      rw [Int.mul_comm ((2 ^ t : Nat) : Int) 2, Int.mul_assoc]
    rw [hpw]
    omega

/-- Exact original u0 donor data only; no candidate core is evaluated. -/
private theorem zero_trace_offset : affineOffset 0 80 % 9 = 6 := by
  decide +kernel

theorem compact_zero_fixed_mass (C : List Nat)
    (h : compactCheck 0 C = true) :
    halfMass C % 3 = 1 := by
  have hc := h
  simp only [compactCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have heven := run_sum_even 0 C 80 (by decide)
  rw [hc.2] at heven
  have hm := compact_run_mass_residue 0 C 80 heven hc.1
  rw [hc.2] at hm
  have hp : (2 ^ 80 : Nat) = 1208925819614629174706176 := by decide
  rw [hp] at hm
  have hoff := zero_trace_offset
  omega

/-- The namespace bridge reuses the existing general alternating identity. -/
theorem normalize_eq_original_norm (C : List Nat) (lo : Nat) :
    Charge.normalize C lo = norm 10 C lo := by
  induction C generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    simp only [Charge.normalize, norm, ih]

theorem norm_alternating_mod_eleven (C : List Nat) (lo : Nat) :
    (Charge.alt (norm 10 C lo).1 +
      Charge.sign C * ((norm 10 C lo).2 : Int) -
      Charge.alt C - (lo : Int)) % 11 = 0 := by
  simpa only [normalize_eq_original_norm] using Charge.normalize_alt C lo

private theorem norm_sign (C : List Nat) (lo : Nat) :
    Charge.sign (norm 10 C lo).1 = Charge.sign C := by
  simpa only [normalize_eq_original_norm] using Charge.normalize_sign C lo

private theorem pairs_alt (D : List Nat) :
    Charge.alt (pairs D) = (1 - Charge.sign D) * Charge.alt D := by
  unfold pairs
  rw [Charge.alt_zip _ _ (by simp), Charge.alt_reverse]
  simp only [Int.sub_mul, Int.one_mul, Int.neg_mul]
  omega

private theorem sign_even :
    ∀ C : List Nat, C.length % 2 = 0 → Charge.sign C = 1
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: xs, h => by
      have hx : xs.length % 2 = 0 := by
        simp only [List.length_cons] at h
        omega
      simpa only [Charge.sign, Int.neg_neg] using sign_even xs hx

private theorem pairs_even_alt (D : List Nat)
    (he : (pairs D).length % 2 = 0) : Charge.alt (pairs D) = 0 := by
  have hD : D.length % 2 = 0 := by simpa only [length_pairs] using he
  simp only [pairs_alt, sign_even D hD, Int.sub_self, Int.zero_mul]

private theorem run_even_alt (u : Nat) (C : List Nat) (t : Nat)
    (ht : 0 < t) (he : (compactRun u C t).1.length % 2 = 0) :
    Charge.alt (compactRun u C t).1 = 0 := by
  cases t with
  | zero => omega
  | succ t =>
    change Charge.alt (compactStep t (donorPort u t) (compactRun u C t).1) = 0
    change (compactStep t (donorPort u t) (compactRun u C t).1).length % 2 = 0 at he
    let D := (norm 10 (compactRun u C t).1 (donorPort u t).lo).1
    let E := if t % 4 = 0 then D.tail
      else if t % 2 = 0 then D ++ [(donorPort u t).delay] else D
    change Charge.alt (pairs E) = 0
    change (pairs E).length % 2 = 0 at he
    exact pairs_even_alt E he

def shortWidth (t : Nat) : Nat :=
  if t % 4 = 1 ∨ t % 4 = 2 then 1 else 0

private theorem compact_length (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    (compactStep t p C).length =
      if t % 4 = 0 then C.length - 1
      else if t % 2 = 0 then C.length + 1 else C.length := by
  by_cases h0 : t % 4 = 0
  · simp only [compactStep, if_pos h0, length_pairs, List.length_tail, norm_length]
  · by_cases he : t % 2 = 0
    · simp only [compactStep, if_neg h0, if_pos he, length_pairs,
        List.length_append, List.length_singleton, norm_length]
    · simp only [compactStep, if_neg h0, if_neg he, length_pairs, norm_length]

private theorem compact_remove_positive
    (t : Nat) (p : W20Spatial.Port) (C : List Nat)
    (h0 : t % 4 = 0) (hok : compactOK t p C = true) : 0 < C.length := by
  have hh := hok
  simp only [compactOK, if_pos h0, Bool.and_eq_true, decide_eq_true_eq] at hh
  cases hn : (norm 10 C p.lo).1 with
  | nil => simp [hn] at hh
  | cons x xs =>
    have hl := norm_length 10 C p.lo
    rw [hn] at hl
    simp only [List.length_cons] at hl
    omega

private theorem compact_width_balance
    (t : Nat) (p : W20Spatial.Port) (C : List Nat)
    (hok : compactOK t p C = true) :
    (compactStep t p C).length + shortWidth (t + 1) =
      C.length + shortWidth t := by
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega)
    with h0 | h1 | h2 | h3
  · have hn : (t + 1) % 4 = 1 := by omega
    have hp := compact_remove_positive t p C h0 hok
    have hs : shortWidth t = 0 := by simp [shortWidth, h0]
    have hs' : shortWidth (t + 1) = 1 := by simp [shortWidth, hn]
    rw [compact_length, if_pos h0, hs, hs', Nat.add_zero]
    omega
  · have hn : (t + 1) % 4 = 2 := by omega
    have he : t % 2 = 1 := by omega
    simp [compact_length, shortWidth, h1, hn, he]
  · have hn : (t + 1) % 4 = 3 := by omega
    have he : t % 2 = 0 := by omega
    simp [compact_length, shortWidth, h2, hn, he]
  · have hn : (t + 1) % 4 = 0 := by omega
    have he : t % 2 = 1 := by omega
    simp [compact_length, shortWidth, h3, hn, he]

theorem compact_run_width_balance (u : Nat) (C : List Nat) (t : Nat)
    (hok : (compactRun u C t).2 = true) :
    (compactRun u C t).1.length + shortWidth t = C.length := by
  induction t with
  | zero => simp [compactRun, shortWidth]
  | succ t ih =>
    have hh : (compactRun u C t).2 = true ∧
        compactOK t (donorPort u t) (compactRun u C t).1 = true := by
      simpa only [compactRun, Bool.and_eq_true] using hok
    change (compactStep t (donorPort u t) (compactRun u C t).1).length +
      shortWidth (t + 1) = C.length
    rw [compact_width_balance _ _ _ hh.2]
    exact ih hh.1

/-- This is a two-step signed-mass adapter, not a core-cycle assertion. -/
theorem last_two_alternating
    (C : List Nat) (p r : W20Spatial.Port)
    (heven : C.length % 2 = 0) (hzero : Charge.alt C = 0)
    (pl : p.lo = 0) (ph : p.hi = 0) (pd : p.delay = 1)
    (rl : r.lo = 0) (rh : r.hi = 0)
    (h78 : compactOK 78 p C = true)
    (h79 : compactOK 79 r (compactStep 78 p C) = true) :
    Charge.alt (compactStep 79 r (compactStep 78 p C)) % 11 = 4 := by
  let D := (norm 10 C p.lo).1
  let E := D ++ [1]
  let Q := compactStep 78 p C
  let H := (norm 10 Q r.lo).1
  have hD : D.length = C.length := norm_length 10 C p.lo
  have sD : Charge.sign D = 1 := sign_even D (by omega)
  have sE : Charge.sign E = -1 := by
    change Charge.sign (D ++ [1]) = -1
    rw [Charge.sign_append, sD]
    rfl
  have aE : Charge.alt E = Charge.alt D + 1 := by
    change Charge.alt (D ++ [1]) = Charge.alt D + 1
    rw [Charge.alt_append, sD]
    simp only [Charge.alt, Int.sub_zero, Int.one_mul]
  have qE : Q = pairs E := by
    simp only [Q, compactStep, show 78 % 4 ≠ 0 by decide,
      ite_false, show 78 % 2 = 0 by decide, ite_true, pd, D, E]
  have qsign : Charge.sign Q = -1 :=
    (Charge.sign_of_length Q E (by rw [qE, length_pairs])).trans sE
  have hnormD := norm_alternating_mod_eleven C p.lo
  have hp : (norm 10 C p.lo).2 = p.hi := by
    have hh := h78
    simp only [compactOK, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1
  have ad : Charge.alt D % 11 = 0 := by
    change (Charge.alt D + Charge.sign C * ((norm 10 C p.lo).2 : Int) -
      Charge.alt C - (p.lo : Int)) % 11 = 0 at hnormD
    rw [hp, ph, pl, hzero] at hnormD
    simpa only [Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.sub_zero] using hnormD
  have aq : Charge.alt Q % 11 = 2 := by
    rw [qE, pairs_alt, sE, aE]
    omega
  have hr : (norm 10 Q r.lo).2 = r.hi := by
    have hh := h79
    change compactOK 79 r Q = true at hh
    simp only [compactOK, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1
  have hnormH := norm_alternating_mod_eleven Q r.lo
  have ah : Charge.alt H % 11 = 2 := by
    change (Charge.alt H + Charge.sign Q * ((norm 10 Q r.lo).2 : Int) -
      Charge.alt Q - (r.lo : Int)) % 11 = 0 at hnormH
    rw [hr, rh, rl] at hnormH
    simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.sub_zero] at hnormH
    omega
  have sH : Charge.sign H = -1 := (norm_sign Q r.lo).trans qsign
  change Charge.alt (compactStep 79 r Q) % 11 = 4
  have hout : compactStep 79 r Q = pairs H := by
    simp only [compactStep, show 79 % 4 ≠ 0 by decide, ite_false,
      show 79 % 2 ≠ 0 by decide, H]
  rw [hout, pairs_alt, sH]
  omega

private theorem zero_last_ports :
    (donorPort 0 78).lo = 0 ∧ (donorPort 0 78).hi = 0 ∧
    (donorPort 0 78).delay = 1 ∧
    (donorPort 0 79).lo = 0 ∧ (donorPort 0 79).hi = 0 := by
  decide +kernel

theorem compact_zero_fixed_alternating (C : List Nat)
    (hodd : C.length % 2 = 1) (h : compactCheck 0 C = true) :
    Charge.alt C % 11 = 4 := by
  have hc := h
  simp only [compactCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hs := (compactRun_snd 0 C 80).mp hc.1
  have h78 : compactOK 78 (donorPort 0 78) (compactRun 0 C 78).1 = true := by
    rw [compactRun_fst, compactOK_iff]
    exact hs 78 (by decide)
  have h79 : compactOK 79 (donorPort 0 79) (compactRun 0 C 79).1 = true := by
    rw [compactRun_fst, compactOK_iff]
    exact hs 79 (by decide)
  have hp78 : (compactRun 0 C 78).2 = true :=
    (compactRun_snd 0 C 78).mpr (fun j hj => hs j (by omega))
  have hw := compact_run_width_balance 0 C 78 hp78
  have he : (compactRun 0 C 78).1.length % 2 = 0 := by
    rw [show shortWidth 78 = 1 by decide] at hw
    omega
  have ha := run_even_alt 0 C 78 (by decide) he
  obtain ⟨pl, ph, pd, rl, rh⟩ := zero_last_ports
  have hr := last_two_alternating (compactRun 0 C 78).1
    (donorPort 0 78) (donorPort 0 79) he ha pl ph pd rl rh h78 h79
  change Charge.alt (compactRun 0 C 80).1 % 11 = 4 at hr
  rwa [hc.2] at hr

def symmetricCore (H : List Nat) (middleHalf : Nat) : List Nat :=
  H ++ [2 * middleHalf] ++ H.reverse

private theorem half_symmetric (H : List Nat) (m : Nat) :
    halfMass (symmetricCore H m) = H.sum + m := by
  simp only [halfMass, symmetricCore, List.sum_append, List.sum_reverse,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem alt_symmetric (H : List Nat) (m : Nat) :
    Charge.alt (symmetricCore H m) =
      2 * (Charge.alt H + Charge.sign H * (m : Int)) := by
  unfold symmetricCore
  rw [Charge.alt_append, Charge.alt_append, Charge.alt_reverse,
    Charge.sign_append]
  rcases Charge.sign_cases H with hs | hs <;>
    simp only [hs, Charge.alt, Charge.sign, Int.ofNat_mul,
      Int.sub_zero, Int.one_mul, Int.neg_one_mul, Int.neg_neg] <;> omega

/-- These are necessary filters for the original fixed-point predicate. -/
theorem compact_zero_weighted_half_restrictions
    (H : List Nat) (m : Nat)
    (h : compactCheck 0 (symmetricCore H m) = true) :
    (H.sum + m) % 3 = 1 ∧
      (Charge.alt H + Charge.sign H * (m : Int)) % 11 = 2 := by
  have hm := compact_zero_fixed_mass (symmetricCore H m) h
  rw [half_symmetric] at hm
  have ho : (symmetricCore H m).length % 2 = 1 := by
    simp only [symmetricCore, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil]
    omega
  have ha := compact_zero_fixed_alternating (symmetricCore H m) ho h
  rw [alt_symmetric] at ha
  exact ⟨hm, by omega⟩

def residueLap : Nat → Int → Int
  | 0, P => P
  | k + 1, P => 4 * residueLap k P + 6

/-- Fixed mass residues do not imply a fixed core state. -/
theorem residue_fixed_iff (P : Int) :
    (4 * P + 6) % 9 = P % 9 ↔ P % 3 = 1 := by
  omega

theorem residue_three_laps (P : Int) :
    residueLap 3 P % 9 = P % 9 := by
  simp only [residueLap]
  omega

/-- A multiple-of-three lap count gives no fixed-point mod3 filter.
This arithmetic identity does not assert a compatible physical cycle. -/
theorem residue_multiple_three_laps (P : Int) (k : Nat) :
    residueLap (3 * k) P % 9 = P % 9 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    have he : residueLap (3 * k + 3) P =
        residueLap 3 (residueLap (3 * k) P) := rfl
    rw [he, residue_three_laps, ih]

end Rec0Rotation.CompactResidues
