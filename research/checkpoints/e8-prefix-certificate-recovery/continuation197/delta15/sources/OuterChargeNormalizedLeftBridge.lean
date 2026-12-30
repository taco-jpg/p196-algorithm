import P196.Core.OuterCharge
import OpposedOuterFusion

/-!
Exact representation of the original all-width exterior operation in the
original normalized-left state space. The proof reads the complete original
Segment output, including its initial overflow digit and ending reverse carry.
No return, bounded cap, safety condition, or periodic physical realization is
assumed or constructed here.
-/
namespace Fusion196.OuterChargeNormalizedLeftBridge
open P196.Agent3
open Agent107.FoldedTransducer
open Fusion196.PhysicalLanguage Fusion196.OrbitCuts
open Fusion196.LiteralGrowthCarry Fusion196.LiteralLimitPorts
open Fusion196.LiteralDeterministicLimit Fusion196.LiteralCapDecoupling
open Fusion196.LiteralLimitLedger
open Fusion196.LiteralStableNormalize Fusion196.LiteralNormalizedLeft
open Fusion196.LiteralSegmentFunctional Fusion196.PortTailFunction
open Fusion196.OpposedOuterFusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem normalize_append_single (xs : List Nat) (x e : Nat) :
    Charge.normalize (xs ++ [x]) e =
      ((Charge.normalize xs e).1 ++ [(x + (Charge.normalize xs e).2) % 10],
       (x + (Charge.normalize xs e).2) / 10) := by
  induction xs generalizing e with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, Charge.normalize, ih]

private theorem normalize_carry_foldl (xs : List Nat) (e : Nat) :
    (Charge.normalize xs e).2 = xs.foldl carryStep e := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    simpa only [Charge.normalize, List.foldl_cons, carryStep] using
      ih ((x + e) / 10)

private theorem normalize_reverse_carry (xs : List Nat) (e : Nat) :
    (Charge.normalize xs.reverse e).2 = highTrace xs e := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, normalize_append_single]
    change (x + (Charge.normalize xs.reverse e).2) / 10 =
      (x + highTrace xs e) / 10
    rw [ih]

private theorem segment_reverse_carry {s t : State} {xs ys : List Nat}
    (h : Segment s xs ys t) :
    s.high = (Charge.normalize xs.reverse t.high).2 :=
  (segment_high h).trans (normalize_reverse_carry xs t.high).symm

/-- Complete original Segment output in the two normalization scans. -/
private theorem segment_two_scans {s t : State} {xs ys : List Nat}
    (h : Segment s xs ys t) :
    ys = List.zipWith Nat.add (Charge.normalize xs s.low).1
      (if s.overflow = 0 then (Charge.normalize xs.reverse t.high).1.reverse
       else s.delay.toNat :: (Charge.normalize xs.reverse t.high).1.reverse) := by
  induction h with
  | nil s => simp [Charge.normalize]
  | @cons s t u x xs ys he htail ih =>
    have hh := segment_reverse_carry htail
    have hl : t.low = (x + s.low) / 10 :=
      congrArg State.low he.2.2.2.2
    have hg : t.overflow = s.overflow :=
      congrArg State.overflow he.2.2.2.2
    have hd : t.delay =
        if s.overflow = 0 then -1 else Int.ofNat ((x + t.high) % 10) :=
      congrArg State.delay he.2.2.2.2
    have hr :
        (Charge.normalize (x :: xs).reverse u.high).1.reverse =
          (x + t.high) % 10 :: (Charge.normalize xs.reverse u.high).1.reverse := by
      rw [List.reverse_cons, normalize_append_single]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
      rw [← hh]
    rw [ih, hr]
    by_cases hzero : s.overflow = 0
    · simp [Charge.normalize, emit, hzero, hg, hl, hd]
    · simp [Charge.normalize, emit, hzero, hg, hl, hd]

private theorem segment_initial_scans {g : Nat} {t : State} {xs ys : List Nat}
    (h : Segment (initial g) xs ys t) :
    ys = List.zipWith Nat.add (Charge.normalize xs 0).1
      (if g = 0 then (Charge.normalize xs.reverse t.high).1.reverse
       else 1 :: (Charge.normalize xs.reverse t.high).1.reverse) := by
  have hs := segment_two_scans h
  by_cases hg : g = 0 <;> simpa [initial, hg] using hs

private theorem stripHead_eq_dropWhile (y : Nat) (xs : List Nat) :
    (stripHead y xs).2 = xs.dropWhile (fun x => x == y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = y <;> simp [stripHead, hx, List.dropWhile_cons, ih]

private theorem trim_eq_stripHead (y : Nat) (xs : List Nat) :
    Charge.trim y xs = (stripHead y xs.reverse).2.reverse := by
  unfold Charge.trim
  rw [stripHead_eq_dropWhile]

private theorem zipWith_right_padding (xs ys zs : List Nat)
    (h : xs.length ≤ ys.length) :
    List.zipWith Nat.add xs (ys ++ zs) = List.zipWith Nat.add xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simpa only [List.cons_append, List.zipWith_cons_cons] using
        congrArg (List.cons (x + y)) (ih ys (by simpa using h))

private theorem physical_left_bounds (B : List Nat) (c : Nat)
    (hp : Physical ((leftSample (B, c)).word 1)) :
    ∀ x ∈ B, x ≤ 18 := by
  have hpre := hp.1
  change PrefixValid (B ++ List.replicate 1 c ++ []) at hpre
  simp only [List.replicate_succ, List.replicate_zero, List.append_nil] at hpre
  cases B with
  | nil => simp
  | cons a as =>
    change 0 < a ∧ a ≤ 18 ∧ ∀ x ∈ as ++ [c], x ≤ 18 at hpre
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x; exact hpre.2.1
    · exact hpre.2.2 x (List.mem_append.mpr (Or.inl hx))

/-- Exact original exterior overflow, in the original left-clock coordinates. -/
theorem charge_clock_eq_left_clock (B : List Nat) (c : Nat)
    (hc : c = 6 ∨ c = 12) :
    (Charge.normalize B.reverse (if c < 9 then 0 else 1)).2 =
      clock (B, c) := by
  have hk : (if c < 9 then 0 else 1) = c / 10 := by
    rcases hc with rfl | rfl <;> decide
  rw [hk, normalize_carry_foldl]
  rfl

private theorem left_update_two_scans (B : List Nat) (c : Nat)
    (hp : Physical ((leftSample (B, c)).word 1))
    (hc : c = 6 ∨ c = 12) :
    leftUpdate B c =
      let k := c / 10
      let t := c - 9 * k
      let lo := Charge.normalize B 0
      let hi := Charge.normalize B.reverse k
      List.zipWith Nat.add (lo.1 ++ [c + lo.2 - 10 * k])
        (if hi.2 = 1 then 1 :: hi.1.reverse else hi.1.reverse ++ [t]) := by
  let k := c / 10
  let t := c - 9 * k
  let lo := Charge.normalize B 0
  let hi := Charge.normalize B.reverse k
  change leftUpdate B c = List.zipWith Nat.add (lo.1 ++ [c + lo.2 - 10 * k])
    (if hi.2 = 1 then 1 :: hi.1.reverse else hi.1.reverse ++ [t])
  have hB := physical_left_bounds B c hp
  have hBr : ∀ x ∈ B.reverse, x ≤ 18 := by
    intro x hx
    exact hB x (by simpa using hx)
  have hlow : lo.2 ≤ 1 := Charge.normalize_carry B 0 (by omega) hB
  have hkbit : k ≤ 1 := by
    dsimp [k]
    rcases hc with rfl | rfl <;> decide
  have hhigh : hi.2 ≤ 1 := Charge.normalize_carry B.reverse k hkbit hBr
  have hk : (if c < 9 then 0 else 1) = k := by
    dsimp [k]
    rcases hc with rfl | rfl <;> decide
  have hreset : (c + k) / 10 = k := by
    dsimp [k]
    rcases hc with rfl | rfl <;> decide
  have hdigit : (c + k) % 10 = t := by
    dsimp [k, t]
    rcases hc with rfl | rfl <;> decide
  have hu : (c + lo.2) % 10 = c + lo.2 - 10 * k := by
    dsimp [k]
    rcases hc with rfl | rfl <;> omega
  have hclock : leftClock B c = hi.2 := by
    have h := charge_clock_eq_left_clock B c hc
    rw [hk] at h
    exact h.symm
  let C : LimitCap := leftSample (B, c)
  have hstable : StableSix C := hc
  have hseg := (advance_port_segments C hp hstable).1
  have hout := segment_initial_scans hseg
  have hg : sampleOverflow C = leftClock B c :=
    sample_overflow_left_clock C hp hstable
  rw [hg] at hout
  change leftUpdate B c =
    List.zipWith Nat.add (Charge.normalize (B ++ [c]) 0).1
      (if leftClock B c = 0 then (Charge.normalize (B ++ [c]).reverse k).1.reverse
       else 1 :: (Charge.normalize (B ++ [c]).reverse k).1.reverse) at hout
  have hl :
      (Charge.normalize (B ++ [c]) 0).1 = lo.1 ++ [c + lo.2 - 10 * k] := by
    rw [normalize_append_single]
    exact congrArg (fun z => lo.1 ++ [z]) hu
  have hr :
      (Charge.normalize (B ++ [c]).reverse k).1.reverse = hi.1.reverse ++ [t] := by
    rw [List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Charge.normalize, hreset, hdigit]
  rw [hl, hr, hclock] at hout
  by_cases hz : hi.2 = 0
  · simpa [hz] using hout
  · have ho : hi.2 = 1 := by omega
    have hout' :
        leftUpdate B c = List.zipWith Nat.add (lo.1 ++ [c + lo.2 - 10 * k])
          ((1 :: hi.1.reverse) ++ [t]) := by
      simpa [ho] using hout
    have hpad := zipWith_right_padding (lo.1 ++ [c + lo.2 - 10 * k])
      (1 :: hi.1.reverse) [t] (by
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_reverse]
        simp [lo, hi, Charge.normalize_length])
    rw [hpad] at hout'
    simpa [ho] using hout'

/-- Swapping the original exterior pair (phase, prefix) gives exactly one
original normalized-left step, including its complete maximal stable trim. -/
theorem charge_step_eq_normalized_left (B : List Nat) (c : Nat)
    (hp : Physical ((leftSample (B, c)).word 1))
    (hc : c = 6 ∨ c = 12) :
    ((Charge.step c B).2, (Charge.step c B).1) = normLeftUpdate (B, c) := by
  have hraw := left_update_two_scans B c hp hc
  dsimp only at hraw
  have hk : (if c < 9 then 0 else 1) = c / 10 := by
    rcases hc with rfl | rfl <;> decide
  have ht : toggleSix c = 2 * (c - 9 * (c / 10)) := by
    rcases hc with rfl | rfl <;> decide
  dsimp only [Charge.step, normLeftUpdate]
  rw [hk, ← hraw, ← ht, trim_eq_stripHead]

#print axioms charge_clock_eq_left_clock
#print axioms charge_step_eq_normalized_left
end Fusion196.OuterChargeNormalizedLeftBridge
