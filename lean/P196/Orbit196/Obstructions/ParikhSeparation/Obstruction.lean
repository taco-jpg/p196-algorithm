import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! Actual196 obstruction to exact full-word Parikh observation invariants.
The comparison integer is not asserted to lie on the actual196 orbit. -/
namespace Orbit196ParikhSeparation
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def symbolCounts (alphabet : Nat) (xs : List Nat) : List Nat :=
  (List.range alphabet).map fun a => xs.count a

def parityCounts (alphabet : Nat) (xs : List Nat) (r : Nat) : List Nat :=
  (List.range alphabet).map fun a =>
    ((List.range xs.length).filter fun i =>
      i % 2 == r && xs.getD i 0 == a).length

structure Observation where
  width : Nat
  leading : Nat
  trailing : Nat
  residue99 : Nat
  center : Option Nat
  digits : List Nat
  evenDigits : List Nat
  oddDigits : List Nat
  pairs : List Nat
  evenPairs : List Nat
  oddPairs : List Nat
  deriving DecidableEq

/-- Exact counts; the folded list excludes the separately recorded center. -/
def observation (n : Nat) : Observation :=
  let ds := Agent120.Neutral.digits 10 n
  let ps := (Agent120.Neutral.pairs ds).take (ds.length / 2)
  { width := ds.length
    leading := ds.getLastD 0
    trailing := ds.headD 0
    residue99 := n % 99
    center := if ds.length % 2 == 0 then none else some (ds.getD (ds.length / 2) 0)
    digits := symbolCounts 10 ds
    evenDigits := parityCounts 10 ds 0
    oddDigits := parityCounts 10 ds 1
    pairs := symbolCounts 19 ps
    evenPairs := parityCounts 19 ps 0
    oddPairs := parityCounts 19 ps 1 }

def comparison : Nat := 11287111

theorem actual10_value : orbit 10 196 10 = 18211171 := by
  decide +kernel

theorem actual10_observation_collision :
    observation (orbit 10 196 10) = observation comparison := by
  rw [actual10_value]
  decide +kernel

theorem actual10_ne_comparison : orbit 10 196 10 ≠ comparison := by
  rw [actual10_value]
  decide +kernel

theorem actual10_folded_word :
    (pairs (digits 10 (orbit 10 196 10))).take 4 = [2,15,3,2] := by
  rw [actual10_value]
  decide +kernel

theorem comparison_folded_word :
    (pairs (digits 10 comparison)).take 4 = [2,2,3,15] := by
  decide +kernel

theorem comparison19_value :
    orbit 10 comparison 19 = 883466343664388 := by
  decide +kernel

theorem comparison19_palindrome : IsPal 10 (orbit 10 comparison 19) := by
  rw [comparison19_value]
  decide +kernel

private theorem iterate_clocked (I : Nat → Observation → Prop)
    (hclosed : ∀ t n, I t (observation n) → I (t+1) (observation (step 10 n)))
    (start n : Nat) (hstart : I start (observation n)) :
    ∀ k, I (start+k) (observation (orbit 10 n k)) := by
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero] using hstart
  | succ k ih =>
      simpa only [Nat.add_assoc] using hclosed (start+k) (orbit 10 n k) ih

/-- Soundness and closure quantify over every integer at every time. -/
theorem no_clocked_parikh_current_safety_invariant :
    ¬ ∃ I : Nat → Observation → Prop,
      I 0 (observation 196) ∧
      (∀ t n, I t (observation n) → I (t+1) (observation (step 10 n))) ∧
      (∀ t n, I t (observation n) → ¬ IsPal 10 n) := by
  rintro ⟨I,hstart,hclosed,hsafe⟩
  have hactual := iterate_clocked I hclosed 0 196 hstart 10
  have hcomp : I 10 (observation comparison) := by
    simpa only [Nat.zero_add,actual10_observation_collision] using hactual
  have hhit := iterate_clocked I hclosed 10 comparison hcomp 19
  exact hsafe (10+19) (orbit 10 comparison 19) hhit comparison19_palindrome

theorem no_clocked_parikh_next_safety_invariant :
    ¬ ∃ I : Nat → Observation → Prop,
      I 0 (observation 196) ∧
      (∀ t n, I t (observation n) → I (t+1) (observation (step 10 n))) ∧
      (∀ t n, I t (observation n) → ¬ IsPal 10 (step 10 n)) := by
  rintro ⟨I,hstart,hclosed,hsafe⟩
  have hactual := iterate_clocked I hclosed 0 196 hstart 10
  have hcomp : I 10 (observation comparison) := by
    simpa only [Nat.zero_add,actual10_observation_collision] using hactual
  have hpre := iterate_clocked I hclosed 10 comparison hcomp 18
  have hpal : IsPal 10 (step 10 (orbit 10 comparison 18)) := comparison19_palindrome
  exact hsafe (10+18) (orbit 10 comparison 18) hpre hpal

theorem no_parikh_current_safety_invariant :
    ¬ ∃ I : Observation → Prop,
      I (observation 196) ∧
      (∀ n, I (observation n) → I (observation (step 10 n))) ∧
      (∀ n, I (observation n) → ¬ IsPal 10 n) := by
  rintro ⟨I,hstart,hclosed,hsafe⟩
  exact no_clocked_parikh_current_safety_invariant
    ⟨fun _ o => I o,hstart,fun _ n h => hclosed n h,fun _ n h => hsafe n h⟩

theorem no_parikh_next_safety_invariant :
    ¬ ∃ I : Observation → Prop,
      I (observation 196) ∧
      (∀ n, I (observation n) → I (observation (step 10 n))) ∧
      (∀ n, I (observation n) → ¬ IsPal 10 (step 10 n)) := by
  rintro ⟨I,hstart,hclosed,hsafe⟩
  exact no_clocked_parikh_next_safety_invariant
    ⟨fun _ o => I o,hstart,fun _ n h => hclosed n h,fun _ n h => hsafe n h⟩

#print axioms actual10_value
#print axioms actual10_observation_collision
#print axioms actual10_ne_comparison
#print axioms actual10_folded_word
#print axioms comparison_folded_word
#print axioms comparison19_value
#print axioms comparison19_palindrome
#print axioms no_clocked_parikh_current_safety_invariant
#print axioms no_clocked_parikh_next_safety_invariant
#print axioms no_parikh_current_safety_invariant
#print axioms no_parikh_next_safety_invariant
end Orbit196ParikhSeparation
