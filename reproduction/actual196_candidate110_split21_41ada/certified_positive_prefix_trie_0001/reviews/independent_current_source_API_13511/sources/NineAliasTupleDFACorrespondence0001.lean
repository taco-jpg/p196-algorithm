import Init.Data.Array.Lemmas
import P196.FoldedDFAMonitor.NativeRefinements.NineAliasTupleCandidate0001

/-!
# Exact finite-DFA representation of the current numeric398 machine

The three finite certificates below check only stored transition target ranges.
They do not recompute a physical transition, search frontier, Horn closure, or
any prior certificate. All numeric definitions and tables are imported unchanged.

The resulting DFA uses the exact numeric step on every Nat label. It does not
reduce or clamp the numeric result. The same supplied terminal-slot labeling is
used by both representations. None and Some 0 remain distinct.

This source supplies no final labeling, Closed/Safe proof, seed acceptance,
search-completeness result, or original196 invariant witness.
-/
namespace Agent104.DFASafety.NativeRefinements.NineAliasTupleDFACorrespondence0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tableTargetsBelow (bound : Nat) (rows : Array (Array Nat)) : Bool :=
  rows.all fun row => row.all fun target => decide (target < bound)

private theorem all_getD_true {α : Type} (xs : Array α) (p : α → Bool)
    (fallback : α) (h : xs.all p = true) (hf : p fallback = true) (i : Nat) :
    p (xs.getD i fallback) = true := by
  by_cases hi : i < xs.size
  · simpa only [Array.getD, dif_pos hi] using (Array.all_eq_true.mp h i hi)
  · simpa only [Array.getD, dif_neg hi] using hf

private theorem table_lookup_lt (bound : Nat) (hpos : 0 < bound)
    (rows : Array (Array Nat)) (hc : tableTargetsBelow bound rows = true)
    (state symbol : Nat) :
    (rows.getD state #[]).getD symbol 0 < bound := by
  have hrow : (rows.getD state #[]).all (fun target => decide (target < bound)) = true :=
    all_getD_true rows (fun row => row.all fun target => decide (target < bound))
      #[] hc rfl state
  have htarget := all_getD_true (rows.getD state #[])
    (fun target => decide (target < bound)) 0 hrow (decide_eq_true hpos) symbol
  exact of_decide_eq_true htarget

/-- New finite range obligations, not a physical-table correctness assertion. -/
theorem finite_table_bounds_checked :
    tableTargetsBelow 994 UniformResidueParityData0001.transitions = true ∧
    tableTargetsBelow 493 UniformProfileArithmeticData0001.profileTransitions = true ∧
    tableTargetsBelow 5817 ThirdPreimageMinimization0001.quotientTransitions = true := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

private theorem profile_step_bound (q a : Nat) :
    UniformProfileArithmeticData0001.step q a <
      UniformProfileArithmeticData0001.states := by
  have hb : UniformProfileArithmeticData0001.baseStep
      (UniformProfileArithmeticData0001.baseOf q) a < 994 :=
    table_lookup_lt 994 (by decide) UniformResidueParityData0001.transitions
      finite_table_bounds_checked.1 (UniformProfileArithmeticData0001.baseOf q) a
  have hp : UniformProfileArithmeticData0001.profileStep
      (UniformProfileArithmeticData0001.profileOf q) a < 493 :=
    table_lookup_lt 493 (by decide) UniformProfileArithmeticData0001.profileTransitions
      finite_table_bounds_checked.2.1 (UniformProfileArithmeticData0001.profileOf q) a
  have hc :
      (if UniformProfileArithmeticData0001.pairParity q = 0 then
        (UniformProfileArithmeticData0001.chargeOf q + a) % 11
       else (UniformProfileArithmeticData0001.chargeOf q + 11 - a % 11) % 11) < 11 := by
    split <;> exact Nat.mod_lt _ (by decide)
  change
    (UniformProfileArithmeticData0001.baseStep
       (UniformProfileArithmeticData0001.baseOf q) a * 493 +
     UniformProfileArithmeticData0001.profileStep
       (UniformProfileArithmeticData0001.profileOf q) a) * 11 +
    (if UniformProfileArithmeticData0001.pairParity q = 0 then
      (UniformProfileArithmeticData0001.chargeOf q + a) % 11
     else (UniformProfileArithmeticData0001.chargeOf q + 11 - a % 11) % 11) < 5390462
  omega

private theorem third_step_bound (q a : Nat) :
    UniformThirdProfileArithmeticData0001.step q a <
      UniformThirdProfileArithmeticData0001.states := by
  have hb := profile_step_bound (UniformThirdProfileArithmeticData0001.oldOf q) a
  have ht := table_lookup_lt 5817 (by decide)
    ThirdPreimageMinimization0001.quotientTransitions finite_table_bounds_checked.2.2
    (UniformThirdProfileArithmeticData0001.thirdOf q) a
  change UniformProfileArithmeticData0001.step
    (UniformThirdProfileArithmeticData0001.oldOf q) a < 5390462 at hb
  change
    UniformProfileArithmeticData0001.step
      (UniformThirdProfileArithmeticData0001.oldOf q) a * 5817 +
    (ThirdPreimageMinimization0001.quotientTransitions.getD
      (UniformThirdProfileArithmeticData0001.thirdOf q) #[]).getD a 0 <
      5390462 * 5817
  omega

/-- The exact trie/fallback numeric transition is bounded even on arbitrary
Nat source indices. Its out-of-table fallback remains the original zero. -/
theorem positive_trie_step_bound (q a : Nat) :
    PositiveTrieThirdProfileCandidate0001.step q a <
      PositiveTrieThirdProfileCandidate0001.states := by
  unfold PositiveTrieThirdProfileCandidate0001.step
  by_cases hq : q < 26
  · rw [dif_pos hq]
    cases hchild : CertifiedPositivePrefixIsolation0001.child ⟨q, hq⟩ a with
    | none =>
        have h := third_step_bound (PositiveTrieThirdProfileCandidate0001.baseRuns.getD q 0) a
        change 26 + UniformThirdProfileArithmeticData0001.step
          (PositiveTrieThirdProfileCandidate0001.baseRuns.getD q 0) a <
            UniformThirdProfileArithmeticData0001.states + 26
        omega
    | some j =>
        have hj := j.isLt
        change j.val < UniformThirdProfileArithmeticData0001.states + 26
        omega
  · rw [dif_neg hq]
    have h := third_step_bound (q - 26) a
    change 26 + UniformThirdProfileArithmeticData0001.step (q - 26) a <
      UniformThirdProfileArithmeticData0001.states + 26
    omega

/-- This discharges the old numeric candidate's explicit base-range premise. -/
theorem numeric_step_bound (q a : Nat) :
    NineAliasTupleCandidate0001.step q a < NineAliasTupleCandidate0001.states :=
  NineAliasTupleCandidate0001.step_bound q a
    (positive_trie_step_bound (NineAliasTupleCandidate0001.baseState q) a)

private theorem capacity_positive : 0 < NineAliasTupleCandidate0001.states := by
  rw [NineAliasTupleCandidate0001.exact_capacity]
  decide

def LegalCenter : Option Nat → Prop
  | none => True
  | some c => c ≤ 18 ∧ c % 2 = 0

instance (c : Option Nat) : Decidable (LegalCenter c) := by
  cases c <;> unfold LegalCenter <;> infer_instance

/-- Exact original eleven-slot convention, without a flattened Number key. -/
def centerSlot : Option Nat → Nat
  | none => 0
  | some c => c / 2 + 1

theorem legal_center_slot_bound (c : Option Nat) (hc : LegalCenter c) :
    centerSlot c < 11 := by
  cases c with
  | none => decide
  | some c =>
      change c ≤ 18 ∧ c % 2 = 0 at hc
      change c / 2 + 1 < 11
      omega

theorem legal_center_slot_injective (c d : Option Nat)
    (hc : LegalCenter c) (hd : LegalCenter d)
    (he : centerSlot c = centerSlot d) : c = d := by
  cases c with
  | none =>
      cases d with
      | none => rfl
      | some d =>
          change 0 = d / 2 + 1 at he
          omega
  | some c =>
      cases d with
      | none =>
          change c / 2 + 1 = 0 at he
          omega
      | some d =>
          change c ≤ 18 ∧ c % 2 = 0 at hc
          change d ≤ 18 ∧ d % 2 = 0 at hd
          change c / 2 + 1 = d / 2 + 1 at he
          have hcd : c = d := by omega
          exact congrArg some hcd

theorem absent_and_zero_centers_distinct :
    centerSlot none = 0 ∧ centerSlot (some 0) = 1 ∧
      centerSlot none ≠ centerSlot (some 0) := by
  decide

/-- Supplied labeling is kept unchanged; illegal centers are rejected. -/
def finalAt (finalSlots : Nat → Nat → Bool) (q : Nat) (center : Option Nat) : Bool :=
  if LegalCenter center then finalSlots q (centerSlot center) else false

def typedDFA (finalSlots : Nat → Nat → Bool) :
    DFA NineAliasTupleCandidate0001.states where
  positive := capacity_positive
  step q a := ⟨NineAliasTupleCandidate0001.step q.val a, numeric_step_bound q.val a⟩
  final q center := finalAt finalSlots q.val center

theorem step_value (finalSlots : Nat → Nat → Bool)
    (q : Fin NineAliasTupleCandidate0001.states) (a : Nat) :
    ((typedDFA finalSlots).step q a).val = NineAliasTupleCandidate0001.step q.val a := rfl

theorem run_value (finalSlots : Nat → Nat → Bool)
    (q : Fin NineAliasTupleCandidate0001.states) (xs : List Nat) :
    ((typedDFA finalSlots).run q xs).val =
      NineAliasTupleCandidate0001.run q.val xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
      change ((typedDFA finalSlots).run ((typedDFA finalSlots).step q a) xs).val =
        NineAliasTupleCandidate0001.run (NineAliasTupleCandidate0001.step q.val a) xs
      exact ih ((typedDFA finalSlots).step q a)

/-- Same numeric run, same supplied final labeling, same optional center. -/
theorem acceptance_iff (finalSlots : Nat → Nat → Bool) (w : Word) :
    (typedDFA finalSlots).accepts w ↔
      finalAt finalSlots (NineAliasTupleCandidate0001.run 0 w.pairs) w.center = true := by
  change finalAt finalSlots
    ((typedDFA finalSlots).run (typedDFA finalSlots).start w.pairs).val w.center = true ↔
      finalAt finalSlots (NineAliasTupleCandidate0001.run 0 w.pairs) w.center = true
  rw [run_value]

/-- A finite set of state/center tuples is queried directly, without unsafe
state*11 packing and without changing the supplied accepting set. -/
theorem finite_slot_acceptance_iff (acceptingSlots : List (Nat × Nat))
    (w : Word) (hc : LegalCenter w.center) :
    (typedDFA (fun q slot => decide ((q, slot) ∈ acceptingSlots))).accepts w ↔
      (NineAliasTupleCandidate0001.run 0 w.pairs, centerSlot w.center) ∈ acceptingSlots := by
  rw [acceptance_iff]
  change (if LegalCenter w.center then
    decide ((NineAliasTupleCandidate0001.run 0 w.pairs, centerSlot w.center) ∈ acceptingSlots)
    else false) = true ↔
    (NineAliasTupleCandidate0001.run 0 w.pairs, centerSlot w.center) ∈ acceptingSlots
  rw [if_pos hc]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

#print axioms finite_table_bounds_checked
#print axioms numeric_step_bound
#print axioms legal_center_slot_injective
#print axioms run_value
#print axioms acceptance_iff
#print axioms finite_slot_acceptance_iff
end Agent104.DFASafety.NativeRefinements.NineAliasTupleDFACorrespondence0001
