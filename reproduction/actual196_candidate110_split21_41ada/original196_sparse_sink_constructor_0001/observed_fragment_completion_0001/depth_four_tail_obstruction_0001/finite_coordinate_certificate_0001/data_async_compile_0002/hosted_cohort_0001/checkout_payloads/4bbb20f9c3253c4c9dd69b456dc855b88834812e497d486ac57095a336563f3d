import P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001

/-!
# Finite checked coordinates for the saved depth-four candidate

This module supplies a finite certificate interface for an exact candidate
transition table and its base/filter coordinate tables. It does not contain
the saved trial3 table, does not evaluate that table, and does not claim that
a concrete certificate has passed.

The emitter must bind rawStep and rawBase to the exact saved arrays. Local
checks certify equality with the typed transition and base values, so a
fallback used to totalize those functions cannot silently replace a legal
saved cell. Only symbols 0 through 18 are constrained.

The checkWindow join lemma permits small closed Boolean leaves and balanced
proof composition of the entire ordered range. Array literals and bounded
lookup are intended; repeatedly scanning a large list is unnecessary.
The intended trial3 sizes are N = 2916, B = 2883, bottom = 2882 and depth = 4.
Those values are not assumptions of the generic lemmas. A left inverse for
allocated base/filter pairs avoids an all-pairs injectivity check. No
condition on arbitrary unallocated tuples is imposed. No accepting labels
or Horn rows are manufactured here.
-/

namespace Agent104.DFASafety.Original196FiniteDepthCertificate0001

open Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001
open Agent104.DFASafety.BoundedCompletionTail0001
open Agent104.DFASafety.Original196Filter2ExactTailBridge0001

/-- A bounded Boolean window, without a Fin-universal decision. -/
def checkWindow (p : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => checkWindow p start count && p (start + count)

theorem checkWindow_sound (p : Nat → Bool) (start : Nat) :
    ∀ count : Nat, checkWindow p start count = true →
      ∀ i : Nat, start ≤ i → i < start + count → p i = true := by
  intro count
  induction count with
  | zero =>
      intro _ i hlo hhi
      omega
  | succ count ih =>
      intro hcheck i hlo hhi
      have hsplit :
          checkWindow p start count = true ∧ p (start + count) = true :=
        Bool.and_eq_true_iff.mp hcheck
      by_cases hbefore : i < start + count
      · exact ih hsplit.1 i hlo hbefore
      · have heq : i = start + count := by omega
        simpa only [heq] using hsplit.2

private theorem checkWindow_append (p : Nat → Bool)
    (start left right : Nat) :
    checkWindow p start (left + right) =
      (checkWindow p start left && checkWindow p (start + left) right) := by
  induction right with
  | zero =>
      simp only [Nat.add_zero, checkWindow, Bool.and_true]
  | succ right ih =>
      change
        (checkWindow p start (left + right) && p (start + (left + right))) =
          (checkWindow p start left &&
            (checkWindow p (start + left) right && p ((start + left) + right)))
      rw [ih]
      simp only [Nat.add_assoc, Bool.and_assoc]

/-- Compose already proved adjacent windows. The final certificate requires
the complete ranges 0..B and 0..N, not an unchecked list of windows. -/
theorem checkWindow_join (p : Nat → Bool) (start left right : Nat)
    (hleft : checkWindow p start left = true)
    (hright : checkWindow p (start + left) right = true) :
    checkWindow p start (left + right) = true := by
  rw [checkWindow_append, hleft, hright]
  rfl

/-- The exact table emitter supplies these total functions. The inverse may
use any deterministic bounded lookup; every allocated state is checked. -/
structure FiniteCoordinateData (N B : Nat) where
  base : Fin N → Fin B
  bottom : Fin B
  rank : Fin B → Nat
  filter : Fin N → Nat
  rebuild : Fin B → Nat → Fin N
  rawBase : Fin N → Nat
  rawStep : Fin N → Nat → Nat

/-- Each legal cell preserves the saved raw transition and the coordinate
laws needed by the existing depth and filter interfaces. -/
abbrev CellFacts {N B : Nat} (M : DFA N) (D : FiniteCoordinateData N B)
    (a : Fin N) (q : Nat) : Prop :=
  (M.step a q).val = D.rawStep a q ∧
  (D.base a = D.bottom → D.base (M.step a q) = D.bottom) ∧
  (D.base a ≠ D.bottom → D.base (M.step a q) ≠ D.bottom →
    D.rank (D.base (M.step a q)) = D.rank (D.base a) + 1) ∧
  D.filter (M.step a q) = filter2Step (D.filter a) q

def cellCheck {N B : Nat} (M : DFA N) (D : FiniteCoordinateData N B)
    (a : Fin N) (q : Nat) : Bool :=
  decide (CellFacts M D a q)

/-- The pair inverse certifies injectivity on allocated reachable states.
No property of unused base/filter combinations is required. -/
abbrev StateFacts {N B : Nat} (D : FiniteCoordinateData N B) (a : Fin N) : Prop :=
  (D.base a).val = D.rawBase a ∧
  D.filter a < 36 ∧
  D.rebuild (D.base a) (D.filter a) = a

def stateCheck {N B : Nat} (M : DFA N) (D : FiniteCoordinateData N B)
    (i : Nat) : Bool :=
  if hi : i < N then
    decide (StateFacts D ⟨i, hi⟩) &&
      checkWindow (cellCheck M D ⟨i, hi⟩) 0 19
  else false

def rankCheck {N B : Nat} (D : FiniteCoordinateData N B)
    (depth i : Nat) : Bool :=
  if hi : i < B then
    decide ((⟨i, hi⟩ : Fin B) ≠ D.bottom → D.rank ⟨i, hi⟩ ≤ depth)
  else false

def startCheck {N B : Nat} (M : DFA N) (D : FiniteCoordinateData N B) : Bool :=
  decide (D.filter M.start = 0)

/-- A concrete emitter must prove all three closed Boolean equalities.
This interface contains no admitted table fact. -/
structure Certificate {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat) : Prop where
  rank_checked : checkWindow (rankCheck D depth) 0 B = true
  states_checked : checkWindow (stateCheck M D) 0 N = true
  start_checked : startCheck M D = true

private theorem state_check_sound {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (a : Fin N) :
    StateFacts D a ∧ ∀ q : Nat, q ≤ 18 → CellFacts M D a q := by
  have hrow : stateCheck M D a.val = true :=
    checkWindow_sound (stateCheck M D) 0 N h.states_checked a.val
      (Nat.zero_le _) (by simpa only [Nat.zero_add] using a.isLt)
  have hsplit :
      decide (StateFacts D a) = true ∧
        checkWindow (cellCheck M D a) 0 19 = true := by
    apply Bool.and_eq_true_iff.mp
    simpa only [stateCheck, dif_pos a.isLt] using hrow
  constructor
  · exact of_decide_eq_true hsplit.1
  · intro q hq
    have hcell : cellCheck M D a q = true :=
      checkWindow_sound (cellCheck M D a) 0 19 hsplit.2 q
        (Nat.zero_le _) (by omega)
    exact of_decide_eq_true hcell

private theorem rank_check_sound {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (b : Fin B) :
    b ≠ D.bottom → D.rank b ≤ depth := by
  have hrow : rankCheck D depth b.val = true :=
    checkWindow_sound (rankCheck D depth) 0 B h.rank_checked b.val
      (Nat.zero_le _) (by simpa only [Nat.zero_add] using b.isLt)
  have hdecide : decide (b ≠ D.bottom → D.rank b ≤ depth) = true := by
    simpa only [rankCheck, dif_pos b.isLt] using hrow
  exact of_decide_eq_true hdecide

/-- The checked machine uses the exact saved legal transition values. -/
theorem checked_step_matches_raw {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (a : Fin N) (q : Nat) (hq : q ≤ 18) :
    (M.step a q).val = D.rawStep a q :=
  ((state_check_sound M D depth h a).2 q hq).1

/-- The checked typed base projection uses the exact saved base values. -/
theorem checked_base_matches_raw {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (a : Fin N) :
    (D.base a).val = D.rawBase a :=
  (state_check_sound M D depth h a).1.1

/-- Raw saved values are in range whenever the finite checks pass. -/
theorem checked_raw_bounds {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (a : Fin N) (q : Nat) (hq : q ≤ 18) :
    D.rawBase a < B ∧ D.rawStep a q < N ∧ D.filter a < 36 := by
  constructor
  · rw [← checked_base_matches_raw M D depth h a]
    exact (D.base a).isLt
  · constructor
    · rw [← checked_step_matches_raw M D depth h a q hq]
      exact (M.step a q).isLt
    · exact (state_check_sound M D depth h a).1.2.1

/-- Construct the existing coordinate interface from the finite checks. -/
def certifiedCoordinate {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) : BoundedDepthCoordinate M B depth where
  base := D.base
  bottom := D.bottom
  rank := D.rank
  bottom_step := by
    intro a q hq ha
    exact ((state_check_sound M D depth h a).2 q hq).2.1 ha
  rank_bounded := by
    intro b hb
    exact rank_check_sound M D depth h b hb
  step_rank := by
    intro a q hq ha ht
    exact ((state_check_sound M D depth h a).2 q hq).2.2.1 ha ht

private theorem filter_run_from_checked_cells {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (xs : List Nat) :
    ∀ a : Fin N, LegalPairWord xs →
      D.filter (M.run a xs) = xs.foldl filter2Step (D.filter a) := by
  induction xs with
  | nil =>
      intro a _
      rfl
  | cons q qs ih =>
      intro a hlegal
      have hq : q ≤ 18 := hlegal q (by simp)
      have hqs : LegalPairWord qs := by
        intro r hr
        exact hlegal r (by simp [hr])
      have hstep : D.filter (M.step a q) = filter2Step (D.filter a) q :=
        ((state_check_sound M D depth h a).2 q hq).2.2.2
      change D.filter (M.run (M.step a q) qs) =
        qs.foldl filter2Step (filter2Step (D.filter a) q)
      rw [ih (M.step a q) hqs, hstep]

/-- The finite left inverse and transition checks discharge the existing
legal-word reconstruction hypothesis. Trial3 has no extra length factor. -/
theorem checked_reconstruction {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (depth : Nat)
    (h : Certificate M D depth) (xs : List Nat) (hlegal : LegalPairWord xs) :
    M.run M.start xs =
      D.rebuild (D.base (M.run M.start xs)) (filter2Run xs) := by
  have hstart : D.filter M.start = 0 := of_decide_eq_true h.start_checked
  have hfilter : D.filter (M.run M.start xs) = filter2Run xs := by
    change D.filter (M.run M.start xs) = xs.foldl filter2Step 0
    rw [filter_run_from_checked_cells M D depth h xs M.start hlegal, hstart]
  have hinverse :
      D.rebuild (D.base (M.run M.start xs)) (D.filter (M.run M.start xs)) =
        M.run M.start xs :=
    (state_check_sound M D depth h (M.run M.start xs)).1.2.2
  calc
    M.run M.start xs =
        D.rebuild (D.base (M.run M.start xs)) (D.filter (M.run M.start xs)) :=
      hinverse.symm
    _ = D.rebuild (D.base (M.run M.start xs)) (filter2Run xs) :=
      congrArg (D.rebuild (D.base (M.run M.start xs))) hfilter

/-- Once the exact finite checks pass at depth four, reuse the imported
obstruction for arbitrary accepting labels and arbitrary certificate rows.
This theorem does not assert that any concrete table has passed the checks. -/
theorem checked_no_sink_certificate {N B : Nat} (M : DFA N)
    (D : FiniteCoordinateData N B) (h : Certificate M D 4)
    (productRows : List (ProductRow N)) (safetyRows : List (SafetyRow N)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  exact depth_four_filter2_no_sink_certificate M
    (certifiedCoordinate M D 4 h)
    (fun _ : Nat => ())
    (fun b f (_ : Unit) => D.rebuild b f)
    (fun xs hlegal => checked_reconstruction M D 4 h xs hlegal)
    productRows safetyRows

#print axioms checkWindow_sound
#print axioms checkWindow_join
#print axioms checked_step_matches_raw
#print axioms checked_base_matches_raw
#print axioms checked_raw_bounds
#print axioms certifiedCoordinate
#print axioms checked_reconstruction
#print axioms checked_no_sink_certificate

end Agent104.DFASafety.Original196FiniteDepthCertificate0001
