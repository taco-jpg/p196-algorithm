import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator

/-! Executable finite certificates and signed numeric compact clauses.
This new source is UNCOMPILED. The only proposed emission uses existing Rc/d IDs.
The certificate checks the accepted literal quotient routes, not a caller claim.
No solver, Python emitter, or full-CNF correspondence is asserted by this file. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev CanonicalIndex := {i : Fin 45 // profileRep i.val = i.val}
abbrev Pivot (N : Nat) := CanonicalIndex × (Fin N × Fin N)

def cell {N : Nat} (pivot : Pivot N) : ReachDepth.Cell N :=
  (pivot.1.val.val, pivot.2)

/-- Rc uses the canonical native index; the Python boundary maps that index
to the exact existing native tuple, with coordinates a,b in this order. -/
inductive NativeKey (N : Nat) where
  | rc (index : CanonicalIndex) (a b : Fin N)
  | d (a : Fin N) (letter : Fin 19) (successor : Fin N)

structure ExistingIds (N : Nat) where
  value : NativeKey N → Nat
  positive : ∀ key, 0 < value key
  injective : ∀ key1 key2, value key1 = value key2 → key1 = key2

def pivotKey {N : Nat} (pivot : Pivot N) : NativeKey N :=
  .rc pivot.1 pivot.2.1 pivot.2.2

/-- Standard signed DIMACS interpretation; zero is not a literal. -/
def LiteralHolds (assignment : Nat → Bool) : Int → Prop
  | .ofNat n => 0 < n ∧ assignment n = true
  | .negSucc n => assignment (n + 1) = false

def ClauseHolds (assignment : Nat → Bool) (literals : List Int) : Prop :=
  ∃ literal ∈ literals, LiteralHolds assignment literal

/-- The positive-ID preflight is essential: id=0 is not accepted. -/
def negativeId (id : Nat) : Int := .negSucc (id - 1)

theorem negative_id_is_signed_negation (id : Nat) (hpositive : 0 < id) :
    negativeId id = -(Int.ofNat id) := by
  cases id with
  | zero => exact False.elim (Nat.lt_irrefl 0 hpositive)
  | succ n => rfl

private theorem negative_id_holds (assignment : Nat → Bool)
    (id : Nat) (hpositive : 0 < id) :
    LiteralHolds assignment (negativeId id) ↔ assignment id = false := by
  cases id with
  | zero => exact False.elim (Nat.lt_irrefl 0 hpositive)
  | succ n => rfl

/-- Exact q-major, then letter-major order of the original Python d keys. -/
def numericClause {N : Nat} (ids : ExistingIds N)
    (reference : DFA N) (pivot : Pivot N) : List Int :=
  negativeId (ids.value (pivotKey pivot)) ::
    (List.ofFn (fun a : Fin N => a)).flatMap (fun a =>
      List.ofFn (fun letter : Fin 19 =>
        negativeId (ids.value (.d a letter (reference.step a letter.val)))))

private theorem repeated_length {α : Type} (xs : List α) (f : α → List Int)
    (hlen : ∀ x, (f x).length = 19) :
    (xs.flatMap f).length = xs.length * 19 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hlen x, ih]
      omega

theorem numeric_clause_length {N : Nat} (ids : ExistingIds N)
    (reference : DFA N) (pivot : Pivot N) :
    (numericClause ids reference pivot).length = 1 + 19 * N := by
  unfold numericClause
  rw [List.length_cons, repeated_length]
  · simp only [List.length_ofFn]
    omega
  · intro a
    simp only [List.length_ofFn]

structure Interpretation {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) (B : Encoding.BooleanDFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop where
  rc_atom : ∀ index a b,
    assignment (ids.value (.rc index a b)) = true ↔ rc index.val.val a b
  transition_atom : ∀ a letter successor,
    assignment (ids.value (.d a letter successor)) = B.d a letter successor

private theorem bool_false_iff_not_true (b : Bool) :
    b = false ↔ ¬ b = true := by
  cases b <;> simp

private theorem numeric_truth_iff {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) (reference : DFA N) (pivot : Pivot N) :
    ClauseHolds assignment (numericClause ids reference pivot) ↔
      assignment (ids.value (pivotKey pivot)) = false ∨
      ∃ a : Fin N, ∃ letter : Fin 19,
        assignment (ids.value (.d a letter (reference.step a letter.val))) = false := by
  constructor
  · rintro ⟨literal, hmember, htrue⟩
    rcases List.mem_cons.mp hmember with hpivot | htransition
    · rw [hpivot] at htrue
      exact Or.inl ((negative_id_holds assignment _ (ids.positive _)).1 htrue)
    · obtain ⟨a, _ha, hletter⟩ := List.mem_flatMap.mp htransition
      obtain ⟨letter, hequal⟩ := List.mem_ofFn.mp hletter
      rw [← hequal] at htrue
      exact Or.inr ⟨a, letter,
        (negative_id_holds assignment _ (ids.positive _)).1 htrue⟩
  · intro h
    rcases h with hpivot | ⟨a, letter, htransition⟩
    · refine ⟨negativeId (ids.value (pivotKey pivot)),
        (by unfold numericClause; exact List.mem_cons.mpr (Or.inl rfl)), ?_⟩
      exact (negative_id_holds assignment _ (ids.positive _)).2 hpivot
    · refine ⟨negativeId (ids.value (.d a letter (reference.step a letter.val))),
        List.mem_cons_of_mem _ ?_, ?_⟩
      · apply List.mem_flatMap.mpr
        exact ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, List.mem_ofFn.mpr ⟨letter, rfl⟩⟩
      · exact (negative_id_holds assignment _ (ids.positive _)).2 htransition

/-- This is the numeric correspondence, under the original one-hot rows
and the explicitly interpreted existing Rc and transition IDs. -/
theorem numeric_clause_iff {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) (B : Encoding.BooleanDFA N)
    (honehot : B.OneHot) (rc : Nat → Fin N → Fin N → Prop)
    (hinterpretation : Interpretation ids assignment B rc)
    (reference : DFA N) (pivot : Pivot N) :
    ClauseHolds assignment (numericClause ids reference pivot) ↔
      Clause reference (cell pivot) B.toDFA rc := by
  rw [numeric_truth_iff]
  have hpivot :
      assignment (ids.value (pivotKey pivot)) = false ↔
      ¬ rc pivot.1.val.val pivot.2.1 pivot.2.2 := by
    rw [pivotKey, bool_false_iff_not_true, hinterpretation.rc_atom]
  have htransition (a : Fin N) (letter : Fin 19) :
      assignment (ids.value (.d a letter (reference.step a letter.val))) = false ↔
      B.toDFA.step a letter.val ≠ reference.step a letter.val := by
    rw [hinterpretation.transition_atom, bool_false_iff_not_true,
      B.transition_iff honehot]
  change _ ↔ (¬ rc pivot.1.val.val pivot.2.1 pivot.2.2 ∨
    ∃ a : Fin N, ∃ letter : Fin 19,
      B.toDFA.step a letter.val ≠ reference.step a letter.val)
  constructor
  · intro h
    rcases h with h | ⟨a, letter, h⟩
    · exact Or.inl (hpivot.1 h)
    · exact Or.inr ⟨a, letter, (htransition a letter).1 h⟩
  · intro h
    rcases h with h | ⟨a, letter, h⟩
    · exact Or.inl (hpivot.2 h)
    · exact Or.inr ⟨a, letter, (htransition a letter).2 h⟩

def nextCell {N : Nat} (reference : DFA N) (c : ReachDepth.Cell N)
    (row : (Nat × Nat) × (List Nat × Nat)) : ReachDepth.Cell N :=
  (row.1.1, (reference.step c.2.1 row.1.2, reference.step c.2.2 row.2.2))

def ClosedCertificate {N : Nat} (reference : DFA N)
    (cells : List (ReachDepth.Cell N)) : Prop :=
  (profileRep 0, (reference.start, reference.start)) ∈ cells ∧
    ∀ c ∈ cells, ∀ row ∈ IncomingProfile.Quotient.Table.routeRows,
      c.1 ∈ row.2.1 → nextCell reference c row ∈ cells

/-- Finite Boolean check, reflected below. Supersets of Reach are allowed;
the pivot must be outside the supplied seed-containing closed set. -/
def checkCertificate {N : Nat} (reference : DFA N)
    (cells : List (ReachDepth.Cell N)) (pivot : Pivot N) : Bool :=
  (decide ((profileRep 0, (reference.start, reference.start)) ∈ cells) &&
    cells.all (fun c => IncomingProfile.Quotient.Table.routeRows.all (fun row =>
      boolImplies (decide (c.1 ∈ row.2.1))
        (decide (nextCell reference c row ∈ cells))))) &&
    decide (cell pivot ∉ cells)

private theorem checkCertificate_iff {N : Nat} (reference : DFA N)
    (cells : List (ReachDepth.Cell N)) (pivot : Pivot N) :
    checkCertificate reference cells pivot = true ↔
      ClosedCertificate reference cells ∧ cell pivot ∉ cells := by
  simp only [checkCertificate, ClosedCertificate, Bool.and_eq_true,
    List.all_eq_true, boolImplies_iff, decide_eq_true_eq]

private theorem closed_contains_reach {N : Nat} (reference : DFA N)
    (cells : List (ReachDepth.Cell N)) (hclosed : ClosedCertificate reference cells)
    {target : Nat} {a b : Fin N} (hr : Reach reference target a b) :
    (target, (a, b)) ∈ cells := by
  induction hr with
  | initial => exact hclosed.1
  | @step i letter target out a b hi hl hrow previous ih =>
      have ht : target < 45 :=
        (native_step_rows_sound i letter hi hl (target, out) hrow).1.2
      have hrt : profileRep target < 45 :=
        IncomingProfile.Quotient.Table.rep_retraction.bounded target ht
      have hfixed : profileRep (profileRep target) = profileRep target :=
        IncomingProfile.Quotient.Table.rep_retraction.idempotent target ht
      have hrow' : (profileRep target, out) ∈ stepRows i letter :=
        (IncomingProfile.Table.compatible.incoming i hi letter hl
          target (profileRep target) ht hrt hfixed.symm out).1 hrow
      have htr : IncomingProfile.Quotient.Triple profileRep
          (profileRep target) letter out :=
        ⟨hrt, hfixed, hl, i, hi, hrow'⟩
      have hm := (IncomingProfile.Quotient.Table.routeRows_mem_iff
        (profileRep target) letter out
        (IncomingProfile.Quotient.qSourceSet profileRep (profileRep target) letter out)).2
          ⟨htr, rfl⟩
      have hs := (IncomingProfile.Quotient.qSourceSet_mem_iff profileRep
        (profileRep i) (profileRep target) letter out).2 ⟨i, hi, hrow', rfl⟩
      exact hclosed.2 (profileRep i, (a, b)) ih _ hm hs

theorem checked_certificate_unreachable {N : Nat} (reference : DFA N)
    (cells : List (ReachDepth.Cell N)) (pivot : Pivot N)
    (hchecked : checkCertificate reference cells pivot = true) :
    ¬ Reach reference (cell pivot).1 (cell pivot).2.1 (cell pivot).2.2 := by
  obtain ⟨hclosed, hexcluded⟩ := (checkCertificate_iff reference cells pivot).1 hchecked
  intro hreach
  exact hexcluded (closed_contains_reach reference cells hclosed hreach)

private theorem pivot_mem {N : Nat} (pivot : Pivot N) :
    cell pivot ∈ rcCandidates N := by
  classical
  apply List.mem_filter.mpr
  refine ⟨separatorAcceptedMemVertices (cell pivot) pivot.1.val.isLt, ?_⟩
  simpa only [cell, decide_eq_true_eq] using pivot.1.property

/-- The checked finite certificate and exact integer-literal interpretation
give one valid clause for the SAME supported witness of the candidate DFA. -/
theorem checked_numeric_clause_valid {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) (B : Encoding.BooleanDFA N)
    (honehot : B.OneHot) (rc : Nat → Fin N → Fin N → Prop)
    (hinterpretation : Interpretation ids assignment B rc)
    (reference : DFA N) (cells : List (ReachDepth.Cell N)) (pivot : Pivot N)
    (hchecked : checkCertificate reference cells pivot = true)
    (hcuts : CutSupport B.toDFA rc) :
    ClauseHolds assignment (numericClause ids reference pivot) := by
  apply (numeric_clause_iff ids assignment B honehot rc hinterpretation reference pivot).2
  exact valid_for_native_DFA reference (cell pivot) (pivot_mem pivot)
    (checked_certificate_unreachable reference cells pivot hchecked) B.toDFA rc hcuts

/-- Exact falsity against the supplied positive-ID assignment. This endpoint
does not label that assignment a solver model or an accepted DFA candidate. -/
theorem numeric_clause_rejects_reference {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) (reference : DFA N) (pivot : Pivot N)
    (hpivot : assignment (ids.value (pivotKey pivot)) = true)
    (htransition : ∀ a : Fin N, ∀ letter : Fin 19,
      assignment (ids.value (.d a letter (reference.step a letter.val))) = true) :
    ¬ ClauseHolds assignment (numericClause ids reference pivot) := by
  intro hclause
  rcases (numeric_truth_iff ids assignment reference pivot).1 hclause with
    hfalse | ⟨a, letter, hfalse⟩
  · rw [hpivot] at hfalse
    contradiction
  · rw [htransition a letter] at hfalse
    contradiction

#print axioms negative_id_is_signed_negation
#print axioms numeric_clause_length
#print axioms numeric_clause_iff
#print axioms checked_certificate_unreachable
#print axioms checked_numeric_clause_valid
#print axioms numeric_clause_rejects_reference
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric
