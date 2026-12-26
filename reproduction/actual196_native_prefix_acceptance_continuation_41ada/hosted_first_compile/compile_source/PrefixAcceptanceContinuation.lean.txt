import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules

/-!
Ordered deltas of the retained Learner.prefix and Learner.acceptance methods.

The finite request is represented last-letter first, so removing its head
is exactly the recursive parent call.  Every cache test occurs while
descending, before any prefix is inserted on the return path.  The original
cache therefore suffices for this one-call emission specification, even if
that cache is not prefix closed.

The pool is a caller-supplied final lookup.  The theorem neither allocates
identifiers nor checks an actual Python trace.  Its agreement assumptions
mention only the finite requested prefix chain and the requested acceptance
keys.  An old CNF is retained under exactly the same numeric assignment.
-/
namespace Agent104.DFASafety.NativeCNF.PrefixAcceptanceContinuation

open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive PhysicalKey where
  | d (source letter target : Nat)
  | s (letters : List Nat) (state : Nat)
  | e (state slot : Nat)
  | accept (letters : List Nat) (center : Option Nat)
  deriving DecidableEq, Repr

/-- A request is last-letter first; its interpreted word keeps the original
left-to-right letter order. -/
def letters : List (Fin 19) → List Nat
  | [] => []
  | q :: parent => letters parent ++ [q.val]

/-- Exact inverse of the original None/ordinary-center terminal-slot map. -/
def nativeCenter (slot : Fin 11) : Option Nat :=
  if slot.val = 0 then none else some (slot.val - 1)

def requestedSample (rev : List (Fin 19)) (slot : Fin 11) : Sample :=
  ⟨letters rev, slot⟩

def wordKey (rev : List (Fin 19)) (slot : Fin 11) :
    List Nat × Option Nat :=
  (letters rev, nativeCenter slot)

/-- These equations are finite: only this request's prefixes and letters
are mentioned.  A cached prefix still uses its existing state identifiers. -/
def PrefixAgreement {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) : List (Fin 19) → Prop
  | [] => ∀ a : Fin N, label (pool (.s [] a.val)) = Atom.s [] a
  | q :: parent =>
      PrefixAgreement pool label parent ∧
      (∀ a : Fin N,
        label (pool (.s (letters (q :: parent)) a.val)) =
          Atom.s (letters (q :: parent)) a) ∧
      (∀ a b : Fin N,
        label (pool (.d a.val q.val b.val)) = Atom.d a q b)

structure AcceptanceAgreement {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (rev : List (Fin 19)) (slot : Fin 11) : Prop where
  prefix_keys : PrefixAgreement pool label rev
  terminal : ∀ a : Fin N,
    label (pool (.e a.val slot.val)) = Atom.e a slot
  acceptance :
    label (pool (.accept (letters rev) (nativeCenter slot))) =
      Atom.accept (requestedSample rev slot)

/-- Ascending first state, then ascending larger second state: the original
itertools.combinations(range(N), 2) order. -/
private def orderedPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun a =>
    ((List.finRange N).filter fun b => decide (a.val < b.val)).map fun b => (a, b)

private def stateCNF (N : Nat) (pool : PhysicalKey → Nat)
    (xs : List Nat) : Std.Sat.CNF Nat :=
  ((List.finRange N).map fun a => (pool (.s xs a.val), true)) ::
    (orderedPairs N).map fun p =>
      [(pool (.s xs p.1.val), false), (pool (.s xs p.2.val), false)]

private def stateRules (N : Nat) (xs : List Nat) : List (Rule N) :=
  .sTotal xs :: (orderedPairs N).map fun p => .sDistinct xs p.1 p.2

/-- The child one-hot block precedes the source-major/target-major rows. -/
private def childCNF (N : Nat) (pool : PhysicalKey → Nat)
    (parent : List (Fin 19)) (q : Fin 19) : Std.Sat.CNF Nat :=
  stateCNF N pool (letters parent ++ [q.val]) ++
  ((List.finRange N).flatMap fun a =>
    (List.finRange N).map fun b =>
      [(pool (.s (letters parent) a.val), false),
       (pool (.d a.val q.val b.val), false),
       (pool (.s (letters parent ++ [q.val]) b.val), true)])

private def childRules (N : Nat) (parent : List (Fin 19))
    (q : Fin 19) : List (Rule N) :=
  stateRules N (letters parent ++ [q.val]) ++
  ((List.finRange N).flatMap fun a =>
    (List.finRange N).map fun b => .sTransition (letters parent) q a b)

/-- The complete prefix-call delta.  A cached child returns immediately,
without visiting its parent.  The empty-prefix call emits no initial unit. -/
def prefixDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cached : List (List Nat)) : List (Fin 19) → Std.Sat.CNF Nat
  | [] => if [] ∈ cached then [] else stateCNF N pool []
  | q :: parent =>
      if letters (q :: parent) ∈ cached then []
      else prefixDelta N pool cached parent ++ childCNF N pool parent q

def prefixRules (N : Nat) (cached : List (List Nat)) :
    List (Fin 19) → List (Rule N)
  | [] => if [] ∈ cached then [] else stateRules N []
  | q :: parent =>
      if letters (q :: parent) ∈ cached then []
      else prefixRules N cached parent ++ childRules N parent q

/-- For each state, forward is immediately followed by backward. -/
private def acceptanceRows (N : Nat) (pool : PhysicalKey → Nat)
    (rev : List (Fin 19)) (slot : Fin 11) : Std.Sat.CNF Nat :=
  (List.finRange N).flatMap fun a =>
    [[(pool (.s (letters rev) a.val), false),
      (pool (.accept (letters rev) (nativeCenter slot)), false),
      (pool (.e a.val slot.val), true)],
     [(pool (.s (letters rev) a.val), false),
      (pool (.accept (letters rev) (nativeCenter slot)), true),
      (pool (.e a.val slot.val), false)]]

private def acceptanceRowRules (N : Nat) (rev : List (Fin 19))
    (slot : Fin 11) : List (Rule N) :=
  (List.finRange N).flatMap fun a =>
    [.acceptForward (requestedSample rev slot) a,
     .acceptBackward (requestedSample rev slot) a]

/-- The complete acceptance-call delta.  This operation introduces the
acceptance equivalence, without adding a positive or negative sample unit. -/
def acceptanceDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cachedPrefixes : List (List Nat))
    (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) : Std.Sat.CNF Nat :=
  if wordKey rev slot ∈ cachedWords then []
  else prefixDelta N pool cachedPrefixes rev ++ acceptanceRows N pool rev slot

def acceptanceRules (N : Nat) (cachedPrefixes : List (List Nat))
    (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11) : List (Rule N) :=
  if wordKey rev slot ∈ cachedWords then []
  else prefixRules N cachedPrefixes rev ++ acceptanceRowRules N rev slot

private theorem orderedPairs_ne {N : Nat} (p : Fin N × Fin N)
    (hp : p ∈ orderedPairs N) : p.1 ≠ p.2 := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hlt : a.val < b.val :=
    of_decide_eq_true (List.mem_filter.mp hb).2
  intro hab
  exact (Nat.ne_of_lt hlt) (congrArg Fin.val hab)

private theorem prefix_current {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (rev : List (Fin 19))
    (h : PrefixAgreement pool label rev) :
    ∀ a : Fin N, label (pool (.s (letters rev) a.val)) =
      Atom.s (letters rev) a := by
  cases rev with
  | nil => exact h
  | cons q parent => exact h.2.1

private theorem state_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (xs : List Nat)
    (hs : ∀ a : Fin N, label (pool (.s xs a.val)) = Atom.s xs a) :
    (stateCNF N pool xs).relabel label =
      (stateRules N xs).map Rule.clause := by
  simp only [stateCNF, stateRules, Std.Sat.CNF.relabel,
    Std.Sat.CNF.Clause.relabel, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, Rule.clause, hs]

private theorem child_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (parent : List (Fin 19)) (q : Fin 19)
    (h : PrefixAgreement pool label (q :: parent)) :
    (childCNF N pool parent q).relabel label =
      (childRules N parent q).map Rule.clause := by
  have hs := prefix_current pool label parent h.1
  have ht : ∀ a : Fin N,
      label (pool (.s (letters parent ++ [q.val]) a.val)) =
        Atom.s (letters parent ++ [q.val]) a := h.2.1
  have hd := h.2.2
  simp only [childCNF, childRules, Std.Sat.CNF.relabel_append,
    List.map_append, state_relabel pool label (letters parent ++ [q.val]) ht]
  simp only [Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel, List.map_flatMap,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    Rule.clause, hs, ht, hd]

/-- Whole ordered prefix-delta coverage, including cache early returns,
parent-before-child recursion, one-hot pair order, and literal polarity. -/
theorem prefix_delta_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cached : List (List Nat))
    (rev : List (Fin 19)) (h : PrefixAgreement pool label rev) :
    (prefixDelta N pool cached rev).relabel label =
      (prefixRules N cached rev).map Rule.clause := by
  revert h
  induction rev with
  | nil =>
      intro h
      by_cases hc : [] ∈ cached
      · simp only [prefixDelta, prefixRules, hc, ite_true,
          Std.Sat.CNF.relabel, List.map_nil]
      · simp only [prefixDelta, prefixRules, hc, ite_false]
        exact state_relabel pool label [] h
  | cons q parent ih =>
      intro h
      by_cases hc : letters (q :: parent) ∈ cached
      · simp only [prefixDelta, prefixRules, hc, ite_true,
          Std.Sat.CNF.relabel, List.map_nil]
      · simp only [prefixDelta, prefixRules, hc, ite_false,
          Std.Sat.CNF.relabel_append, List.map_append]
        rw [ih h.1, child_relabel pool label parent q h]

private theorem acceptance_rows_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (rev : List (Fin 19)) (slot : Fin 11)
    (h : AcceptanceAgreement pool label rev slot) :
    (acceptanceRows N pool rev slot).relabel label =
      (acceptanceRowRules N rev slot).map Rule.clause := by
  have hs := prefix_current pool label rev h.prefix_keys
  simp only [acceptanceRows, acceptanceRowRules,
    Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel,
    List.map_flatMap, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, Rule.clause, requestedSample,
    hs, h.acceptance, h.terminal]

/-- Whole ordered acceptance-delta coverage.  A word-cache hit emits nothing;
otherwise the prefix delta precedes the per-state interleaved equivalence. -/
theorem acceptance_delta_relabel {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cachedPrefixes : List (List Nat))
    (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11)
    (h : AcceptanceAgreement pool label rev slot) :
    (acceptanceDelta N pool cachedPrefixes cachedWords rev slot).relabel label =
      (acceptanceRules N cachedPrefixes cachedWords rev slot).map Rule.clause := by
  by_cases hc : wordKey rev slot ∈ cachedWords
  · simp only [acceptanceDelta, acceptanceRules, hc, ite_true,
      Std.Sat.CNF.relabel, List.map_nil]
  · simp only [acceptanceDelta, acceptanceRules, hc, ite_false,
      Std.Sat.CNF.relabel_append, List.map_append]
    rw [prefix_delta_relabel pool label cachedPrefixes rev h.prefix_keys,
      acceptance_rows_relabel pool label rev slot h]

private theorem state_rules_hold {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) (xs : List Nat) :
    ∀ r ∈ stateRules N xs, Holds M rc x r.clause := by
  intro r hr
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact s_total M rc x xs
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact s_distinct M rc x xs p.1 p.2 (orderedPairs_ne p hp)

private theorem child_rules_hold {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (parent : List (Fin 19)) (q : Fin 19) :
    ∀ r ∈ childRules N parent q, Holds M rc x r.clause := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact state_rules_hold M rc x (letters parent ++ [q.val]) r h
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact s_transition M rc x (letters parent) q a b

private theorem prefix_rules_hold {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (cached : List (List Nat)) (rev : List (Fin 19)) :
    ∀ r ∈ prefixRules N cached rev, Holds M rc x r.clause := by
  induction rev with
  | nil =>
      intro r hr
      by_cases hc : [] ∈ cached
      · simp only [prefixRules, hc, ite_true] at hr
        cases hr
      · simp only [prefixRules, hc, ite_false] at hr
        exact state_rules_hold M rc x [] r hr
  | cons q parent ih =>
      intro r hr
      by_cases hc : letters (q :: parent) ∈ cached
      · simp only [prefixRules, hc, ite_true] at hr
        cases hr
      · simp only [prefixRules, hc, ite_false] at hr
        rcases List.mem_append.mp hr with h | h
        · exact ih r h
        · exact child_rules_hold M rc x parent q r h

private theorem acceptance_rows_hold {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (rev : List (Fin 19)) (slot : Fin 11) :
    ∀ r ∈ acceptanceRowRules N rev slot, Holds M rc x r.clause := by
  intro r hr
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with h | h
  · subst r
    exact accept_forward M rc x (requestedSample rev slot) a
  · have heq : r = .acceptBackward (requestedSample rev slot) a :=
      List.mem_singleton.mp h
    rw [heq]
    exact accept_backward M rc x (requestedSample rev slot) a

private theorem transfer_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (label : Nat → Atom N) (cnf : Std.Sat.CNF Nat) (rules : List (Rule N))
    (heq : cnf.relabel label = rules.map Rule.clause)
    (hr : ∀ r ∈ rules, Holds M rc x r.clause) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) cnf := by
  have ht : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x))
      (rules.map Rule.clause) := by
    apply cnfHolds_sat
    intro c hc
    obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hc
    exact hr r hm
  change cnf.eval (truthAssignment (Meaning M rc x) ∘ label) = true
  rw [← Std.Sat.CNF.eval_relabel label (truthAssignment (Meaning M rc x)) cnf, heq]
  exact ht

/-- Prefix insertion is satisfied by the original DFA interpretation,
with the caller's Rc and x relations left exactly as supplied. -/
theorem prefix_delta_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cached : List (List Nat)) (rev : List (Fin 19))
    (h : PrefixAgreement pool label rev) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (prefixDelta N pool cached rev) :=
  transfer_same_assignment M rc x label (prefixDelta N pool cached rev)
    (prefixRules N cached rev)
    (prefix_delta_relabel pool label cached rev h)
    (prefix_rules_hold M rc x cached rev)

/-- Appending one acceptance-call delta preserves the SAME assignment of
every old clause.  No replacement Rc witness, state renumbering, new label,
sample-fact premise, or unproved full-CNF equality is introduced. -/
theorem acceptance_delta_preserves_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cachedPrefixes : List (List Nat))
    (cachedWords : List (List Nat × Option Nat))
    (rev : List (Fin 19)) (slot : Fin 11)
    (h : AcceptanceAgreement pool label rev slot) (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ acceptanceDelta N pool cachedPrefixes cachedWords rev slot) := by
  have hr : ∀ r ∈ acceptanceRules N cachedPrefixes cachedWords rev slot,
      Holds M rc x r.clause := by
    intro r hm
    by_cases hc : wordKey rev slot ∈ cachedWords
    · simp only [acceptanceRules, hc, ite_true] at hm
      cases hm
    · simp only [acceptanceRules, hc, ite_false] at hm
      rcases List.mem_append.mp hm with hp | ha
      · exact prefix_rules_hold M rc x cachedPrefixes rev r hp
      · exact acceptance_rows_hold M rc x rev slot r ha
  have hnew := transfer_same_assignment M rc x label
    (acceptanceDelta N pool cachedPrefixes cachedWords rev slot)
    (acceptanceRules N cachedPrefixes cachedWords rev slot)
    (acceptance_delta_relabel pool label cachedPrefixes cachedWords rev slot h) hr
  change Std.Sat.CNF.eval (truthAssignment (Meaning M rc x) ∘ label) old = true at hold
  change Std.Sat.CNF.eval (truthAssignment (Meaning M rc x) ∘ label)
    (acceptanceDelta N pool cachedPrefixes cachedWords rev slot) = true at hnew
  change Std.Sat.CNF.eval (truthAssignment (Meaning M rc x) ∘ label)
    (old ++ acceptanceDelta N pool cachedPrefixes cachedWords rev slot) = true
  rw [Std.Sat.CNF.eval_append, hold, hnew]
  rfl

#print axioms prefix_delta_relabel
#print axioms acceptance_delta_relabel
#print axioms prefix_delta_same_assignment
#print axioms acceptance_delta_preserves_same_assignment

end Agent104.DFASafety.NativeCNF.PrefixAcceptanceContinuation
