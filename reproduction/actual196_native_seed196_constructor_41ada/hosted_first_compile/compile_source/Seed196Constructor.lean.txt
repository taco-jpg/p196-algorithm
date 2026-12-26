import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules

/-!
The ordered seed-196 constructor fragment of the retained native Learner.
This fragment ends immediately after the first positive seed unit.  It does
not include warmups, ICE refinements, monitor/closure rows, or modern adapters.

The pool below is read-only: its keys spell the four existing Python tuple
families.  No identifier is allocated, renumbered, or assigned afresh.
Agreement with a concrete saved pool and the relation between this ordered
specification and an executed Python trace remain separate obligations.
-/
namespace Agent104.DFASafety.NativeCNF.Seed196Constructor

open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original Python fold_integer(196) is ((7,), 9).
The native center slot is 10; its existing Lean meaning is some 18. -/
def seedSample : Sample := ⟨[7], ⟨10, by decide⟩⟩

def seedLetter : Fin 19 := ⟨7, by decide⟩

def initialState {N : Nat} (hN : 0 < N) : Fin N := ⟨0, hN⟩

/-- Actual tuple tags and coordinate order used by ice_sat.py. -/
inductive PhysicalKey where
  | d (source letter target : Nat)
  | s (xs : List Nat) (state : Nat)
  | e (state slot : Nat)
  | accept (letters : List Nat) (center : Option Nat)
  deriving DecidableEq, Repr

/-- Only compatibility with the SAME label is assumed; this is not a
claim that an unexamined live pool has already supplied these equations. -/
structure PoolLabelAgreement {N : Nat}
    (pool : PhysicalKey → Nat) (label : Nat → Atom N) : Prop where
  d : ∀ (a : Fin N) (q : Fin 19) (b : Fin N),
    label (pool (.d a.val q.val b.val)) = Atom.d a q b
  sEmpty : ∀ a : Fin N,
    label (pool (.s [] a.val)) = Atom.s [] a
  sSeed : ∀ a : Fin N,
    label (pool (.s [7] a.val)) = Atom.s [7] a
  eSeed : ∀ a : Fin N,
    label (pool (.e a.val 10)) = Atom.e a seedSample.slot
  accept196 : label (pool (.accept [7] (some 9))) = Atom.accept seedSample

/-- Ascending outer state, then ascending larger inner state.  This is the
pair order used by itertools.combinations(range(N), 2). -/
def orderedPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun a =>
    ((List.finRange N).filter fun b => decide (a.val < b.val)).map fun b => (a, b)

/-- The positive clause precedes the ordered negative pairs. -/
def oneHot {N : Nat} (v : Fin N → Nat) : Std.Sat.CNF Nat :=
  ((List.finRange N).map fun a => (v a, true)) ::
    (orderedPairs N).map fun p => [(v p.1, false), (v p.2, false)]

def oneHotRules {N : Nat} (total : Rule N)
    (distinct : Fin N → Fin N → Rule N) : List (Rule N) :=
  total :: (orderedPairs N).map fun p => distinct p.1 p.2

/-- Independent numeric construction, retaining every clause and literal in
the order of the constructor, prefix, acceptance, and add_positive. -/
def constructorCNF {N : Nat} (hN : 0 < N)
    (pool : PhysicalKey → Nat) : Std.Sat.CNF Nat :=
  ((List.finRange N).flatMap fun a =>
    (List.finRange 19).flatMap fun q =>
      oneHot fun b : Fin N => pool (.d a.val q.val b.val)) ++
  oneHot (fun a : Fin N => pool (.s [] a.val)) ++
  [[(pool (.s [] (initialState hN).val), true)]] ++
  oneHot (fun a : Fin N => pool (.s [7] a.val)) ++
  ((List.finRange N).flatMap fun a =>
    (List.finRange N).map fun b =>
      [(pool (.s [] a.val), false),
       (pool (.d a.val 7 b.val), false),
       (pool (.s [7] b.val), true)]) ++
  ((List.finRange N).flatMap fun a =>
    [[(pool (.s [7] a.val), false),
      (pool (.accept [7] (some 9)), false),
      (pool (.e a.val 10), true)],
     [(pool (.s [7] a.val), false),
      (pool (.accept [7] (some 9)), true),
      (pool (.e a.val 10), false)]]) ++
  [[(pool (.accept [7] (some 9)), true)]]

/-- The corresponding complete ordered rule list for this fragment. -/
def constructorRules {N : Nat} (hN : 0 < N) : List (Rule N) :=
  ((List.finRange N).flatMap fun a =>
    (List.finRange 19).flatMap fun q =>
      oneHotRules (.dTotal a q) (.dDistinct a q)) ++
  oneHotRules (.sTotal []) (.sDistinct []) ++
  [.sRequired [] (initialState hN)] ++
  oneHotRules (.sTotal [7]) (.sDistinct [7]) ++
  ((List.finRange N).flatMap fun a =>
    (List.finRange N).map fun b => .sTransition [] seedLetter a b) ++
  ((List.finRange N).flatMap fun a =>
    [.acceptForward seedSample a, .acceptBackward seedSample a]) ++
  [.positive seedSample]

def constructorFacts : Facts :=
  { positive := [seedSample.word]
    negative := []
    implications := []
    required := [([], 0)]
    forbidden := [] }

private theorem orderedPairs_ne {N : Nat} (p : Fin N × Fin N)
    (hp : p ∈ orderedPairs N) : p.1 ≠ p.2 := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hlt : a.val < b.val :=
    of_decide_eq_true (List.mem_filter.mp hb).2
  intro hab
  exact (Nat.ne_of_lt hlt) (congrArg Fin.val hab)

private theorem oneHotRules_property {N : Nat}
    (P : Rule N → Prop) (total : Rule N)
    (distinct : Fin N → Fin N → Rule N)
    (ht : P total)
    (hd : ∀ a b, a ≠ b → P (distinct a b)) :
    ∀ r ∈ oneHotRules total distinct, P r := by
  intro r hr
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact ht
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact hd p.1 p.2 (orderedPairs_ne p hp)

private theorem constructorRules_property {N : Nat} (hN : 0 < N)
    (P : Rule N → Prop)
    (hdTotal : ∀ a q, P (.dTotal a q))
    (hdDistinct : ∀ a q b c, b ≠ c → P (.dDistinct a q b c))
    (hsTotal : ∀ xs, P (.sTotal xs))
    (hsDistinct : ∀ xs a b, a ≠ b → P (.sDistinct xs a b))
    (hsInitial : P (.sRequired [] (initialState hN)))
    (hsTransition : ∀ a b, P (.sTransition [] seedLetter a b))
    (haForward : ∀ a, P (.acceptForward seedSample a))
    (haBackward : ∀ a, P (.acceptBackward seedSample a))
    (hpositive : P (.positive seedSample)) :
    ∀ r ∈ constructorRules hN, P r := by
  intro r hr
  change r ∈
    ((List.finRange N).flatMap fun a =>
      (List.finRange 19).flatMap fun q =>
        oneHotRules (.dTotal a q) (.dDistinct a q)) ++
    oneHotRules (.sTotal []) (.sDistinct []) ++
    [.sRequired [] (initialState hN)] ++
    oneHotRules (.sTotal [7]) (.sDistinct [7]) ++
    ((List.finRange N).flatMap fun a =>
      (List.finRange N).map fun b => .sTransition [] seedLetter a b) ++
    ((List.finRange N).flatMap fun a =>
      [.acceptForward seedSample a, .acceptBackward seedSample a]) ++
    [.positive seedSample] at hr
  simp only [List.append_assoc] at hr
  rcases List.mem_append.mp hr with h | hr
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp ha
    exact oneHotRules_property P (.dTotal a q) (.dDistinct a q)
      (hdTotal a q) (hdDistinct a q) r hq
  rcases List.mem_append.mp hr with h | hr
  · exact oneHotRules_property P (.sTotal []) (.sDistinct [])
      (hsTotal []) (hsDistinct []) r h
  rcases List.mem_append.mp hr with h | hr
  · have heq : r = .sRequired [] (initialState hN) :=
      List.mem_singleton.mp h
    rw [heq]
    exact hsInitial
  rcases List.mem_append.mp hr with h | hr
  · exact oneHotRules_property P (.sTotal [7]) (.sDistinct [7])
      (hsTotal [7]) (hsDistinct [7]) r h
  rcases List.mem_append.mp hr with h | hr
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact hsTransition a b
  rcases List.mem_append.mp hr with h | hr
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp ha with h | h
    · subst r
      exact haForward a
    · have heq : r = .acceptBackward seedSample a :=
        List.mem_singleton.mp h
      rw [heq]
      exact haBackward a
  · have heq : r = .positive seedSample := List.mem_singleton.mp hr
    rw [heq]
    exact hpositive

/-- The fragment's finite facts are discharged by the original seed
acceptance and the existing fixed initial state, on this very DFA. -/
theorem constructor196_facts_sound {N : Nat} (M : DFA N)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) :
    FactsSound M constructorFacts := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change w ∈ [seedSample.word] at hw
    have heq : w = seedSample.word := List.mem_singleton.mp hw
    rw [heq]
    exact hseed
  · intro w hw
    change w ∈ ([] : List Word) at hw
    cases hw
  · intro e he
    change e ∈ ([] : List (Word × Word)) at he
    cases he
  · intro p hp
    change p ∈ [(([], 0) : List Nat × Nat)] at hp
    have heq : p = ([], 0) := List.mem_singleton.mp hp
    rw [heq]
    rfl
  · intro p hp
    change p ∈ ([] : List (List Nat × Nat)) at hp
    cases hp

/-- Every rule emitted by the finite constructor passes the already
accepted rule checker; no external list of proved sample facts is assumed. -/
theorem constructor196_rules_checked {N : Nat} (hN : 0 < N) :
    (constructorRules hN).all (Rule.check constructorFacts) = true := by
  apply List.all_eq_true.mpr
  refine constructorRules_property hN
    (fun r => r.check constructorFacts = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a q
    rfl
  · intro a q b c hbc
    simpa only [Rule.check, decide_eq_true_eq] using hbc
  · intro xs
    rfl
  · intro xs a b hab
    simpa only [Rule.check, decide_eq_true_eq] using hab
  · simp [Rule.check, constructorFacts, initialState]
  · intro a b
    rfl
  · intro a
    rfl
  · intro a
    rfl
  · simp [Rule.check, constructorFacts]

private theorem relabel_flatMap {N : Nat} {α : Type}
    (label : Nat → Atom N) (xs : List α) (f : α → Std.Sat.CNF Nat) :
    Std.Sat.CNF.relabel label (xs.flatMap f) =
      xs.flatMap fun a => Std.Sat.CNF.relabel label (f a) :=
  List.map_flatMap

private theorem dOneHot_relabel {N : Nat}
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (hlabel : PoolLabelAgreement pool label) (a : Fin N) (q : Fin 19) :
    (oneHot fun b : Fin N => pool (.d a.val q.val b.val)).relabel label =
      (oneHotRules (.dTotal a q) (.dDistinct a q)).map Rule.clause := by
  simp only [oneHot, oneHotRules, Std.Sat.CNF.relabel,
    Std.Sat.CNF.Clause.relabel, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, Rule.clause, hlabel.d]

private theorem sOneHot_relabel {N : Nat}
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (xs : List Nat)
    (hs : ∀ a : Fin N, label (pool (.s xs a.val)) = Atom.s xs a) :
    (oneHot fun a : Fin N => pool (.s xs a.val)).relabel label =
      (oneHotRules (.sTotal xs) (.sDistinct xs)).map Rule.clause := by
  simp only [oneHot, oneHotRules, Std.Sat.CNF.relabel,
    Std.Sat.CNF.Clause.relabel, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, Rule.clause, hs]

/-- Exact ordered whole-fragment coverage, including polarity, duplicated
occurrences and the two interleaved acceptance rows per state. -/
theorem constructor196_relabel {N : Nat} (hN : 0 < N)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (hlabel : PoolLabelAgreement pool label) :
    (constructorCNF hN pool).relabel label =
      (constructorRules hN).map Rule.clause := by
  have hd7 (a b : Fin N) :
      label (pool (.d a.val 7 b.val)) = Atom.d a seedLetter b :=
    hlabel.d a seedLetter b
  have he10 (a : Fin N) :
      label (pool (.e a.val 10)) = Atom.e a seedSample.slot :=
    hlabel.eSeed a
  have hs0 : label (pool (.s [] (initialState hN).val)) =
      Atom.s [] (initialState hN) := hlabel.sEmpty (initialState hN)
  simp only [constructorCNF, constructorRules, Std.Sat.CNF.relabel_append,
    relabel_flatMap, List.map_append, List.map_flatMap,
    dOneHot_relabel pool label hlabel,
    sOneHot_relabel pool label [] hlabel.sEmpty,
    sOneHot_relabel pool label [7] hlabel.sSeed]
  simp only [Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    Rule.clause, hd7, he10, hs0, hlabel.sEmpty, hlabel.sSeed, hlabel.accept196,
    seedSample, seedLetter, List.nil_append]

private theorem constructorRules_holds {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) (hN : 0 < N) :
    ∀ r ∈ constructorRules hN, Holds M rc x r.clause := by
  refine constructorRules_property hN
    (fun r => Holds M rc x r.clause) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun a q => d_total M rc x a q
  · exact fun a q b c hbc => d_distinct M rc x a q b c hbc
  · exact fun xs => s_total M rc x xs
  · exact fun xs a b hab => s_distinct M rc x xs a b hab
  · exact s_unit M rc x [] (initialState hN) rfl
  · exact fun a b => s_transition M rc x [] seedLetter a b
  · exact fun a => accept_forward M rc x seedSample a
  · exact fun a => accept_backward M rc x seedSample a
  · exact accept_positive M rc x seedSample hseed

/-- The SAME assignment used by the original pool theorem satisfies this
concrete constructor fragment.  The caller's Rc and input collector x are
preserved verbatim, and may be the witness already chosen for other rows.
This theorem neither changes them to Reach nor supplies CutSupport for an
arbitrary overmarked Rc relation. -/
theorem constructor196_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word))
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (hlabel : PoolLabelAgreement pool label) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (constructorCNF M.positive pool) := by
  have hrules :
      Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x))
        ((constructorRules M.positive).map Rule.clause) := by
    apply cnfHolds_sat
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact constructorRules_holds M rc x hseed M.positive r hr
  change (constructorCNF M.positive pool).eval
    (truthAssignment (Meaning M rc x) ∘ label) = true
  rw [← Std.Sat.CNF.eval_relabel label (truthAssignment (Meaning M rc x))
      (constructorCNF M.positive pool),
    constructor196_relabel M.positive pool label hlabel]
  exact hrules

#print axioms constructor196_facts_sound
#print axioms constructor196_rules_checked
#print axioms constructor196_relabel
#print axioms constructor196_same_assignment

end Agent104.DFASafety.NativeCNF.Seed196Constructor
