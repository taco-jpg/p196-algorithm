import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.ClosedPaths
import P196.Automata.BooleanCertificates.HornClosure.DFAArithmetic
import P196.Automata.BooleanCertificates.Extraction.DFAChecker

/-! Exact reachable-product witnesses for the canonical folded Horn rows.
This is the converse to the existing Horn soundness theorem. It concerns the
canonical Lean graph; native vendor-state and CNF identifier maps remain separate. -/
namespace Agent104.DFASafety.NativeEncodingCompleteness
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An arbitrary finite transition prefix, before a terminal is selected. -/
def PrefixAccepts (k : Nat) (q : Nat → Nat) (p : Nat → State) : Prop :=
  (∃ h, h ≤ 1 ∧ p 0 = initial h) ∧
    ∀ i, i < k → Transition (p i) (q i) (p (i + 1))

def inputPairs (k : Nat) (q : Nat → Nat) : List Nat :=
  List.ofFn (fun i : Fin k => q i.val)

def outputPairs (k : Nat) (q : Nat → Nat) (p : Nat → State) : List Nat :=
  List.ofFn (fun i : Fin k => emit (p i.val) (q i.val) (p (i.val + 1)).high)

/-- The least semantic product relation is represented by an actual finite prefix. -/
def ProductReachable {N : Nat} (M : DFA N)
    (s : State) (a b : Fin N) : Prop :=
  ∃ k q p, PrefixAccepts k q p ∧ p k = s ∧
    M.run M.start (inputPairs k q) = a ∧
    M.run M.start (outputPairs k q p) = b

theorem product_initial {N : Nat} (M : DFA N) (h : Nat) (hh : h ≤ 1) :
    ProductReachable M (initial h) M.start M.start := by
  refine ⟨0, (fun _ => 0), (fun _ => initial h), ?_, rfl, ?_, ?_⟩
  · exact ⟨⟨h, hh, rfl⟩, fun i hi => False.elim (by omega)⟩
  · simp [inputPairs]
  · simp [outputPairs]

theorem product_edge {N : Nat} (M : DFA N)
    (e : Table.Edge) (he : e ∈ Table.edges) (a b : Fin N)
    (hr : ProductReachable M e.source a b) :
    ProductReachable M e.target (M.step a e.input) (M.step b e.output) := by
  rcases hr with ⟨k, q, p, hp, hs, ha, hb⟩
  let q' : Nat → Nat := fun i => if i = k then e.input else q i
  let p' : Nat → State := fun i => if i = k + 1 then e.target else p i
  have hpi (i : Nat) (hi : i ≤ k) : p' i = p i := by
    simp only [p', if_neg (by omega : i ≠ k + 1)]
  have hqi (i : Nat) (hi : i < k) : q' i = q i := by
    simp only [q', if_neg (by omega : i ≠ k)]
  have hpnext : p' (k + 1) = e.target := by simp only [p', if_pos rfl]
  have hqnext : q' k = e.input := by simp only [q', if_pos rfl]
  have hin : inputPairs k q' = inputPairs k q := by
    unfold inputPairs
    congr 1
    funext i
    exact hqi i.val i.isLt
  have hout : outputPairs k q' p' = outputPairs k q p := by
    unfold outputPairs
    congr 1
    funext i
    rw [hpi i.val (by have := i.isLt; omega),
      hqi i.val i.isLt, hpi (i.val + 1) (by have := i.isLt; omega)]
  have hlast : emit (p' k) (q' k) (p' (k + 1)).high = e.output := by
    rw [hpi k (by omega), hs, hqnext, hpnext]
    exact (Table.edge_sound e he).2.2.2.symm
  refine ⟨k + 1, q', p', ?_, hpnext, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rcases hp.1 with ⟨h, hh, hstart⟩
      exact ⟨h, hh, (hpi 0 (by omega)).trans hstart⟩
    · intro i hi
      by_cases hik : i < k
      · rw [hpi i (by omega), hqi i hik, hpi (i + 1) (by omega)]
        exact hp.2 i hik
      · have hik : i = k := by omega
        subst i
        rw [hpi k (by omega), hs, hqnext, hpnext]
        exact (Table.edge_sound e he).2.2.1
  · change M.run M.start (List.ofFn (fun i : Fin (k + 1) => q' i.val)) = _
    rw [M.run_ofFn_succ]
    change M.step (M.run M.start (inputPairs k q')) (q' k) = _
    rw [hin, ha, hqnext]
  · change M.run M.start (List.ofFn (fun i : Fin (k + 1) =>
      emit (p' i.val) (q' i.val) (p' (i.val + 1)).high)) = _
    rw [M.run_ofFn_succ M.start
      (fun i => emit (p' i) (q' i) (p' (i + 1)).high) k]
    change M.step (M.run M.start (outputPairs k q' p'))
      (emit (p' k) (q' k) (p' (k + 1)).high) = _
    rw [hout, hb, hlast]

/-- Completing a reachable prefix with an original terminal creates a complete
accepting path. Closure therefore supplies exactly its terminal implication. -/
theorem prefix_terminal_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (k : Nat) (q : Nat → Nat) (p : Nat → State) (c : Option Nat)
    (hp : PrefixAccepts k q p) (ht : Terminal (p k) c)
    (ha : M.final (M.run M.start (inputPairs k q)) c = true) :
    M.final (M.run (M.run M.start (outputPairs k q p))
      (terminalExtra (p k) c).toList) (terminalCenter (p k) c) = true := by
  let L := 2 * k + c.toList.length
  let q' : Nat → Nat := fun i => if i = k then c.getD 0 else q i
  have hhalf : L / 2 = k := by
    cases c <;> simp only [L, Option.toList_none, Option.toList_some,
      List.length_nil, List.length_cons] <;> omega
  have hcenter : inputCenter L q' = c := by
    cases c with
    | none =>
      have he : L % 2 = 0 := by simp only [L, Option.toList_none, List.length_nil]; omega
      simp [inputCenter, he]
    | some v =>
      have he : L % 2 ≠ 0 := by
        simp only [L, Option.toList_some, List.length_cons, List.length_nil]
        omega
      simp only [inputCenter, if_neg he, hhalf, q', if_pos rfl, Option.getD_some]
  have hqi (i : Nat) (hi : i < k) : q' i = q i := by
    simp only [q', if_neg (by omega : i ≠ k)]
  have hacc : Accepts L q' p := by
    refine ⟨hp.1, ?_, ?_⟩
    · intro i hi
      have hik : i < k := by simpa only [hhalf] using hi
      rw [hqi i hik]
      exact hp.2 i hik
    · simpa only [hhalf, hcenter] using ht
  have hin : inputPairs k q' = inputPairs k q := by
    unfold inputPairs
    congr 1
    funext i
    exact hqi i.val i.isLt
  have hout : outputPairs k q' p = outputPairs k q p := by
    unfold outputPairs
    congr 1
    funext i
    rw [hqi i.val i.isLt]
  have hfold : foldPrefix L q' = ⟨inputPairs k q, c⟩ := by
    change Word.mk (inputPairs (L / 2) q') (inputCenter L q') = _
    rw [hhalf, hcenter, hin]
  have houtput : pathOutput L q' p =
      ⟨outputPairs k q p ++ (terminalExtra (p k) c).toList,
        terminalCenter (p k) c⟩ := by
    change Word.mk
      (outputPairs (L / 2) q' p ++ (terminalExtra (p (L / 2)) (inputCenter L q')).toList)
      (terminalCenter (p (L / 2)) (inputCenter L q')) = _
    rw [hhalf, hcenter, hout]
  have hain : M.accepts (foldPrefix L q') := by
    rw [hfold]
    exact ha
  have result := closed_accepting_path M hc L q' p hacc hain
  rw [houtput] at result
  change M.final (M.run M.start
    (outputPairs k q p ++ (terminalExtra (p k) c).toList))
      (terminalCenter (p k) c) = true at result
  simpa only [M.run_append] using result

theorem product_terminal {N : Nat} (M : DFA N) (hc : Closed M)
    (r : Table.TerminalRow) (hr : r ∈ Table.terminals) (a b : Fin N)
    (hp : ProductReachable M r.source a b) (ha : M.final a r.center = true) :
    M.final (M.run b r.extra.toList) r.outputCenter = true := by
  rcases hp with ⟨k, q, p, hpath, hs, hin, hout⟩
  have ht : Terminal (p k) r.center := by
    rw [hs]
    exact (Table.terminal_sound r hr).2.1
  have ha' : M.final (M.run M.start (inputPairs k q)) r.center = true := by
    simpa only [hin] using ha
  have result := prefix_terminal_accepted M hc k q p r.center hpath ht ha'
  rw [hout, hs] at result
  rw [← (Table.terminal_sound r hr).2.2.1,
    ← (Table.terminal_sound r hr).2.2.2] at result
  exact result

/-- Every original closed DFA has a semantic witness for all canonical Horn rows. -/
theorem productReachable_horn {N : Nat} (M : DFA N) (hc : Closed M) :
    Horn M (ProductReachable M) :=
  ⟨product_initial M, product_edge M, product_terminal M hc⟩

theorem closed_iff_exists_horn {N : Nat} (M : DFA N) :
    Closed M ↔ ∃ R : State → Fin N → Fin N → Prop, Horn M R := by
  constructor
  · intro hc
    exact ⟨ProductReachable M, productReachable_horn M hc⟩
  · rintro ⟨R, hR⟩
    exact horn_next_closed M R hR

/-- Boolean witness existence follows by interpreting semantic reachability.
This does not compute a witness or claim a finite native identifier mapping. -/
theorem closed_iff_exists_boolean_horn {N : Nat} (M : DFA N) :
    Closed M ↔ ∃ rb : State → Fin N → Fin N → Bool, checkHorn M rb = true := by
  classical
  constructor
  · intro hc
    refine ⟨fun s a b => decide (ProductReachable M s a b), ?_⟩
    apply (checkHorn_iff M _).2
    simpa only [decide_eq_true_eq] using productReachable_horn M hc
  · rintro ⟨rb, hrb⟩
    exact (closed_iff_exists_horn M).2
      ⟨fun s a b => rb s a b = true, (checkHorn_iff M rb).1 hrb⟩

#print axioms product_initial
#print axioms product_edge
#print axioms prefix_terminal_accepted
#print axioms product_terminal
#print axioms productReachable_horn
#print axioms closed_iff_exists_horn
#print axioms closed_iff_exists_boolean_horn
end Agent104.DFASafety.NativeEncodingCompleteness
