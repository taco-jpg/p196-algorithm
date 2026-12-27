import P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001

/-! Source-only structural transport from saved numeric state IDs to the
accepted canonical folded transducer. This file does not rerun the saved
residue comparisons or any physical transition evaluator. The imported
Residue module must receive its actual acceptance before this dependent
module can be compiled. -/
namespace Agent104.DFASafety.NativeRefinements.SavedTableCanonicalPath0001
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def decodeState (q : Nat) : State := Table.states.getD q Table.state0

def canonicalEdge (e : SavedTableResiduePotential0001.Edge) : Table.Edge :=
  ⟨decodeState e.source, e.input, e.output, decodeState e.target⟩

def canonicalTerminal (t : SavedTableResiduePotential0001.Terminal) :
    Table.TerminalRow :=
  ⟨decodeState t.source, t.center, t.extra, t.outputCenter⟩

/-- New structural equality only: no transition or residue predicate is evaluated. -/
theorem saved_edges_are_canonical :
    SavedTableResiduePotential0001.edges.map canonicalEdge = Table.edges := by
  rfl

/-- Options are transported literally, including the distinction between
no center and a center whose value is zero. -/
theorem saved_terminals_are_canonical :
    SavedTableResiduePotential0001.terminalRows.map canonicalTerminal =
      Table.terminals := by
  rfl

theorem saved_edge_sound (e : SavedTableResiduePotential0001.Edge)
    (he : e ∈ SavedTableResiduePotential0001.edges) :
    Transition (decodeState e.source) e.input (decodeState e.target) ∧
      e.output = emit (decodeState e.source) e.input (decodeState e.target).high := by
  have hm : canonicalEdge e ∈ Table.edges := by
    rw [← saved_edges_are_canonical]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact (Table.edge_sound (canonicalEdge e) hm).2.2

theorem saved_terminal_sound (t : SavedTableResiduePotential0001.Terminal)
    (ht : t ∈ SavedTableResiduePotential0001.terminalRows) :
    Terminal (decodeState t.source) t.center ∧
      t.extra = terminalExtra (decodeState t.source) t.center ∧
      t.outputCenter = terminalCenter (decodeState t.source) t.center := by
  have hm : canonicalTerminal t ∈ Table.terminals := by
    rw [← saved_terminals_are_canonical]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  exact (Table.terminal_sound (canonicalTerminal t) hm).2


/-- A saved list path supplies the existing functional carry-path interface.
The witness has no asserted meaning beyond the consumed prefix. -/
private def prependState (s : State) (p : Nat → State) : Nat → State
  | 0 => s
  | i + 1 => p i

private theorem saved_path_realization {first stop : Nat} {xs ys : List Nat}
    (hp : SavedTableResiduePotential0001.Path first stop xs ys) :
    ∃ p : Nat → State,
      p 0 = decodeState first ∧
      p xs.length = decodeState stop ∧
      (∀ i, i < xs.length →
        Transition (p i) (xs.getD i 0) (p (i + 1))) ∧
      List.ofFn (fun i : Fin xs.length =>
        emit (p i.val) (xs.getD i.val 0) (p (i.val + 1)).high) = ys := by
  induction hp with
  | nil s =>
      refine ⟨fun _ => decodeState s, rfl, rfl, ?_, rfl⟩
      intro i hi
      simp at hi
  | @cons e he stop xs ys rest ih =>
      obtain ⟨p, hstart, hstop, htrans, hout⟩ := ih
      have hrow := saved_edge_sound e he
      refine ⟨prependState (decodeState e.source) p, rfl, ?_, ?_, ?_⟩
      · change p xs.length = decodeState stop
        exact hstop
      · intro i hi
        cases i with
        | zero =>
            change Transition (decodeState e.source) e.input (p 0)
            rw [hstart]
            exact hrow.1
        | succ i =>
            change Transition (p i) (xs.getD i 0) (p (i + 1))
            exact htrans i (by
              simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
      · rw [List.ofFn_succ]
        change emit (decodeState e.source) e.input (p 0).high ::
          List.ofFn (fun i : Fin xs.length =>
            emit (p i.val) (xs.getD i.val 0) (p (i.val + 1)).high) =
              e.output :: ys
        rw [hstart, ← hrow.2, hout]

private theorem ofFn_getD_eq (xs : List Nat) :
    List.ofFn (fun i : Fin xs.length => xs.getD i.val 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [ih]

private theorem word_half (xs : List Nat) (c : Option Nat) :
    FinitePrefixCertificate.width (⟨xs, c⟩ : Word) / 2 = xs.length := by
  cases c <;>
    simp only [FinitePrefixCertificate.width,
      FinitePrefixCertificate.fullCoefficients, Option.toList,
      List.length_append, List.length_reverse, List.length_cons,
      List.length_nil] <;> omega

private theorem word_pair (xs : List Nat) (c : Option Nat)
    (i : Nat) (hi : i < xs.length) :
    FinitePrefixCertificate.columns (⟨xs, c⟩ : Word) i = xs.getD i 0 := by
  simp only [FinitePrefixCertificate.columns,
    FinitePrefixCertificate.fullCoefficients, List.append_assoc,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hi]

private theorem word_middle (xs : List Nat) (c : Nat) :
    FinitePrefixCertificate.columns (⟨xs, some c⟩ : Word) xs.length = c := by
  simp [FinitePrefixCertificate.columns,
    FinitePrefixCertificate.fullCoefficients, List.append_assoc,
    List.getD_eq_getElem?_getD]

private theorem word_center (xs : List Nat) (c : Option Nat) :
    inputCenter (FinitePrefixCertificate.width (⟨xs, c⟩ : Word))
      (FinitePrefixCertificate.columns (⟨xs, c⟩ : Word)) = c := by
  cases c with
  | none =>
      have hm : FinitePrefixCertificate.width (⟨xs, none⟩ : Word) % 2 = 0 := by
        simp only [FinitePrefixCertificate.width,
          FinitePrefixCertificate.fullCoefficients, Option.toList,
          List.length_append, List.length_reverse, List.length_nil]
        omega
      simp only [inputCenter, if_pos hm]
  | some c =>
      have hm : FinitePrefixCertificate.width (⟨xs, some c⟩ : Word) % 2 ≠ 0 := by
        simp only [FinitePrefixCertificate.width,
          FinitePrefixCertificate.fullCoefficients, Option.toList,
          List.length_append, List.length_reverse, List.length_cons,
          List.length_nil]
        omega
      unfold inputCenter
      rw [if_neg hm, word_half]
      exact congrArg some (word_middle xs c)

private theorem word_fold (w : Word) :
    foldPrefix (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) = w := by
  cases w with
  | mk xs c =>
      have hpair :
          List.ofFn (fun i : Fin xs.length =>
            FinitePrefixCertificate.columns (⟨xs, c⟩ : Word) i.val) = xs := by
        calc
          _ = List.ofFn (fun i : Fin xs.length => xs.getD i.val 0) := by
            congr 1
            funext i
            exact word_pair xs c i.val i.isLt
          _ = xs := ofFn_getD_eq xs
      unfold foldPrefix
      rw [word_half xs c, word_center xs c]
      exact congrArg (fun ps : List Nat => (⟨ps, c⟩ : Word)) hpair

private theorem fullCoefficients_reverse (w : Word) :
    (FinitePrefixCertificate.fullCoefficients w).reverse =
      FinitePrefixCertificate.fullCoefficients w := by
  cases w with
  | mk xs c =>
      cases c <;>
        simp [FinitePrefixCertificate.fullCoefficients,
          List.reverse_append, List.append_assoc]

private theorem word_symmetric (w : Word) (i : Nat)
    (hi : i < FinitePrefixCertificate.width w) :
    FinitePrefixCertificate.columns w i =
      FinitePrefixCertificate.columns w
        (FinitePrefixCertificate.width w - 1 - i) := by
  have h := List.getElem?_reverse
    (l := FinitePrefixCertificate.fullCoefficients w) (i := i) hi
  rw [fullCoefficients_reverse] at h
  simpa only [FinitePrefixCertificate.columns,
    FinitePrefixCertificate.width, List.getD_eq_getElem?_getD] using
      congrArg (fun z : Option Nat => z.getD 0) h

private theorem word_admissible_of_accepts (w : Word) (p : Nat → State)
    (hp : Accepts (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) p) :
    Admissible (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) := by
  have hs := reconstructed_admissible (FinitePrefixCertificate.width w)
    (FinitePrefixCertificate.columns w) p hp
  have heq (i : Nat) (hi : i < FinitePrefixCertificate.width w) :
      symmetrize (FinitePrefixCertificate.width w)
        (FinitePrefixCertificate.columns w) i =
          FinitePrefixCertificate.columns w i := by
    unfold symmetrize
    split
    · rfl
    · exact (word_symmetric w i hi).symm
  refine ⟨hs.1,
    accepting_outer_positive (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) p hp, ?_, word_symmetric w, ?_⟩
  · intro i hi
    have h := hs.2.2.1 i hi
    rw [heq i hi] at h
    exact h
  · intro i hi hmiddle
    have h := hs.2.2.2.2 i hi hmiddle
    rw [heq i hi] at h
    exact h

/-- A completed saved-table path is a genuine canonical full-word update.
Readiness is derived; no Ready premise or external table-correspondence
assumption is added. All optional terminal fields retain their exact values. -/
theorem completed_path_canonical {first stop : Nat} {xs ys : List Nat}
    (hinit : first = 0 ∨ first = 1)
    (hp : SavedTableResiduePotential0001.Path first stop xs ys)
    (t : SavedTableResiduePotential0001.Terminal)
    (ht : t ∈ SavedTableResiduePotential0001.terminalRows)
    (hstop : t.source = stop) :
    FinitePrefixCertificate.Ready (⟨xs, t.center⟩ : Word) ∧
      FinitePrefixCertificate.stepWord (⟨xs, t.center⟩ : Word) =
        (⟨ys ++ t.extra.toList, t.outputCenter⟩ : Word) := by
  obtain ⟨p, hstart, hfinish, htrans, houtputs⟩ := saved_path_realization hp
  have hterminal := saved_terminal_sound t ht
  rw [hstop] at hterminal
  let w : Word := ⟨xs, t.center⟩
  have hhalf : FinitePrefixCertificate.width w / 2 = xs.length :=
    word_half xs t.center
  have hcenter : inputCenter (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) = t.center :=
    word_center xs t.center
  have haccept : Accepts (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) p := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hinit with rfl | rfl
      · exact ⟨0, by decide, hstart⟩
      · exact ⟨1, by decide, hstart⟩
    · intro i hi
      have hi' : i < xs.length := by simpa only [hhalf] using hi
      rw [word_pair xs t.center i hi']
      exact htrans i hi'
    · rw [hhalf, hcenter, hfinish]
      exact hterminal.1
  have had := word_admissible_of_accepts w p haccept
  have houtput : List.ofFn (fun i : Fin xs.length =>
      emit (p i.val) (FinitePrefixCertificate.columns w i.val)
        (p (i.val + 1)).high) = ys := by
    calc
      _ = List.ofFn (fun i : Fin xs.length =>
          emit (p i.val) (xs.getD i.val 0) (p (i.val + 1)).high) := by
        congr 1
        funext i
        rw [word_pair xs t.center i.val i.isLt]
      _ = ys := houtputs
  have hout : pathOutput (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) p =
        (⟨ys ++ t.extra.toList, t.outputCenter⟩ : Word) := by
    unfold pathOutput
    rw [hhalf, hcenter, hfinish, houtput,
      ← hterminal.2.1, ← hterminal.2.2]
  refine ⟨?_, ?_⟩
  · exact ⟨had.1, had.2.1,
      fun i => had.2.2.1 i.val i.isLt,
      fun i => had.2.2.2.1 i.val i.isLt,
      fun i hi => had.2.2.2.2 i.val i.isLt hi,
      word_fold w⟩
  · exact (accepting_output (FinitePrefixCertificate.width w)
      (FinitePrefixCertificate.columns w) p had haccept).symm.trans hout

private theorem option_sum_getD (c : Option Nat) :
    c.toList.sum = c.getD 0 := by
  cases c <;> simp

/-- Transfer the existing saved-table residue theorem to the exact canonical
stepWord output, without rerunning its finite edge or terminal comparisons. -/
theorem completed_path_mod9_canonical {first stop : Nat} {xs ys : List Nat}
    (hinit : first = 0 ∨ first = 1)
    (hp : SavedTableResiduePotential0001.Path first stop xs ys)
    (t : SavedTableResiduePotential0001.Terminal)
    (ht : t ∈ SavedTableResiduePotential0001.terminalRows)
    (hstop : t.source = stop) :
    ((FinitePrefixCertificate.stepWord (⟨xs, t.center⟩ : Word)).pairs.sum +
        (FinitePrefixCertificate.stepWord (⟨xs, t.center⟩ : Word)).center.getD 0 / 2) % 9 =
      (2 * (xs.sum + t.center.getD 0 / 2)) % 9 := by
  have hsum (zs : List Nat) (c : Option Nat) :
      (zs ++ c.toList).sum = zs.sum + c.getD 0 := by
    induction zs with
    | nil =>
        change c.toList.sum = 0 + c.getD 0
        rw [Nat.zero_add]
        exact option_sum_getD c
    | cons z zs ih =>
        simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]
  rw [(completed_path_canonical hinit hp t ht hstop).2]
  simpa only [hsum] using
    SavedTableResiduePotential0001.completed_path_mod9 hinit hp t ht hstop

#print axioms saved_edges_are_canonical
#print axioms saved_terminals_are_canonical
#print axioms completed_path_canonical
#print axioms completed_path_mod9_canonical

end Agent104.DFASafety.NativeRefinements.SavedTableCanonicalPath0001
