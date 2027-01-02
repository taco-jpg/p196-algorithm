import VerticalInitialBand

namespace Fusion196.VerticalStack

open Agent107.FoldedTransducer Agent107.FoldedDFA FoldedDecimal DecimalDigits

set_option autoImplicit false

/-- The literal first-column language cannot finish at its original center18
cut. A complete terminal scan has zero growth; the same initialized stack
therefore lies inside the existing literal prefix certificate. -/
theorem literal_seed_initial_done_impossible
    {ps : List State} {u : Fin 4}
    (hi : StackInit badReader 7 ps u) :
    ¬ Done badReader (some 18) ps u := by
  intro hd
  have hh := head_clock_init badReader hi
  obtain ⟨d, hscan, hfinal⟩ := hd
  have hv := (scan_center_done hscan).2
  have hspan := vertical_span_exact hv (head_clock_growth_valid hh)
  have hbudget : clockBudget ps = 0 := by
    cases d <;> simp [suffixSpan] at hspan <;> omega
  have hlen := allowed_head_budget_bound hh
  obtain ⟨ini, a, hini, hcol, hu⟩ := hi
  have hcolumns := column_length hcol
  have hn : ini.length < 100 := by omega
  have hinit : Vertical ini [7] (some 18) [a] d :=
    Vertical.pair hcol hv
  have hinit' :
      Vertical ini (foldPrefix 3 boundarySeedQ).pairs
        (foldPrefix 3 boundarySeedQ).center [a] d := by
    simpa [boundary_seed_fold] using hinit
  obtain ⟨hword, hcenter⟩ :=
    vertical_actual ini 3 boundarySeedQ boundary_seed_admissible hini _ _ hinit'
  have hfin : badReader.accepts ⟨[a], d⟩ := by
    unfold DFA.accepts
    rw [DFA.run_cons, ← hu]
    exact hfinal
  have hactual : badReader.accepts (iterateWord ini.length 3 boundarySeedQ) := by
    unfold DFA.accepts at hfin ⊢
    change badReader.final (badReader.run badReader.start [a]) d = true at hfin
    rw [hword, hcenter] at hfin
    exact hfin
  exact boundary_literal_reader_safe ini.length hn hactual

#print axioms literal_seed_initial_done_impossible

end Fusion196.VerticalStack
