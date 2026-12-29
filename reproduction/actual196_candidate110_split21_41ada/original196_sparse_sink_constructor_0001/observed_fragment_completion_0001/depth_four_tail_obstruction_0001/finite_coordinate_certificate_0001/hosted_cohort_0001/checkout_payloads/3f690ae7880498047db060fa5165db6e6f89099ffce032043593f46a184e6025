import P196.FoldedDFAMonitor.SparseCertificate0001

/-!
A finite safety support may omit the absorbing monitor state m3.
The omitted rows are supplied symbolically for every Fin N state.
This source is uncompiled and supplies no concrete certificate.
-/
namespace Agent104.DFASafety.SparseSafetySink0001
open Agent107.FoldedDFA
open SparseCertificate0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def completeRows {N : Nat} (rows : List (SafetyRow N)) :
    List (SafetyRow N) :=
  rows ++ (List.finRange N).map (fun a => (a, MonitorState.m3))

private theorem mem_completeRows {N : Nat}
    (rows : List (SafetyRow N)) (a : Fin N) (m : MonitorState) :
    (a, m) ∈ completeRows rows ↔ m = .m3 ∨ (a, m) ∈ rows := by
  unfold completeRows
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact Or.inr h
    · rcases List.mem_map.mp h with ⟨b, _, heq⟩
      exact Or.inl (congrArg Prod.snd heq).symm
  · intro h
    rcases h with hm | hr
    · subst m
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr
        ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩)
    · exact List.mem_append.mpr (Or.inl hr)

/-- The sink alternative precedes the stored-list lookup. -/
def containsWithSink {N : Nat} (rows : List (SafetyRow N))
    (a : Fin N) (m : MonitorState) : Bool :=
  decide (m = .m3 ∨ (a, m) ∈ rows)

/-- Original boundaries and terminal checks on the supplied rows. -/
def checkSparseSafetyWithSink {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) : Bool :=
  (decide ((M.start, MonitorState.m0) ∈ rows) &&
    rows.all (fun row => pairSymbols.all (fun q =>
      if pairAllowed (row.2 == .m0) q.val then
        containsWithSink rows (M.step row.1 q.val)
          (monitorStep row.2 q.val)
      else true))) &&
    rows.all (fun row => centerSymbols.all (fun c =>
      boolImplies (badTerminal row.2 c) (!(M.final row.1 c))))

/-- Symbolic completion supplies the exact existing safety checker. -/
theorem checkSparseSafetyWithSink_sound {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N))
    (hcheck : checkSparseSafetyWithSink M rows = true) :
    checkSparseSafety M (completeRows rows) = true := by
  simp only [checkSparseSafetyWithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hstart, htransitions⟩, hterminals⟩
  unfold checkSparseSafety
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · change decide ((M.start, MonitorState.m0) ∈ completeRows rows) = true
    simp only [decide_eq_true_eq]
    exact (mem_completeRows rows M.start .m0).2
      (Or.inr (of_decide_eq_true hstart))
  · apply List.all_eq_true.mpr
    intro row hrow
    rcases row with ⟨a, m⟩
    apply List.all_eq_true.mpr
    intro q hq
    split
    · rename_i hallowed
      change decide ((M.step a q.val, monitorStep m q.val) ∈
        completeRows rows) = true
      simp only [decide_eq_true_eq]
      apply (mem_completeRows rows (M.step a q.val)
        (monitorStep m q.val)).2
      rcases (mem_completeRows rows a m).1 hrow with hm | hmem
      · subst m
        exact Or.inl rfl
      · have hlocal := List.all_eq_true.mp
          (List.all_eq_true.mp htransitions (a, m) hmem) q hq
        have hnext : containsWithSink rows (M.step a q.val)
            (monitorStep m q.val) = true := by
          simpa only [hallowed, if_true] using hlocal
        change decide (monitorStep m q.val = .m3 ∨
          (M.step a q.val, monitorStep m q.val) ∈ rows) = true at hnext
        exact of_decide_eq_true hnext
    · rfl
  · apply List.all_eq_true.mpr
    intro row hrow
    rcases row with ⟨a, m⟩
    apply List.all_eq_true.mpr
    intro c hc
    rcases (mem_completeRows rows a m).1 hrow with hm | hmem
    · subst m
      simp [badTerminal, boolImplies]
    · exact List.all_eq_true.mp
        (List.all_eq_true.mp hterminals (a, m) hmem) c hc

/-- Original196 seed, unchanged Horn support, and sink-aware safety. -/
def checkCertificate196WithSink {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N)) : Bool :=
  (checkSparseHorn (alphabetDFA M) productRows &&
    checkSparseSafetyWithSink (alphabetDFA M) safetyRows) &&
    (alphabetDFA M).final ((alphabetDFA M).step (alphabetDFA M).start 7) (some 18)

/-- Only a successful concrete instance entails the original conjecture. -/
theorem certificate196WithSink_sound {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N))
    (hcheck : checkCertificate196WithSink M productRows safetyRows = true) :
    Lychrel196.Decimal196Conjecture := by
  simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
  apply sparse_certificate196_sound M productRows (completeRows safetyRows)
  simp only [checkSparseCertificate196, Bool.and_eq_true]
  exact ⟨⟨hhorn,
    checkSparseSafetyWithSink_sound (alphabetDFA M) safetyRows hsafety⟩, hseed⟩

#print axioms checkSparseSafetyWithSink_sound
#print axioms certificate196WithSink_sound
end Agent104.DFASafety.SparseSafetySink0001
