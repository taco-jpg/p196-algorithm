import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.BooleanAssignment
import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.FoldCompletion
import P196.Automata.Actual196.FoldedDFA.SafetyRows

/-! A semantic witness for every original four-state safety clause, starting
from the original Safe language property. No finite-width cutoff is used. -/
namespace Agent104.DFASafety.NativeEncodingCompleteness
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate MonitorProof
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def MonitorReachable {N : Nat} (M : DFA N) (a : Fin N) (m : MonitorState) : Prop :=
  ∃ k q, (∀ i, i < k → q i ≤ 18) ∧ (0 < k → 0 < q 0) ∧
    M.run M.start (inputPairs k q) = a ∧
    runMonitor (inputPairs k q) = m

theorem monitor_product_initial {N : Nat} (M : DFA N) :
    MonitorReachable M M.start .m0 := by
  refine ⟨0, (fun _ => 0), ?_, ?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro hk
    omega
  · simp [inputPairs]
  · simp [inputPairs, runMonitor, runMonitorFrom]

theorem monitor_product_edge {N : Nat} (M : DFA N)
    (a : Fin N) (m : MonitorState) (letter : Nat)
    (hr : MonitorReachable M a m)
    (hallowed : pairAllowed (m == .m0) letter = true) :
    MonitorReachable M (M.step a letter) (monitorStep m letter) := by
  rcases hr with ⟨k, q, hb, ho, ha, hm⟩
  let q' : Nat → Nat := fun i => if i = k then letter else q i
  have hqi (i : Nat) (hi : i < k) : q' i = q i := by
    simp only [q', if_neg (by omega : i ≠ k)]
  have hqnext : q' k = letter := by simp only [q', if_pos rfl]
  have hl : letter ≤ 18 := by
    cases m <;> simp [pairAllowed] at hallowed <;> omega
  have hin : inputPairs k q' = inputPairs k q := by
    unfold inputPairs
    congr 1
    funext i
    exact hqi i.val i.isLt
  have happend : inputPairs (k + 1) q' = inputPairs k q' ++ [q' k] :=
    ofFn_append_last q' k
  refine ⟨k + 1, q', ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hik : i < k
    · rw [hqi i hik]
      exact hb i hik
    · have he : i = k := by omega
      subst i
      rw [hqnext]
      exact hl
  · intro _
    by_cases hk : k = 0
    · have hm0 : m = .m0 := by
        rw [hk] at hm
        simpa [inputPairs, runMonitor, runMonitorFrom] using hm.symm
      have hlpos : 0 < letter := by
        rw [hm0] at hallowed
        simp [pairAllowed] at hallowed
        omega
      simpa [q', hk] using hlpos
    · rw [hqi 0 (by omega)]
      exact ho (by omega)
  · change M.run M.start (List.ofFn (fun i : Fin (k + 1) => q' i.val)) = _
    rw [M.run_ofFn_succ M.start q' k]
    change M.step (M.run M.start (inputPairs k q')) (q' k) = _
    rw [hin, ha, hqnext]
  · rw [happend, hin, hqnext]
    change runMonitorFrom .m0 (inputPairs k q ++ [letter]) = _
    rw [runMonitorFrom_append]
    change monitorStep (runMonitor (inputPairs k q)) letter = _
    rw [hm]

theorem monitor_product_terminal {N : Nat} (M : DFA N) (hs : Safe M)
    (a : Fin N) (m : MonitorState) (c : Option Nat)
    (hr : MonitorReachable M a m) (hc : Encoding.CenterValid c)
    (hbad : badTerminal m c = true) : M.final a c = false := by
  rcases hr with ⟨k, q, hb, ho, ha, hm⟩
  have happ : terminalApplicable m c = true := by
    cases he : terminalApplicable m c with
    | false => simp [badTerminal, he] at hbad
    | true => rfl
  have hz : k = 0 → 0 < c.getD 0 := by
    intro hk
    have hm0 : m = .m0 := by
      rw [hk] at hm
      simpa [inputPairs, runMonitor, runMonitorFrom] using hm.symm
    rw [hm0] at happ
    cases c with
    | none => simp [terminalApplicable] at happ
    | some v =>
        change 0 < v
        by_cases hv : v = 0
        · subst v
          simp [terminalApplicable] at happ
        · omega
  obtain ⟨L, r, had, hfold⟩ := bounded_prefix_completion k q c hb ho hc hz
  have hpair : List.ofFn (fun i : Fin (L / 2) => r i.val) = inputPairs k q :=
    congrArg Word.pairs hfold
  have hcenter : inputCenter L r = c := congrArg Word.center hfold
  have hbadWord : BadWord L r := by
    apply (monitor_badWord_correspondence L r had).1
    rw [hpair, hcenter, hm]
    exact hbad
  cases hfinal : M.final a c with
  | false => rfl
  | true =>
      have haccept : M.accepts (foldPrefix L r) := by
        rw [hfold]
        change M.final (M.run M.start (inputPairs k q)) c = true
        rw [ha]
        exact hfinal
      exact False.elim (hs L r had haccept hbadWord)

/-- Every original Safe DFA supplies the complete finite four-state safety
rows for its exact Boolean encoding. This is an existence theorem, not a
computed native model or a new safety-soundness proof. -/
theorem safe_exists_boolean_safety {N : Nat} (M : DFA N) (hs : Safe M) :
    ∃ raw : Fin N → MonitorState → Bool,
      checkSafetyRows (booleanOfDFA M) raw = true := by
  classical
  refine ⟨fun a m => decide (MonitorReachable M a m), ?_⟩
  unfold checkSafetyRows
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa only [decide_eq_true_eq] using monitor_product_initial M
  · apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro m _
    apply List.all_eq_true.mpr
    intro q _
    split
    · rename_i hallowed
      apply List.all_eq_true.mpr
      intro b _
      apply (boolImplies_iff _ _).mpr
      intro hab
      have parts := Bool.and_eq_true_iff.mp hab
      have hr : MonitorReachable M a m := of_decide_eq_true parts.1
      have hd : M.step a q.val = b := of_decide_eq_true parts.2
      simp only [decide_eq_true_eq]
      rw [← hd]
      exact monitor_product_edge M a m q.val hr hallowed
    · rfl
  · apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro m _
    apply List.all_eq_true.mpr
    intro c hmem
    apply (boolImplies_iff _ _).mpr
    intro hab
    have parts := Bool.and_eq_true_iff.mp hab
    have hr : MonitorReachable M a m := of_decide_eq_true parts.1
    have hvalid : centerSymbols.all (fun c => decide (Encoding.CenterValid c)) = true := by
      decide +kernel
    have hc : Encoding.CenterValid c :=
      of_decide_eq_true (List.all_eq_true.mp hvalid c hmem)
    have hf := monitor_product_terminal M hs a m c hr hc parts.2
    rw [booleanOfDFA_final M a c hc, hf]
    rfl

#print axioms monitor_product_initial
#print axioms monitor_product_edge
#print axioms monitor_product_terminal
#print axioms safe_exists_boolean_safety
end Agent104.DFASafety.NativeEncodingCompleteness
