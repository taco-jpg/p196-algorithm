import P196.Automata.Actual196.FoldedDFA.Correspondence

/-! Soundness of the original finite monitor/DFA safety checker.
The original one-hot transition and finite-row hypotheses are retained. -/
namespace Agent104.DFASafety
open FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
open MonitorProof
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace MonitorProof

theorem monitor_state_mem (m : MonitorState) : m ∈ monitorStates := by
  cases m <;> simp [monitorStates]

theorem center_valid_mem (c : Option Nat) (hc : CenterValid c) :
    c ∈ centerSymbols := by
  cases c with
  | none => simp [centerSymbols]
  | some v =>
      change v < 19 ∧ v % 2 = 0 at hc
      have hj : v / 2 < 10 := by omega
      have hv : 2 * (v / 2) = v := by omega
      apply List.mem_cons.mpr
      right
      exact List.mem_map.mpr ⟨v / 2, List.mem_range.mpr hj, congrArg some hv⟩

theorem pairAllowed_noninitial (m : MonitorState) (q : Nat)
    (hm : m ≠ .m0) (hq : q ≤ 18) :
    pairAllowed (m == .m0) q = true := by
  cases m <;> simp_all [pairAllowed]

theorem pairAllowed_fold_prefix (L : Nat) (q : Nat → Nat)
    (hAd : Admissible L q) (k : Nat) (hk : k < L / 2) :
    pairAllowed
      (runMonitor (List.ofFn (fun i : Fin k => q i.val)) == .m0)
      (q k) = true := by
  have hq : q k ≤ 18 := hAd.2.2.1 k (by omega)
  cases k with
  | zero =>
      have hfirst : 1 ≤ q 0 := hAd.2.1
      change pairAllowed true (q 0) = true
      simp [pairAllowed, hfirst, hq]
  | succ k =>
      apply pairAllowed_noninitial _ _ _ hq
      rw [List.ofFn_succ]
      exact run_cons_ne_initial _ _

end MonitorProof

/-- Finite safety clauses entail rejection of every original forbidden
admissible full word. This proves the existing WIP target without changing
its domain, one-hot requirement, or monitor boundary conventions. -/
theorem safety_rows_sound : safetyRowsSound := by
  intro N B raw hrows hone L q hAd haccept hbad
  have hrows' := hrows
  simp only [checkSafetyRows, Bool.and_eq_true, and_assoc] at hrows'
  rcases hrows' with ⟨hstart, htrans, hterminal⟩
  have hstep :
      ∀ (a : Fin N) (m : MonitorState) (x : Fin 19),
        pairAllowed (m == .m0) x.val = true →
        raw a m = true →
        raw (B.toDFA.step a x.val) (monitorStep m x.val) = true := by
    intro a m x hallowed hraw
    have ha := List.all_eq_true.mp htrans a
      (List.mem_ofFn.mpr ⟨a, rfl⟩)
    have hm := List.all_eq_true.mp ha m (monitor_state_mem m)
    have hx := List.all_eq_true.mp hm x
      (List.mem_ofFn.mpr ⟨x, rfl⟩)
    simp only [hallowed, if_true] at hx
    have hb := List.all_eq_true.mp hx (B.toDFA.step a x.val)
      (List.mem_ofFn.mpr ⟨B.toDFA.step a x.val, rfl⟩)
    apply (boolImplies_iff _ _).mp hb
    have hselected := B.transition_selected hone a x.val x.isLt
    exact Bool.and_eq_true_iff.mpr ⟨hraw, hselected⟩
  have hprefix : ∀ k, k ≤ L / 2 →
      raw
        (B.toDFA.run B.zero (List.ofFn (fun i : Fin k => q i.val)))
        (runMonitor (List.ofFn (fun i : Fin k => q i.val))) = true := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa only [List.ofFn_zero, DFA.run_nil, runMonitor,
          runMonitorFrom_nil] using hstart
    | succ k ih =>
        intro hk
        have hklt : k < L / 2 := by omega
        have hq : q k < 19 := by
          have := hAd.2.2.1 k (by omega)
          omega
        rw [DFA.run_ofFn_succ, runMonitor_ofFn_succ]
        exact hstep _ _ ⟨q k, hq⟩
          (pairAllowed_fold_prefix L q hAd k hklt) (ih (by omega))
  let a := B.toDFA.run B.zero
    (List.ofFn (fun i : Fin (L / 2) => q i.val))
  let m := runMonitor (List.ofFn (fun i : Fin (L / 2) => q i.val))
  let c := inputCenter L q
  have hraw : raw a m = true := hprefix (L / 2) (by omega)
  have hbadTerminal : badTerminal m c = true :=
    (monitor_badWord_correspondence L q hAd).mpr hbad
  have ha := List.all_eq_true.mp hterminal a
    (List.mem_ofFn.mpr ⟨a, rfl⟩)
  have hm := List.all_eq_true.mp ha m (monitor_state_mem m)
  have hc := List.all_eq_true.mp hm c
    (center_valid_mem c (admissible_inputCenter_valid L q hAd))
  have hreject : (!(B.toDFA.final a c)) = true :=
    (boolImplies_iff _ _).mp hc (Bool.and_eq_true_iff.mpr ⟨hraw, hbadTerminal⟩)
  have hfinal : B.toDFA.final a c = true := haccept
  simp only [hfinal, Bool.not_true] at hreject
  cases hreject

#print axioms safety_rows_sound
end Agent104.DFASafety
