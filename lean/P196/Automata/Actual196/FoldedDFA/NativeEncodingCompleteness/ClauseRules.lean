import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.ClauseSemantics

/-! Finite rule descriptors for the exact native clause shapes. Checked rule
membership is separate from the already proved arithmetic and prefix facts.
A numeric CNF is transferred only by an explicit exact relabel equality. -/
namespace Agent104.DFASafety.NativeCNF
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate NativeEncodingCompleteness NativeVendor
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Facts where
  positive : List Word
  negative : List Word
  implications : List (Word × Word)
  required : List (List Nat × Nat)
  forbidden : List (List Nat × Nat)
  deriving DecidableEq, Repr

structure FactsSound {N : Nat} (M : DFA N) (f : Facts) : Prop where
  positive : ∀ w ∈ f.positive, M.accepts w
  negative : ∀ w ∈ f.negative, ¬ M.accepts w
  implications : ∀ e ∈ f.implications, M.accepts e.1 → M.accepts e.2
  required : ∀ p ∈ f.required, (M.run M.start p.1).val = p.2
  forbidden : ∀ p ∈ f.forbidden, (M.run M.start p.1).val ≠ p.2

inductive Rule (N : Nat) where
  | dTotal (a : Fin N) (q : Fin 19)
  | dDistinct (a : Fin N) (q : Fin 19) (b c : Fin N)
  | sTotal (xs : List Nat)
  | sDistinct (xs : List Nat) (a b : Fin N)
  | sRequired (xs : List Nat) (a : Fin N)
  | sForbidden (xs : List Nat) (a : Fin N)
  | sTransition (xs : List Nat) (q : Fin 19) (a b : Fin N)
  | acceptForward (w : Sample) (a : Fin N)
  | acceptBackward (w : Sample) (a : Fin N)
  | positive (w : Sample)
  | negative (w : Sample)
  | implication (u v : Sample)
  | monitorInitial (a : Fin N)
  | monitorTransition (a b : Fin N) (m : MonitorState) (q : Fin 19)
  | monitorTerminal (a : Fin N) (m : MonitorState) (z : Fin 11)
  | closureInitial (a b : Fin N)
  | closureInput (i : Fin 45) (q : Fin 19) (a b p : Fin N)
  | closureEdge (i j : Fin 45) (q o : Fin 19) (p b p' : Fin N)
  | closureShort (i : Fin 45) (z z' : Fin 11) (a b : Fin N)
  | closureLong (i : Fin 45) (z z' : Fin 11) (o : Fin 19) (a b p : Fin N)
  deriving DecidableEq, Repr

def Rule.clause {N : Nat} : Rule N → Std.Sat.CNF.Clause (Atom N)
  | .dTotal a q =>
      (List.finRange N).map fun b => (Atom.d a q b, true)
  | .dDistinct a q b c =>
      [(Atom.d a q b, false), (Atom.d a q c, false)]
  | .sTotal xs =>
      (List.finRange N).map fun a => (Atom.s xs a, true)
  | .sDistinct xs a b =>
      [(Atom.s xs a, false), (Atom.s xs b, false)]
  | .sRequired xs a => [(Atom.s xs a, true)]
  | .sForbidden xs a => [(Atom.s xs a, false)]
  | .sTransition xs q a b =>
      [(Atom.s xs a, false), (Atom.d a q b, false),
       (Atom.s (xs ++ [q.val]) b, true)]
  | .acceptForward w a =>
      [(Atom.s w.letters a, false), (Atom.accept w, false), (Atom.e a w.slot, true)]
  | .acceptBackward w a =>
      [(Atom.s w.letters a, false), (Atom.accept w, true), (Atom.e a w.slot, false)]
  | .positive w => [(Atom.accept w, true)]
  | .negative w => [(Atom.accept w, false)]
  | .implication u v => [(Atom.accept u, false), (Atom.accept v, true)]
  | .monitorInitial a => [(Atom.monitor a .m0, true)]
  | .monitorTransition a b m q =>
      [(Atom.monitor a m, false), (Atom.d a q b, false),
       (Atom.monitor b (monitorStep m q.val), true)]
  | .monitorTerminal a m z => [(Atom.monitor a m, false), (Atom.e a z, false)]
  | .closureInitial a b => [(Atom.rc ⟨0, by decide⟩ a b, true)]
  | .closureInput i q a b p =>
      [(Atom.rc i a b, false), (Atom.d a q p, false), (Atom.x i q p b, true)]
  | .closureEdge i j q o p b p' =>
      [(Atom.x i q p b, false), (Atom.d b o p', false), (Atom.rc j p p', true)]
  | .closureShort i z z' a b =>
      [(Atom.rc i a b, false), (Atom.e a z, false), (Atom.e b z', true)]
  | .closureLong i z z' o a b p =>
      [(Atom.rc i a b, false), (Atom.e a z, false),
       (Atom.d b o p, false), (Atom.e p z', true)]

def Rule.check {N : Nat} (f : Facts) : Rule N → Bool
  | .dDistinct _ _ b c => decide (b ≠ c)
  | .sDistinct _ a b => decide (a ≠ b)
  | .sRequired xs a => decide ((xs, a.val) ∈ f.required)
  | .sForbidden xs a => decide ((xs, a.val) ∈ f.forbidden)
  | .positive w => decide (w.word ∈ f.positive)
  | .negative w => decide (w.word ∈ f.negative)
  | .implication u v => decide ((u.word, v.word) ∈ f.implications)
  | .monitorInitial a => decide (a.val = 0)
  | .monitorTransition _ _ m q => pairAllowed (m == .m0) q.val
  | .monitorTerminal _ m z => badTerminal m (slotCenter z.val)
  | .closureInitial a b => decide (a.val = 0 ∧ b.val = 0)
  | .closureInput i q _ _ _ => decide (stepRows i.val q.val ≠ [])
  | .closureEdge i j q o _ _ _ => decide ((j.val, o.val) ∈ stepRows i.val q.val)
  | .closureShort i z z' _ _ =>
      decide (FinishRow.mk none z'.val ∈ finishRows i.val z.val)
  | .closureLong i z z' o _ _ _ =>
      decide (FinishRow.mk (some o.val) z'.val ∈ finishRows i.val z.val)
  | _ => true

theorem checked_rule_holds {N : Nat} (M : DFA N) (hs : Safe M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (hn : NativeClosureRows M rc x) (f : Facts) (hf : FactsSound M f)
    (r : Rule N) (hcheck : r.check f = true) :
    Holds M rc x r.clause := by
  cases r with
  | dTotal a q => exact d_total M rc x a q
  | dDistinct a q b c =>
      exact d_distinct M rc x a q b c (of_decide_eq_true hcheck)
  | sTotal xs => exact s_total M rc x xs
  | sDistinct xs a b =>
      exact s_distinct M rc x xs a b (of_decide_eq_true hcheck)
  | sRequired xs a =>
      exact s_unit M rc x xs a
        (Fin.ext (hf.required (xs, a.val) (of_decide_eq_true hcheck)))
  | sForbidden xs a =>
      apply s_excluded M rc x xs a
      intro he
      exact hf.forbidden (xs, a.val) (of_decide_eq_true hcheck) (congrArg Fin.val he)
  | sTransition xs q a b => exact s_transition M rc x xs q a b
  | acceptForward w a => exact accept_forward M rc x w a
  | acceptBackward w a => exact accept_backward M rc x w a
  | positive w => exact accept_positive M rc x w (hf.positive w.word (of_decide_eq_true hcheck))
  | negative w => exact accept_negative M rc x w (hf.negative w.word (of_decide_eq_true hcheck))
  | implication u v =>
      exact accept_implication M rc x u v
        (hf.implications (u.word, v.word) (of_decide_eq_true hcheck))
  | monitorInitial a =>
      have ha : a = M.start := Fin.ext (of_decide_eq_true hcheck)
      subst a
      exact monitor_initial M rc x
  | monitorTransition a b m q => exact monitor_transition M rc x a b m q hcheck
  | monitorTerminal a m z => exact monitor_terminal M rc x hs a m z hcheck
  | closureInitial a b =>
      have hp : a.val = 0 ∧ b.val = 0 := of_decide_eq_true hcheck
      have ha : a = M.start := Fin.ext hp.1
      have hb : b = M.start := Fin.ext hp.2
      subst a
      subst b
      exact closure_initial M rc x hn
  | closureInput i q a b p =>
      exact closure_input M rc x hn i q a b p (of_decide_eq_true hcheck)
  | closureEdge i j q o p b p' =>
      exact closure_edge M rc x hn i j q o p b p' (of_decide_eq_true hcheck)
  | closureShort i z z' a b =>
      exact closure_short M rc x hn i z z' a b (of_decide_eq_true hcheck)
  | closureLong i z z' o a b p =>
      exact closure_long M rc x hn i z z' o a b p (of_decide_eq_true hcheck)

theorem checked_rules_sat {N : Nat} (M : DFA N) (hs : Safe M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (hn : NativeClosureRows M rc x) (f : Facts) (hf : FactsSound M f)
    (rs : List (Rule N)) (hcheck : rs.all (Rule.check f) = true) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x)) (rs.map Rule.clause) := by
  apply cnfHolds_sat
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact checked_rule_holds M hs rc x hn f hf r (List.all_eq_true.mp hcheck r hr)

theorem closed_safe_checked_rules_sat {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (f : Facts) (hf : FactsSound M f)
    (rs : List (Rule N)) (hcheck : rs.all (Rule.check f) = true) :
    ∃ assignment : Atom N → Bool, Std.Sat.CNF.Sat assignment (rs.map Rule.clause) := by
  obtain ⟨rc, x, hn⟩ := closed_native_closure_witness M hc
  exact ⟨truthAssignment (Meaning M rc x), checked_rules_sat M hs rc x hn f hf rs hcheck⟩

/-- A concrete numeric CNF receives a satisfying assignment only after its
entire relabelled clause list is proved equal to the checked typed rules. -/
theorem numeric_cnf_sat_of_checked_rules {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (f : Facts) (hf : FactsSound M f)
    (rs : List (Rule N)) (hcheck : rs.all (Rule.check f) = true)
    (cnf : Std.Sat.CNF Nat) (label : Nat → Atom N)
    (heq : cnf.relabel label = rs.map Rule.clause) :
    ∃ assignment : Nat → Bool, Std.Sat.CNF.Sat assignment cnf := by
  obtain ⟨assignment, ha⟩ := closed_safe_checked_rules_sat M hc hs f hf rs hcheck
  refine ⟨assignment ∘ label, ?_⟩
  change cnf.eval (assignment ∘ label) = true
  rw [← Std.Sat.CNF.eval_relabel label assignment cnf, heq]
  exact ha

#print axioms checked_rule_holds
#print axioms checked_rules_sat
#print axioms closed_safe_checked_rules_sat
#print axioms numeric_cnf_sat_of_checked_rules
end Agent104.DFASafety.NativeCNF
