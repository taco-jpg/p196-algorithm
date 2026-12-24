import Std.Sat.CNF
import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.NativeVendorWitness
import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.SafetyWitness

/-! Semantic meaning of the seven variable families in the saved native CNF.
State and alphabet bounds are carried by the typed atoms. The optional center
uses the original eleven native slots, with canonical doubled coefficients.
No solver output or concrete DIMACS map is assumed here. -/
namespace Agent104.DFASafety.NativeCNF
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate NativeEncodingCompleteness NativeVendor
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Sample where
  letters : List Nat
  slot : Fin 11
  deriving DecidableEq, Repr

def Sample.word (w : Sample) : Word :=
  ⟨w.letters, slotCenter w.slot.val⟩

inductive Atom (N : Nat) where
  | d (a : Fin N) (q : Fin 19) (b : Fin N)
  | e (a : Fin N) (z : Fin 11)
  | s (xs : List Nat) (a : Fin N)
  | accept (w : Sample)
  | monitor (a : Fin N) (m : MonitorState)
  | rc (i : Fin 45) (a b : Fin N)
  | x (i : Fin 45) (q : Fin 19) (p b : Fin N)
  deriving DecidableEq, Repr

def Meaning {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) : Atom N → Prop
  | .d a q b => M.step a q.val = b
  | .e a z => M.final a (slotCenter z.val) = true
  | .s xs a => M.run M.start xs = a
  | .accept w => M.accepts w.word
  | .monitor a m => MonitorReachable M a m
  | .rc i a b => rc i.val a b
  | .x i q p b => x i.val q.val p b

def LiteralHolds {α : Type} (P : α → Prop) (l : α × Bool) : Prop :=
  if l.2 then P l.1 else ¬ P l.1

def ClauseHolds {α : Type} (P : α → Prop) (c : Std.Sat.CNF.Clause α) : Prop :=
  ∃ l ∈ c, LiteralHolds P l

noncomputable def truthAssignment {α : Type} (P : α → Prop) : α → Bool := by
  classical
  exact fun a => decide (P a)

theorem clauseHolds_eval {α : Type} (P : α → Prop)
    (c : Std.Sat.CNF.Clause α) (h : ClauseHolds P c) :
    c.eval (truthAssignment P) = true := by
  classical
  obtain ⟨⟨a, b⟩, hm, hh⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨(a, b), hm, ?_⟩
  cases b with
  | false =>
      have hn : ¬ P a := hh
      simp [truthAssignment, hn]
  | true =>
      have hp : P a := hh
      simp [truthAssignment, hp]

theorem cnfHolds_sat {α : Type} (P : α → Prop)
    (f : Std.Sat.CNF α) (h : ∀ c ∈ f, ClauseHolds P c) :
    Std.Sat.CNF.Sat (truthAssignment P) f := by
  apply List.all_eq_true.mpr
  intro c hc
  exact clauseHolds_eval P c (h c hc)

private theorem positive_unit {α : Type} (P : α → Prop) (a : α) (h : P a) :
    ClauseHolds P [(a, true)] :=
  ⟨(a, true), by simp, h⟩

private theorem negative_unit {α : Type} (P : α → Prop) (a : α) (h : ¬ P a) :
    ClauseHolds P [(a, false)] :=
  ⟨(a, false), by simp, h⟩

private theorem negative_pair {α : Type} (P : α → Prop) (a b : α)
    (h : P a → ¬ P b) : ClauseHolds P [(a, false), (b, false)] := by
  classical
  by_cases ha : P a
  · exact ⟨(b, false), by simp, h ha⟩
  · exact ⟨(a, false), by simp, ha⟩

private theorem implication_clause {α : Type} (P : α → Prop) (a b : α)
    (h : P a → P b) : ClauseHolds P [(a, false), (b, true)] := by
  classical
  by_cases ha : P a
  · exact ⟨(b, true), by simp, h ha⟩
  · exact ⟨(a, false), by simp, ha⟩

private theorem implication2_clause {α : Type} (P : α → Prop) (a b c : α)
    (h : P a → P b → P c) :
    ClauseHolds P [(a, false), (b, false), (c, true)] := by
  classical
  by_cases ha : P a
  · by_cases hb : P b
    · exact ⟨(c, true), by simp, h ha hb⟩
    · exact ⟨(b, false), by simp, hb⟩
  · exact ⟨(a, false), by simp, ha⟩

private theorem implication2_middle_clause {α : Type} (P : α → Prop) (a b c : α)
    (h : P a → P b → P c) :
    ClauseHolds P [(a, false), (c, true), (b, false)] := by
  classical
  by_cases ha : P a
  · by_cases hb : P b
    · exact ⟨(c, true), by simp, h ha hb⟩
    · exact ⟨(b, false), by simp, hb⟩
  · exact ⟨(a, false), by simp, ha⟩

private theorem implication3_clause {α : Type} (P : α → Prop) (a b c d : α)
    (h : P a → P b → P c → P d) :
    ClauseHolds P [(a, false), (b, false), (c, false), (d, true)] := by
  classical
  by_cases ha : P a
  · by_cases hb : P b
    · by_cases hc : P c
      · exact ⟨(d, true), by simp, h ha hb hc⟩
      · exact ⟨(c, false), by simp, hc⟩
    · exact ⟨(b, false), by simp, hb⟩
  · exact ⟨(a, false), by simp, ha⟩

private theorem total_clause {α : Type} {N : Nat} (P : α → Prop)
    (f : Fin N → α) (a : Fin N) (ha : P (f a)) :
    ClauseHolds P ((List.finRange N).map fun b => (f b, true)) := by
  refine ⟨(f a, true), ?_, ha⟩
  exact List.mem_map.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩

variable {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)

abbrev Holds (c : Std.Sat.CNF.Clause (Atom N)) : Prop :=
  ClauseHolds (Meaning M rc x) c

theorem d_total (a : Fin N) (q : Fin 19) :
    Holds M rc x ((List.finRange N).map fun b => (Atom.d a q b, true)) :=
  total_clause _ _ (M.step a q.val) rfl

theorem d_distinct (a : Fin N) (q : Fin 19) (b c : Fin N) (hne : b ≠ c) :
    Holds M rc x [(Atom.d a q b, false), (Atom.d a q c, false)] := by
  apply negative_pair
  intro hb hc
  exact hne (hb.symm.trans hc)

theorem s_total (xs : List Nat) :
    Holds M rc x ((List.finRange N).map fun a => (Atom.s xs a, true)) :=
  total_clause _ _ (M.run M.start xs) rfl

theorem s_distinct (xs : List Nat) (a b : Fin N) (hne : a ≠ b) :
    Holds M rc x [(Atom.s xs a, false), (Atom.s xs b, false)] := by
  apply negative_pair
  intro ha hb
  exact hne (ha.symm.trans hb)

theorem s_unit (xs : List Nat) (a : Fin N) (h : M.run M.start xs = a) :
    Holds M rc x [(Atom.s xs a, true)] :=
  positive_unit _ _ h

theorem s_excluded (xs : List Nat) (a : Fin N) (h : M.run M.start xs ≠ a) :
    Holds M rc x [(Atom.s xs a, false)] :=
  negative_unit _ _ h

theorem s_transition (xs : List Nat) (q : Fin 19) (a b : Fin N) :
    Holds M rc x
      [(Atom.s xs a, false), (Atom.d a q b, false),
       (Atom.s (xs ++ [q.val]) b, true)] := by
  apply implication2_clause
  intro hs hd
  exact sample_prefix_transition M xs q.val a b hs hd

theorem accept_forward (w : Sample) (a : Fin N) :
    Holds M rc x
      [(Atom.s w.letters a, false), (Atom.accept w, false),
       (Atom.e a w.slot, true)] := by
  apply implication2_clause
  intro hs ha
  change M.final (M.run M.start w.letters) (slotCenter w.slot.val) = true at ha
  change M.final a (slotCenter w.slot.val) = true
  rw [hs] at ha
  exact ha

theorem accept_backward (w : Sample) (a : Fin N) :
    Holds M rc x
      [(Atom.s w.letters a, false), (Atom.accept w, true),
       (Atom.e a w.slot, false)] := by
  apply implication2_middle_clause
  intro hs he
  change M.final (M.run M.start w.letters) (slotCenter w.slot.val) = true
  rw [hs]
  exact he

theorem accept_positive (w : Sample) (h : M.accepts w.word) :
    Holds M rc x [(Atom.accept w, true)] :=
  positive_unit _ _ h

theorem accept_negative (w : Sample) (h : ¬ M.accepts w.word) :
    Holds M rc x [(Atom.accept w, false)] :=
  negative_unit _ _ h

theorem accept_implication (u v : Sample) (h : M.accepts u.word → M.accepts v.word) :
    Holds M rc x [(Atom.accept u, false), (Atom.accept v, true)] :=
  implication_clause _ _ _ h

theorem monitor_initial :
    Holds M rc x [(Atom.monitor M.start .m0, true)] :=
  positive_unit _ _ (monitor_product_initial M)

theorem monitor_transition (a b : Fin N) (m : MonitorState) (q : Fin 19)
    (hq : pairAllowed (m == .m0) q.val = true) :
    Holds M rc x
      [(Atom.monitor a m, false), (Atom.d a q b, false),
       (Atom.monitor b (monitorStep m q.val), true)] := by
  apply implication2_clause
  intro hr hd
  change MonitorReachable M b (monitorStep m q.val)
  rw [← hd]
  exact monitor_product_edge M a m q.val hr hq

theorem monitor_terminal (hs : Safe M) (a : Fin N)
    (m : MonitorState) (z : Fin 11)
    (hbad : badTerminal m (slotCenter z.val) = true) :
    Holds M rc x [(Atom.monitor a m, false), (Atom.e a z, false)] := by
  apply negative_pair
  intro hr he
  have hc : Encoding.CenterValid (slotCenter z.val) := decodeCenter_valid z
  have hf := monitor_product_terminal M hs a m (slotCenter z.val) hr hc hbad
  change M.final a (slotCenter z.val) = true at he
  rw [hf] at he
  cases he

theorem closure_initial (hn : NativeClosureRows M rc x) :
    Holds M rc x [(Atom.rc ⟨0, by decide⟩ M.start M.start, true)] :=
  positive_unit _ _ hn.initial

theorem closure_input (hn : NativeClosureRows M rc x)
    (i : Fin 45) (q : Fin 19) (a b p : Fin N)
    (hactive : stepRows i.val q.val ≠ []) :
    Holds M rc x
      [(Atom.rc i a b, false), (Atom.d a q p, false),
       (Atom.x i q p b, true)] := by
  apply implication2_clause
  exact hn.input i.val i.isLt q.val q.isLt hactive a b p

theorem closure_edge (hn : NativeClosureRows M rc x)
    (i j : Fin 45) (q o : Fin 19) (p b p' : Fin N)
    (hrow : (j.val, o.val) ∈ stepRows i.val q.val) :
    Holds M rc x
      [(Atom.x i q p b, false), (Atom.d b o p', false),
       (Atom.rc j p p', true)] := by
  apply implication2_clause
  exact hn.edge i.val i.isLt q.val q.isLt (j.val, o.val) hrow p b p'

theorem closure_short (hn : NativeClosureRows M rc x)
    (i : Fin 45) (z z' : Fin 11) (a b : Fin N)
    (hrow : FinishRow.mk none z'.val ∈ finishRows i.val z.val) :
    Holds M rc x
      [(Atom.rc i a b, false), (Atom.e a z, false), (Atom.e b z', true)] := by
  apply implication2_clause
  intro hr hf
  exact hn.terminal i.val i.isLt z.val z.isLt
    ⟨none, z'.val⟩ hrow a b hr hf

theorem closure_long (hn : NativeClosureRows M rc x)
    (i : Fin 45) (z z' : Fin 11) (o : Fin 19) (a b p : Fin N)
    (hrow : FinishRow.mk (some o.val) z'.val ∈ finishRows i.val z.val) :
    Holds M rc x
      [(Atom.rc i a b, false), (Atom.e a z, false),
       (Atom.d b o p, false), (Atom.e p z', true)] := by
  apply implication3_clause
  intro hr hf hd
  have ht := hn.terminal i.val i.isLt z.val z.isLt
    ⟨some o.val, z'.val⟩ hrow a b hr hf
  change M.final (M.step b o.val) (slotCenter z'.val) = true at ht
  change M.final p (slotCenter z'.val) = true
  rw [hd] at ht
  exact ht

#print axioms clauseHolds_eval
#print axioms cnfHolds_sat
#print axioms d_total
#print axioms d_distinct
#print axioms s_total
#print axioms s_distinct
#print axioms s_unit
#print axioms s_excluded
#print axioms s_transition
#print axioms accept_forward
#print axioms accept_backward
#print axioms accept_positive
#print axioms accept_negative
#print axioms accept_implication
#print axioms monitor_initial
#print axioms monitor_transition
#print axioms monitor_terminal
#print axioms closure_initial
#print axioms closure_input
#print axioms closure_edge
#print axioms closure_short
#print axioms closure_long
end Agent104.DFASafety.NativeCNF
