import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! Semantic terminal-mask inference for fixed transitions in the actual
decimal-196 checker. The edge relation quantifies over every admissible
width. This module does not decide that relation or produce a DFA witness. -/
namespace Fusion196.TerminalSaturation
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false

abbrev Cell (N : Nat) := Fin N × Option Nat

def cell {N : Nat} (M : DFA N) (w : Word) : Cell N :=
  (M.run M.start w.pairs, w.center)

def seed : Word := ⟨[7], some 18⟩

def Edge {N : Nat} (M : DFA N) (u v : Cell N) : Prop :=
  ∃ L q, Admissible L q ∧ u = cell M (foldPrefix L q) ∧
    v = cell M (foldPrefix (nextWidth q L) (nextColumns q L))

def Forbidden {N : Nat} (M : DFA N) (u : Cell N) : Prop :=
  ∃ L q, Admissible L q ∧ BadWord L q ∧ u = cell M (foldPrefix L q)

inductive Forced {N : Nat} (M : DFA N) : Cell N → Prop
  | seedCell : Forced M (cell M seed)
  | next {u v : Cell N} : Forced M u → Edge M u v → Forced M v

def setFinal {N : Nat} (M : DFA N) (mask : Fin N → Option Nat → Bool) : DFA N :=
  { M with final := mask }

theorem accepts_setFinal {N : Nat} (M : DFA N) (mask : Fin N → Option Nat → Bool)
    (w : Word) :
    (setFinal M mask).accepts w ↔ mask (cell M w).1 (cell M w).2 = true :=
  Iff.rfl

/-- Every admissibly closed mask accepting the literal seed contains the
whole reachable set. -/
theorem forced_accepted {N : Nat} (M : DFA N) (mask : Fin N → Option Nat → Bool)
    (hc : Closed (setFinal M mask)) (hseed : (setFinal M mask).accepts seed)
    (u : Cell N) (h : Forced M u) : mask u.1 u.2 = true := by
  induction h with
  | seedCell => exact (accepts_setFinal M mask seed).mp hseed
  | next _ he ih =>
    obtain ⟨L,q,ha,hfrom,hto⟩ := he
    rw [hfrom] at ih
    rw [hto]
    exact (accepts_setFinal M mask _).mp
      (hc L q ha ((accepts_setFinal M mask _).mpr ih))

noncomputable def leastMask {N : Nat} (M : DFA N) (q : Fin N) (z : Option Nat) : Bool :=
  @decide (Forced M (q,z)) (Classical.propDecidable _)

theorem leastMask_true {N : Nat} (M : DFA N) (u : Cell N) :
    leastMask M u.1 u.2 = true ↔ Forced M u := by
  classical
  rcases u with ⟨q,z⟩
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem least_closed {N : Nat} (M : DFA N) : Closed (setFinal M (leastMask M)) := by
  intro L q ha h
  have hu := (leastMask_true M _).mp ((accepts_setFinal M _ _).mp h)
  exact (accepts_setFinal M _ _).mpr ((leastMask_true M _).mpr
    (Forced.next hu ⟨L,q,ha,rfl,rfl⟩))

theorem least_seed {N : Nat} (M : DFA N) : (setFinal M (leastMask M)).accepts seed :=
  (accepts_setFinal M _ _).mpr ((leastMask_true M _).mpr Forced.seedCell)

theorem safe_iff_no_forbidden {N : Nat} (M : DFA N) (mask : Fin N → Option Nat → Bool) :
    Safe (setFinal M mask) ↔
      ∀ u, Forbidden M u → mask u.1 u.2 ≠ true := by
  constructor
  · intro h u hb hmask
    obtain ⟨L,q,ha,hbad,hu⟩ := hb
    rw [hu] at hmask
    exact h L q ha ((accepts_setFinal M mask _).mpr hmask) hbad
  · intro h L q ha hacc hbad
    exact h _ ⟨L,q,ha,hbad,rfl⟩ ((accepts_setFinal M mask _).mp hacc)

/-- For fixed deterministic transitions, a safe closed final mask exists
exactly when the least reachable set avoids all forbidden cells. -/
theorem completion_iff {N : Nat} (M : DFA N) :
    (∃ mask, Safe (setFinal M mask) ∧ Closed (setFinal M mask) ∧ (setFinal M mask).accepts seed) ↔
      (∀ u, Forced M u → ¬ Forbidden M u) := by
  constructor
  · rintro ⟨mask,hs,hc,hseed⟩ u hr hb
    exact (safe_iff_no_forbidden M mask).mp hs u hb
      (forced_accepted M mask hc hseed u hr)
  · intro h
    refine ⟨leastMask M, (safe_iff_no_forbidden M _).mpr ?_, least_closed M, least_seed M⟩
    intro u hb hm
    exact h u ((leastMask_true M u).mp hm) hb

/-- A path to a forbidden cell rejects every passing Boolean certificate
whose deterministic transitions give that path. -/
theorem forbidden_reachable_excludes_checker {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (u : Cell N) (hr : Forced B.toDFA u) (hb : Forbidden B.toDFA u) :
    checkBooleanCertificate196 B raw rb ≠ true := by
  intro pass
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  rcases pass with ⟨hone, hsafe, hhorn, hseed⟩
  have hs := safety_rows_sound B raw hsafe ((checkOneHot_iff B).mp hone)
  have hc := horn_next_closed B.toDFA _ ((checkHorn_iff B.toDFA rb).mp hhorn)
  exact (completion_iff B.toDFA).mp
    ⟨B.toDFA.final, hs, hc, (checkActual196Seed_iff B).mp hseed⟩ u hr hb

#print axioms completion_iff
#print axioms forbidden_reachable_excludes_checker
end Fusion196.TerminalSaturation
