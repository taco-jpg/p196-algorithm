import P196.Automata.Actual196.FoldedDFA.ForcedTransitionCollisions.Separation

/-! Count adjacent pair sums separately in each residue class of positions.
The rule may use exact length, both ends, center, a value residue and a
finite safety lookahead. It need not be a regular language. -/
namespace Fusion196.LocalCounts
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tags (p : Nat) (w : Word) : List (Nat × Nat × Nat) :=
  (w.pairs.zip w.pairs.tail).mapIdx fun i xy => (i % p, xy)

/-- Each entry tests the forbidden predicate before taking the next step. -/
def flags : Nat → Word → List Bool
  | 0, _ => []
  | h+1, w => decide (FiniteBad w) :: flags h (stepWord w)

def Match (e p m h : Nat) (u v : Word) : Prop :=
  u.pairs.length = v.pairs.length ∧ u.center = v.center ∧
  u.pairs.take e = v.pairs.take e ∧
  u.pairs.reverse.take e = v.pairs.reverse.take e ∧
  (tags p u).Perm (tags p v) ∧
  value (columns u) (width u) % m = value (columns v) (width v) % m ∧
  flags h u = flags h v

instance (e p m h : Nat) (u v : Word) : Decidable (Match e p m h u v) := by
  unfold Match
  infer_instance

/-- The word predicate need only be constant within classes of admissible inputs. -/
def Stable (e p m h : Nat) (A : Word → Prop) : Prop :=
  ∀ u v, Ready u → Ready v → Match e p m h u v → A u → A v

structure Invariant (A : Word → Prop) : Prop where
  seed : A ⟨[7], some 18⟩
  step : ∀ w, Ready w → A w → A (stepWord w)
  safe : ∀ w, Ready w → A w → ¬ FiniteBad w

variable {A : Word → Prop}

theorem along (I : Invariant A) (u : Word) (ws : List Word)
    (test : checkForwardChain u ws = true) (ha : A u) : ∀ v ∈ u :: ws, A v := by
  induction ws generalizing u with
  | nil => simpa using ha
  | cons x xs ih =>
    simp only [checkForwardChain, Bool.and_eq_true] at test
    have eq : stepWord u = x := of_decide_eq_true test.1.2
    have hx := I.step u (of_decide_eq_true test.1.1) ha
    rw [eq] at hx
    exact List.forall_mem_cons.mpr ⟨ha, ih x test.2 hx⟩

theorem impossible (I : Invariant A) (u : Word) (ws : List Word)
    (test : checkBadChain u ws = true) (ha : A u) : False := by
  induction ws generalizing u with
  | nil =>
    simp only [checkBadChain, Bool.and_eq_true] at test
    exact I.safe u (of_decide_eq_true test.1) ha (of_decide_eq_true test.2)
  | cons x xs ih =>
    simp only [checkBadChain, Bool.and_eq_true] at test
    have eq : stepWord u = x := of_decide_eq_true test.1.2
    have hx := I.step u (of_decide_eq_true test.1.1) ha
    rw [eq] at hx
    exact ih x test.2 hx

theorem of_boolean {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : Invariant B.toDFA.accepts := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨ho, hs, hh, hi⟩ := pass
  have hc := horn_next_closed B.toDFA (fun s a b => rb s a b = true)
    ((checkHorn_iff B.toDFA rb).mp hh)
  have hs' := safety_rows_sound B raw hs ((checkOneHot_iff B).mp ho)
  exact ⟨(checkActual196Seed_iff B).mp hi,
    fun _ hr ha => ready_step_accepted B.toDFA hc hr ha,
    fun _ hr ha hb => ready_bad_rejected B.toDFA hs' hr hb ha⟩

#print axioms of_boolean
end Fusion196.LocalCounts
