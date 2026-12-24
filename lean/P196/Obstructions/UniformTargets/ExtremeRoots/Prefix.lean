import P196.Automata.RootLanguages.RootRun.Root
import P196.Obstructions.UniformTargets.ExtremeIsolation.Main
import P196.Automata.RootLanguages.AdjacentCounts.Trace

/-! The actual all-base position-prefix semantics for E2 root reachability.
Carry bounds are derived from the original TStep and canonical root ports. -/

namespace P196.PaperExtremeRoots

open MultiCounterJunction

/-- A finite spatial prefix of the actual position automaton. The first
outer coefficient is positive, as required for a canonical positive numeral. -/
structure PhysicalPrefix (b p width : Nat) (g : Nat → Bool) where
  coefficient : Nat → Nat → Nat
  state : Nat → Nat → TState
  positivePeriod : 0 < p
  bounded : ∀ i, i < width → ∀ t, t ≤ p → coefficient i t ≤ 2 * b - 2
  closed : ∀ i, i < width → coefficient i p = coefficient i 0
  steps : ∀ i, i < width → ∀ t, t < p →
    TStep b (if g t then 1 else 0) (coefficient i t) (coefficient i (t + 1))
      (state i t) (state (i + 1) t)
  canonical : ∀ t, t < p → state 0 t = PaperRootRun.rootState (g t)
  firstPositive : 0 < coefficient 0 0

/-- Non-overflow z and the mismatch flag carry no information in the source
position cut. Only overflow times constrain its delayed upper digit. -/
def Cut (p : Nat) (g : Nat → Bool) (L c Y : Nat) (s : Nat → TState) : Prop :=
  ∀ t, t < p → (s t).a = L ∧ (s t).h = c ∧ (g t = true → (s t).z = Y)

abbrev ZeroCut (p : Nat) (g : Nat → Bool) (s : Nat → TState) : Prop := Cut p g 0 0 0 s
abbrev TopCut (b p : Nat) (g : Nat → Bool) (s : Nat → TState) : Prop := Cut p g 1 1 (b - 1) s

theorem state_bounds {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (i : Nat) (hi : i ≤ width)
    (t : Nat) (ht : t < p) :
    (P.state i t).a ≤ 1 ∧ (P.state i t).h ≤ 1 ∧ (P.state i t).z < b := by
  induction i with
  | zero =>
    rw [P.canonical t ht]
    unfold PaperRootRun.rootState
    cases g t <;> simp <;> omega
  | succ i ih =>
    have hp := ih (by omega)
    have hx := P.bounded i (by omega) t (by omega)
    obtain ⟨r, hr, _, _, he⟩ := P.steps i (by omega) t ht
    rw [he]
    have hd : (P.coefficient i t + (P.state i t).a) / b < 2 := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
      omega
    exact ⟨by simpa using Nat.le_of_lt_succ hd, hr, Nat.mod_lt _ (by omega)⟩

/-- Exact entries passed to the already verified extreme-predecessor checker. -/
def entry (g : Bool) (x : Nat) (s : TState) : PaperExtremeIsolation.Triple :=
  (x, s.a, if g then s.z else 0)

theorem tstep_entry {b L c Y x y : Nat} {g : Bool} {s s' : TState}
    (hs : TStep b (if g then 1 else 0) x y s s')
    (hx : x ≤ 2 * b - 2) (ha : s.a ≤ 1) (hz : s.z < b)
    (ht : s'.a = L ∧ s'.h = c ∧ (g = true → s'.z = Y)) :
    PaperExtremeIsolation.Admissible b L c Y g (entry g x s) ∧
      y = PaperExtremeIsolation.next b c g (entry g x s) ∧ s.h = (x + c) / b := by
  obtain ⟨r, hr, hh, hy, he⟩ := hs
  have hc : r = c := by simpa only [he] using ht.2.1
  subst r
  have hl : (x + s.a) / b = L := by simpa only [he] using ht.1
  have hd : g = true → (x + c) % b = Y := by
    intro hg
    simpa only [he] using ht.2.2 hg
  cases g <;> simp only [entry, PaperExtremeIsolation.Admissible,
    PaperExtremeIsolation.next, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    Nat.one_ne_zero] at *
  · exact ⟨⟨hx, ha, hl, True.intro⟩, hy, hh.symm⟩
  · exact ⟨⟨hx, ha, hl, hd True.intro, hz⟩, hy, hh.symm⟩

#print axioms state_bounds
#print axioms tstep_entry

end P196.PaperExtremeRoots
