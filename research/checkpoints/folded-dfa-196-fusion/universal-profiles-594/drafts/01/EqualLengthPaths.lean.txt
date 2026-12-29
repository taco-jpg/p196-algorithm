import CountLayers
import FirstDivergence

/-! A common physical clock for every substitution in an all-table path.
Substitutions are required to have identical lengths. Only actual decimal
successors can increase the number of pairs. -/
namespace Fusion196.EqualLengthPaths
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.UniversalProfiles Fusion196.TerminalSaturation
open Fusion196.CountLayers
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def Agree (k : Nat) (w v : Word) : Prop := Same k w v ∧ w.pairs.length = v.pairs.length

inductive Tail (k : Nat) : Word → Prop
  | halt {w : Word} (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
      (he : Agree k w (foldPrefix L q)) (hb : BadWord L q) : Tail k w
  | step {w : Word} (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
      (he : Agree k w (foldPrefix L q)) (h : Tail k (outputRow L q)) : Tail k w

variable {k : Nat} {w v : Word}

theorem Agree.refl (k : Nat) (w : Word) : Agree k w w := ⟨⟨rfl,rfl⟩,rfl⟩

theorem Agree.trans {u : Word} (h : Agree k u w) (g : Agree k w v) : Agree k u v :=
  ⟨⟨h.1.1.trans g.1.1,h.1.2.trans g.1.2⟩,h.2.trans g.2⟩

theorem Tail.transport (h : Tail k v) (he : Agree k w v) : Tail k w := by
  cases h with
  | halt L q ha e hb => exact .halt L q ha (he.trans e) hb
  | step L q ha e ht => exact .step L q ha (he.trans e) ht

theorem Tail.forget (h : Tail k w) : Future k w := by
  induction h with
  | halt L q ha e hb => exact .halt L q ha hb e.1
  | step L q ha e _ ih => exact .edge L q ha e.1 ih

theorem gap (hk : 0 < k) (hg : ¬ Tail k seed) :
    ∃ n, ∃ A : DFA n, Closed A ∧ Safe A ∧ A.accepts ⟨[7],some 18⟩ := by
  obtain ⟨n,M,ho⟩ := universal_observer k hk
  let P := fun (j : Nat) (c : Cell n) =>
    ∀ u : Word, j = u.pairs.length → c = cell M u → ¬ Tail k u
  have hl (L : Nat) (q : Nat → Nat) : (foldPrefix L q).pairs.length = L/2 := by
    simp [foldPrefix]
  apply regularize_count M P
  · intro u hj he ht
    exact hg (ht.transport ⟨ho _ _ he,hj⟩)
  · intro L q had hp u hj he ht
    apply hp _ (hl L q).symm rfl
    exact .step L q had (.refl _ _) (ht.transport
      ⟨ho _ _ he,(hl _ _).trans hj⟩)
  · intro L q had hp hb
    exact hp _ (hl L q).symm rfl (.halt L q had (.refl _ _) hb)

/-- A single refutation for all k-state transition tables without ANY
length changes at any of the substitutions. This equivalence does not
supply the paths. -/
theorem no_finite_dfa_196_iff_equal_lengths :
    (∀ (N : Nat) (M : DFA N), Closed M → Safe M →
      ¬ M.accepts ⟨[7],some 18⟩) ↔ ∀ k : Nat, 0 < k → Tail k seed := by
  constructor
  · intro h k hk
    apply Classical.byContradiction
    intro hn
    obtain ⟨N,M,hc,hs,ha⟩ := gap hk hn
    exact h N M hc hs ha
  · intro h N M hc hs
    exact excludes ((h N M.positive).forget.from_path .init) M hc hs

#print axioms Tail.transport
#print axioms Tail.forget
#print axioms gap
#print axioms no_finite_dfa_196_iff_equal_lengths
end Fusion196.EqualLengthPaths
