import EqualLengthPaths
import BranchingFactor

/-! In addition to exact synchronization, locate the first unequal
substitution in a real orbit and retain a full continuation after it. -/
namespace Fusion196.EqualLengthPaths
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.UniversalProfiles Fusion196.TerminalSaturation
open Fusion196.CountLayers
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {k n : Nat} {w : Word}

def Split (k : Nat) : Prop :=
  ∃ n w L q, Genuine n w ∧ Admissible L q ∧ Agree k w (foldPrefix L q) ∧
    w ≠ foldPrefix L q ∧ Wide k w (foldPrefix L q) ∧ 4*k ≤ n+7 ∧
    2*k ≤ w.pairs.length+2 ∧ Branching (k-2) w.pairs ∧
    (∀ t : List Nat, t.length < k → (Ends t w.pairs ↔ Ends t (foldPrefix L q).pairs)) ∧
    (BadWord L q ∨ Tail k (outputRow L q))

theorem locate (hk : 2 ≤ k) (hw : Genuine n w) (L : Nat) (q : Nat → Nat)
    (had : Admissible L q) (he : Agree k w (foldPrefix L q)) (hne : w ≠ foldPrefix L q)
    (ht : BadWord L q ∨ Tail k (outputRow L q)) : Split k := by
  have h₁ := hw.length.1
  have h₂ := fold_bounded had
  have hb := he.1.equal_length_bound h₁ h₂ hne he.2
  refine ⟨n,w,L,q,hw,had,he,hne,he.1.wide h₁ h₂ hne,?_,hb,
    he.1.branching hk h₁ h₂ hne,he.1.suffix h₁ h₂,ht⟩
  have hd := hw.length.2
  unfold digits at hd
  omega

theorem Tail.first (hk : 2 ≤ k) (h : Tail k w) (hw : Genuine n w) :
    RealHit ∨ Split k := by
  induction h generalizing n with
  | @halt u L q ha he hb =>
      by_cases hu : u = foldPrefix L q
      · subst u
        exact Or.inl ⟨_,L,q,hw,ha,hb⟩
      · exact Or.inr (locate hk hw L q ha he hu (.inl hb))
  | @step u L q ha he ht ih =>
      by_cases hu : u = foldPrefix L q
      · subst u
        exact ih (.advance L q hw ha)
      · exact Or.inr (locate hk hw L q ha he hu (.inr ht))

theorem Split.exclude (h : Split k) : Obstruction k := by
  obtain ⟨n,u,L,q,hw,ha,he,_,_,_,_,_,_,ht⟩ := h
  rcases ht with hb | htail
  · exact ⟨u,hw.path k,L,q,ha,hb,he.1⟩
  · exact htail.forget.from_path (.advance L q (hw.path k) ha he.1)

theorem no_finite_dfa_196_iff_deep_split :
    (∀ (N : Nat) (M : DFA N), Closed M → Safe M →
      ¬ M.accepts ⟨[7],some 18⟩) ↔ RealHit ∨ ∀ k : Nat, 2 ≤ k → Split k := by
  constructor
  · intro h
    by_cases hit : RealHit
    · exact Or.inl hit
    refine Or.inr ?_
    intro k hk
    have ht := no_finite_dfa_196_iff_equal_lengths.mp h k (by omega)
    exact (ht.first hk .init).resolve_left hit
  · rintro (hit|splits)
    · exact no_finite_dfa_196_iff_first.mpr (.inl hit)
    · apply no_finite_dfa_196_iff.mpr
      intro n
      exact ⟨n+2,by omega,(splits (n+2) (by omega)).exclude⟩

#print axioms locate
#print axioms Tail.first
#print axioms Split.exclude
#print axioms no_finite_dfa_196_iff_deep_split
end Fusion196.EqualLengthPaths
