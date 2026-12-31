import Lean
import P196.Actual196SourceNineE8ConstrainedEighthExclusions

/-!
The saved third-head18 continuation reaches39 prefixes whose outer two pairs
agree but an inner pair disagrees. Full eight-column symmetry, not only the
outer two pairs, forces width at least nine before taking an actual predecessor.
The accepted original predecessor proof is reused as an imported private constant.
No listed frontier prefix is asserted to be ancestry-dead by this module.
-/
namespace Actual196EightFullReflectionAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8ConstrainedEighthExclusions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fullEightOld%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SourceNineE8ConstrainedEighthExclusions
    (`Actual196SourceNineE8ConstrainedEighthExclusions ++ n.getId)))

def BreaksFullEightReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 7 0 ∨
  p.getD 1 0 ≠ p.getD 6 0 ∨
  p.getD 2 0 ≠ p.getD 5 0 ∨
  p.getD 3 0 ≠ p.getD 4 0

inductive FullEightAncestorDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : BreaksFullEightReflection p)
      (previous : ∀ q : List Nat, q ∈ prefixPredecessors p → FullEightAncestorDead q) :
      FullEightAncestorDead p

theorem outer_reflection_implies_full (p : List Nat)
    (h : BreaksEightOuterReflection p) : BreaksFullEightReflection p := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem outer_dead_implies_full {p : List Nat}
    (h : EightAncestorDead p) : FullEightAncestorDead p := by
  induction h with
  | @step p hreflection _hprevious ih =>
    exact FullEightAncestorDead.step (outer_reflection_implies_full p hreflection) ih

private theorem actual_full_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=p)
    (hbad : BreaksFullEightReflection p) : 9≤L := by
  rcases hbad with h0 | h1 | h2 | h3
  · exact (fullEightOld% actual_eight_nonreflection_width)
      t L d p hL hd hp (Or.inl h0)
  · exact (fullEightOld% actual_eight_nonreflection_width)
      t L d p hL hd hp (Or.inr h1)
  · by_cases hlarge : 9≤L
    · exact hlarge
    · have hLeq : L=8 := by omega
      have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 2 (by omega)
      have hleft := congrArg (fun s : List Nat => s.getD 2 0) hp
      have hright := congrArg (fun s : List Nat => s.getD 5 0) hp
      change columnSum d L 2=p.getD 2 0 at hleft
      change columnSum d L 5=p.getD 5 0 at hright
      rw [show L-1-2=5 by omega,hleft,hright] at hs
      exact False.elim (h2 hs)
  · by_cases hlarge : 9≤L
    · exact hlarge
    · have hLeq : L=8 := by omega
      have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 3 (by omega)
      have hleft := congrArg (fun s : List Nat => s.getD 3 0) hp
      have hright := congrArg (fun s : List Nat => s.getD 4 0) hp
      change columnSum d L 3=p.getD 3 0 at hleft
      change columnSum d L 4=p.getD 4 0 at hright
      rw [show L-1-3=4 by omega,hleft,hright] at hs
      exact False.elim (h3 hs)

theorem full_eight_ancestor_dead_actual_impossible {p : List Nat}
    (hdead : FullEightAncestorDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 8≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 8=p → False := by
  induction hdead with
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL9 := actual_full_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ :=
      (fullEightOld% actual_eight_predecessor) t L d p hL9 hd hp
    exact ih (wordPrefix (columnSum e K) 8) hmem (t-1) K e hK he rfl

def reflectionFrontier : List (List Nat) :=
  [[1,15,8,12,17,4,15,1],[14,3,6,6,3,5,3,14],[14,3,6,6,3,14,3,14],[14,3,6,6,12,5,3,14],[14,3,6,6,12,14,3,14],[14,3,6,15,3,5,3,14],[14,3,6,15,3,14,3,14],[14,3,6,15,12,5,3,14],[14,3,6,15,12,14,3,14],[14,3,15,6,3,5,3,14],[14,3,15,6,3,14,3,14],[14,3,15,6,12,5,3,14],[14,3,15,6,12,14,3,14],[14,3,15,15,3,5,3,14],[14,3,15,15,3,14,3,14],[14,3,15,15,12,5,3,14],[14,3,15,15,12,14,3,14],[14,12,6,6,3,5,12,14],[14,12,6,6,3,14,12,14],[14,12,6,6,12,5,12,14],[14,12,6,6,12,14,12,14],[14,12,6,15,3,5,12,14],[14,12,6,15,3,14,12,14],[14,12,6,15,12,5,12,14],[14,12,6,15,12,14,12,14],[14,12,15,6,3,5,12,14],[14,12,15,6,3,14,12,14],[14,12,15,6,12,5,12,14],[14,12,15,6,12,14,12,14],[14,12,15,15,3,5,12,14],[14,12,15,15,3,14,12,14],[14,12,15,15,12,5,12,14],[14,12,15,15,12,14,12,14],[4,11,7,1,1,15,11,4],[4,11,7,3,6,17,11,4],[1,3,7,9,5,11,3,1],[2,6,16,1,2,0,6,2],[2,16,13,8,5,1,16,2],[1,17,2,18,5,12,17,1]]

theorem reflection_frontier_breaks_full (p : List Nat)
    (hp : p ∈ reflectionFrontier) : BreaksFullEightReflection p := by
  simp only [reflectionFrontier,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold BreaksFullEightReflection <;> decide

theorem actual_reflection_frontier_width
    (p : List Nat) (hp : p ∈ reflectionFrontier)
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 8=p) : 9≤L :=
  actual_full_nonreflection_width t L d p hL hd hprefix
    (reflection_frontier_breaks_full p hp)

#print axioms outer_reflection_implies_full
#print axioms outer_dead_implies_full
#print axioms full_eight_ancestor_dead_actual_impossible
#print axioms reflection_frontier_breaks_full
#print axioms actual_reflection_frontier_width

end Actual196EightFullReflectionAncestry
