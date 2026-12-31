import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate

/-!
Nine-column ancestry proof objects. The rank-tree lookup and complete-row
soundness are reused from the accepted PrefixCertificate module.
No ordering or saved edge list is trusted by this proof.
The reflection/actual-soundness pattern is adapted from accepted c54d;
the generic framework has zero independent mathematical novelty.
-/
namespace C2NineAncestorCertificate

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksNineReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 8 0 ∨ p.getD 1 0 ≠ p.getD 7 0 ∨
  p.getD 2 0 ≠ p.getD 6 0 ∨ p.getD 3 0 ≠ p.getD 5 0

inductive NineAncestorDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : BreaksNineReflection p)
      (previous : ∀ q : List Nat, q ∈ prefixPredecessors p → NineAncestorDead q) :
      NineAncestorDead p

theorem checked_ranks_dead {tree : RankTree}
    (checked : CheckedRows tree prefixPredecessors)
    (reflection : tree.All (fun p _ => BreaksNineReflection p)) :
    ∀ (r : Nat) (p : List Nat), lookup tree p=some r → NineAncestorDead p := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hp
    apply NineAncestorDead.step
    · exact lookup_all reflection hp
    · intro q hq
      obtain ⟨s,hs,hlt⟩ := checkedRows_closed checked hp hq
      exact ih s hlt q hs

#print axioms checked_ranks_dead
end C2NineAncestorCertificate
