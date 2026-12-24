import P196.N228SpatialEightB.PrefixProjection
import P196.N228SpatialEightB.PrefixCertificates.Check

/-! Bind the generic finite checker to the actual spatial-eight row.
All physical acceptance and omitted-tail information enters through the
established prefix equation. The finite checker is reused unchanged. -/
namespace N228SpatialEightB.PrefixCertificates
open N152CarrySeparation

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exactly the four fields occurring in the physical prefix equation. -/
def actualRow (t s : Nat) : Row where
  source := word t s
  lowIn := (rightFrameAt t s).lowIn
  highLeft := (rightFrameAt t s).highLeft0
  target := (rightFrameAt t s).targetLeft++word (t+1) s

/-- The finite checker evaluates the same retained physical source,
including its extra coefficient and actual omitted-tail carry witness. -/
theorem actualRow_raw (t s : Nat) (A : List Nat) (z b : Nat) :
    raw (actualRow t s) A z b=rightPrefixRaw t s A z b := by
  simpa only [raw,actualRow] using (rightPrefixRaw_eq t s A z b).symm

private theorem actualRow_equation (k t s : Nat)
    (A B : List Nat) (z b : Nat)
    (he : (rightPrefixRaw t s A z b).take
      ((rightFrameAt t s).targetLeft.length+8+k)=
        (rightFrameAt t s).targetLeft++word (t+1) s++B) :
    (raw (actualRow t s) A z b).take ((actualRow t s).target.length+k)=
      (actualRow t s).target++B := by
  rw [actualRow_raw]
  simpa only [actualRow,List.length_append,word_length,List.append_assoc] using he

/-- Every necessary physical prefix edge supplies one of the finite
checker's complete successor calculations, with the same two witnesses. -/
theorem rightPrefixEdge_step (k t s : Nat) (A B : List Nat)
    (h : RightPrefixEdge k t s A B) :
    ∃ z : Fin 19, ∃ b : Fin 2,
      step (actualRow t s) k A z.val b.val=some B := by
  obtain ⟨_,hB,z,b,he⟩ := h
  exact ⟨z,b,step_of_equation (actualRow t s) k A B z.val b.val hB
    (actualRow_equation k t s A B z.val b.val he)⟩

/-- Consume the numerical check on the actual row. Both shorter-prefix
memberships are explicit inputs from the preceding certified level; saved
adjacency lists and a producer's pruning run are not assumptions. -/
theorem rightPrefixEdge_checked (t s k M : Nat) (S T : Labels)
    (hc : rowCheckB (actualRow t s) k M S T=true)
    (p : List Nat) (hp : p∈S.prior) (a : Fin 19)
    (B : List Nat) (ht : B.take k∈T.prior)
    (h : RightPrefixEdge (k+1) t s (p++[a.val]) B) :
    potential T B ≤ potential S (p++[a.val]) ∧
    (potential S (p++[a.val])=M ∨ potential T B<potential S (p++[a.val])) ∧
    (potential S (p++[a.val])=M → p++[a.val]∈S.kept) := by
  obtain ⟨_,hB,z,b,he⟩ := h
  exact rowCheckB_sound (actualRow t s) k M S T hc p hp a z b B hB ht
    (actualRow_equation (k+1) t s (p++[a.val]) B z.val b.val he)

#print axioms actualRow_raw
#print axioms rightPrefixEdge_step
#print axioms rightPrefixEdge_checked
end N228SpatialEightB.PrefixCertificates
