import P196.UniformCapGluing.RightPrefixThreeChunkLookup
import P196.UniformCapGluing.RightPrefixThreeStepBounds

namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The unchanged rank conditions evaluated with the proved small-block lookup. -/
def SmallKindEdge (k : Kind) (a b q x y z : Nat) : Prop :=
  (0<smallCode k.source a b q/2 → decide (smallCode k.source a b q%2=1)=false →
    0<smallCode k.target x y z/2 ∧ smallCode k.target x y z/2<smallCode k.source a b q/2) ∧
  (0<smallCode k.target x y z/2 → decide (smallCode k.target x y z%2=1)=true →
    0<smallCode k.source a b q/2 ∧ smallCode k.source a b q/2<smallCode k.target x y z/2)

instance (k : Kind) (a b q x y z : Nat) : Decidable (SmallKindEdge k a b q x y z) := by
  unfold SmallKindEdge
  infer_instance

theorem smallKindEdge_iff_div (k : Kind) (a b q x y z : Nat)
    (hs : k.source < 102) (ht : k.target < 102)
    (ha : a < 19) (hb : b < 19) (hq : q < 19)
    (hx : x < 19) (hy : y < 19) (hz : z < 19) :
    SmallKindEdge k a b q x y z ↔ DivKindEdge k a b q x y z := by
  simp only [SmallKindEdge,DivKindEdge,divRank,divIncoming,
    smallCode_eq_divCode k.source a b q hs ha hb hq,
    smallCode_eq_divCode k.target x y z ht hx hy hz]

def smallKindStepB (k : Kind) (a b q e beta : Nat) : Bool :=
  match arithmeticStep3 k.high k.moving k.value a b q e beta with
  | none => true
  | some (x,y,z) => decide (SmallKindEdge k a b q x y z)

theorem smallKindStepB_eq_true_iff (k : Kind) (a b q e beta : Nat)
    (hs : k.source < 102) (ht : k.target < 102)
    (ha : a < 19) (hb : b < 19) (hq : q < 19) :
    smallKindStepB k a b q e beta = true ↔ DivKindStep k a b q e beta := by
  cases h : arithmeticStep3 k.high k.moving k.value a b q e beta with
  | none => simp [smallKindStepB,DivKindStep,h]
  | some t =>
      rcases t with ⟨x,y,z⟩
      obtain ⟨hx,hy,hz⟩ := arithmeticStep3_bounds k.high k.moving k.value a b q e beta x y z h
      simpa only [smallKindStepB,DivKindStep,h,decide_eq_true_eq] using
        smallKindEdge_iff_div k a b q x y z hs ht ha hb hq hx hy hz

/-- Every original source coefficient and both original ports are enumerated. -/
def smallKindCheckedB (k : Kind) : Bool :=
  (List.range 19).all fun a =>
    (List.range 19).all fun b =>
      (List.range 19).all fun q =>
        (List.range (if k.moving then 19 else 1)).all fun e =>
          (List.range 2).all fun beta => smallKindStepB k a b q e beta

theorem kindChecked_of_small (k : Kind) (hs : k.source < 102) (ht : k.target < 102)
    (h : smallKindCheckedB k = true) : KindChecked k := by
  intro a b q e beta
  unfold smallKindCheckedB at h
  have hA := (List.all_eq_true.mp h) a.val (List.mem_range.mpr a.isLt)
  have hB := (List.all_eq_true.mp hA) b.val (List.mem_range.mpr b.isLt)
  have hQ := (List.all_eq_true.mp hB) q.val (List.mem_range.mpr q.isLt)
  have hE := (List.all_eq_true.mp hQ) e.val (List.mem_range.mpr e.isLt)
  have hBeta := (List.all_eq_true.mp hE) beta.val (List.mem_range.mpr beta.isLt)
  exact (kindStep_iff_div k a b q e beta).mpr
    ((smallKindStepB_eq_true_iff k a b q e beta hs ht a.isLt b.isLt q.isLt).mp hBeta)

#print axioms smallKindEdge_iff_div
#print axioms smallKindStepB_eq_true_iff
#print axioms kindChecked_of_small
end N76RightPrefixThree.Table

