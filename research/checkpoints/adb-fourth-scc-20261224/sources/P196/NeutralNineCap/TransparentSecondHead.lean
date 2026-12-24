import P196.NeutralNineCap.TransparentSuffixRoot
import Lean.PrivateName

namespace NeutralNineCap.TransparentSecondHead
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStripCycle
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "highAppendNineSecond" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFour
    `NeutralNineCap.TransparentFour.high_append_nine))

/-- The second coefficient of a reduced two-edge physical trajectory.
Both displayed carries are those of the actual full omitted suffixes. -/
theorem second_two_edges (a b d : Nat) (A B D : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::a::A) (10::b::B))
    (h1 : TransparentStep 0 0 k (10::b::B) (0::d::D)) :
    let u := (hiDigits (a::A) (1-c)).2
    let v := (hiDigits B (1-k)).2
    b = a%10+u ∧ u=(a+(hiDigits A (1-c)).2)/10 ∧
      b+v≤9 ∧ d=(b+1)%10+(b+v)%10 := by
  rcases h0 with ⟨_,hc,_,hh,hs⟩
  rcases h1 with ⟨_,hk,_,hh',hs'⟩
  rw [highAppendNineSecond (0::a::A) c hc] at hs
  rw [highAppendNineSecond (10::b::B) k hk] at hs'
  simp only [hiDigits] at hh hh'
  have hhead := congrArg (fun l : List Nat => l.headD 0) hs'
  have hsecond := congrArg (fun l : List Nat => (l.drop 1).headD 0) hs
  have hsecond' := congrArg (fun l : List Nat => (l.drop 1).headD 0) hs'
  simp [wireNextRow,loDigits,hiDigits] at hhead hsecond hsecond'
  dsimp
  simp only [hiDigits]
  have hb : (b+(hiDigits B (1-k)).2)/10=0 := by omega
  exact ⟨by omega,trivial,by omega,by omega⟩

/-- Actual reverse exits are binary on bounded suffixes. -/
private theorem reverse_exit_bound (A : List Nat) (k : Nat) (hk : k≤1)
    (hA : ∀ x∈A, x≤18) : (hiDigits A k).2≤1 := by
  induction A with
  | nil => exact hk
  | cons x A ih =>
    have hx := hA x (by simp)
    have htail := ih (fun z hz => hA z (by simp [hz]))
    simp only [hiDigits]
    omega

/-- The second even coefficient cannot become zero, and 9 is absorbing.
An 18 enters the absorbing state on the very next even row. -/
theorem second_two_edge_restrictions (a b d : Nat) (A B D : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::a::A) (10::b::B))
    (h1 : TransparentStep 0 0 k (10::b::B) (0::d::D)) :
    0<d ∧ (a=9 ∨ a=18 → d=9) := by
  have H := second_two_edges a b d A B D c k h0 h1
  dsimp at H
  rcases H with ⟨hb,hu,hv,hd⟩
  constructor
  · omega
  · intro hh
    rcases hh with hh | hh <;> omega

/-- Ranks of the second-even coefficient's relaxed transition graph.
Equal ranks 0,1,3,5 cannot occur on a bounded physical edge. -/
def secondRank (a : Nat) : Nat :=
  if a=0 then 0 else if a≤2 then 1 else
  if a=8 then 3 else if a=17 then 4 else if a=18 then 5 else
  if a=9 then 6 else 2

theorem second_rank_step (a b d : Nat) (A B D : List Nat) (c k : Nat)
    (ha : a≤18) (hA : ∀ x∈A, x≤18) (hB : ∀ x∈B, x≤18)
    (h0 : TransparentStep 1 1 c (0::a::A) (10::b::B))
    (h1 : TransparentStep 0 0 k (10::b::B) (0::d::D)) :
    secondRank a ≤ secondRank d ∧
      (secondRank a=secondRank d → secondRank a=2 ∨ secondRank a=4 ∨ secondRank a=6) := by
  have H := second_two_edges a b d A B D c k h0 h1
  dsimp at H
  rcases H with ⟨hb,hu,hv,hd⟩
  have hz := reverse_exit_bound A (1-c) (by omega) hA
  have hv' := reverse_exit_bound B (1-k) (by omega) hB
  generalize (hiDigits A (1-c)).2 = z at *
  generalize (hiDigits B (1-k)).2 = v at *
  generalize (hiDigits (a::A) (1-c)).2 = u at *
  unfold secondRank
  repeat' first | split | omega

#print axioms second_rank_step
#print axioms second_two_edges
#print axioms second_two_edge_restrictions
end NeutralNineCap.TransparentSecondHead
