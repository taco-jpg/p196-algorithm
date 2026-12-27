import P196.UniformCapGluing.RightPhaseSixtyTwoTailNineDescent

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A joint finite residual witness satisfies the complete predecessor at61,
the correlated five-row chain at62--66, and the complete successor at66--68,
with final coefficient1 in row66 and reverse inlet1 exit0 in row68.
It is not a periodic cap or an entry of the actual196 orbit.
-/
namespace N76RightPhaseSixtyTwoTailOneJointWitness
open N76RightPhaseSixtyTwoTailNineDescent N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false

private theorem joint_chain :
    TailChain [14,7,3,10,13] [4,12,10,4,5] [10,5,1,9,10]
      [0,6,6,11,0] [1,12,13,2,1] 1 1 := by
  exact {
    boundedB := by simp [BoundedWord]
    boundedC := by simp [BoundedWord]
    boundedD := by simp [BoundedWord]
    boundedE := by simp [BoundedWord]
    boundedF := by simp [BoundedWord]
    borderL := by decide
    borderM := by decide
    step62 := by decide
    step63 := by decide
    step64 := by decide
    step65 := by decide
    exitB := by decide
    exitC := by decide
    exitD := by decide
    exitE := by decide
    exitF := by decide }

/-- The predecessor and successor restrictions are jointly satisfiable with final1. -/
theorem predecessor_successor_tail_one_joint_witness :
    ∃ A B C D E F G H T : List Nat,
      BoundedWord A ∧ BoundedWord G ∧ BoundedWord H ∧
      TailChain B C D E F 1 1 ∧
      1=(if exitCarry B 0=0 then 0 else 1) ∧
      1=(if exitCarry D 0=0 then 0 else 1) ∧
      exitCarry C 1=0 ∧ exitCarry E 1=0 ∧
      aligned A 0 0=B ∧ exitCarry A.reverse 0=1 ∧ exitCarry A 0=0 ∧
      window F 0 0 [if exitCarry F 0=0 then 4 else 5] [9] []=G++[5] ∧
      exitCarry G.reverse 0=1 ∧ exitCarry G 0=0 ∧
      aligned G 0 0=H ∧ exitCarry H.reverse 1=0 ∧
      F=T++[1] := by
  refine ⟨[17,3,1,15,6],[14,7,3,10,13],[4,12,10,4,5],
    [10,5,1,9,10],[0,6,6,11,0],[1,12,13,2,1],
    [10,4,7,6,3],[0,9,14,12,6],[1,12,13,2],?_⟩
  exact ⟨by simp [BoundedWord],by simp [BoundedWord],
    by simp [BoundedWord],joint_chain,by decide⟩

#print axioms predecessor_successor_tail_one_joint_witness
end N76RightPhaseSixtyTwoTailOneJointWitness
